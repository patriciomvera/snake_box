import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s14130 : Store4 := (node (node (node (node (node (lf 57349) (lf 1614019) (lf 3227907) (lf 129753378816036)) (node (lf 1215997189164187654) (lf 14832804051) (lf 3539287) (lf 1215997189164187654)) (node (lf 52229017165839) (lf 15101321437) (lf 7379562415175108132908) (lf 52229017165839)) (node (lf 128655344124066) (lf 1925347) (lf 129751768203276) (lf 128655344124066))) (node (node (lf 1089541) (lf 179227241136134) (lf 3260687) (lf 1933420)) (node (lf 10403111059) (lf 16711950537) (lf 3539303) (lf 10403111059)) (node (lf 122608365592719) (lf 15369789637) (lf 6051171642093026263048) (lf 122608365592719)) (node (lf 4228243471) (lf 140203907735727) (lf 8781532961585907662860) (lf 4228243471))) (node (node (lf 1543626759) (lf 1695939) (lf 3178801) (lf 8191345250811324891172)) (node (lf 12416458905) (lf 16846151899) (lf 3473785) (lf 12416458905)) (node (lf 15235063971) (lf 7449927719) (lf 8191047997842755108872) (lf 15235063971)) (node (lf 12349513892) (lf 8121131109) (lf 130851414065166) (lf 12349513892))) (node (node (lf 7379454317793767399556) (lf 16040714383) (lf 3195211) (lf 122060555403356)) (node (lf 6241361947) (lf 9298154428528259072156) (lf 131954483134528) (lf 6241361947)) (node (lf 1384489) (lf 1117024664419893416) (lf 122054918258696) (lf 1384489)) (node (lf 137451705688218) (lf 17114816699) (lf 8781713106670514438158) (lf 137451705688218)))) (node (node (node (lf 9518673074317735018500) (lf 1459212463588810756) (lf 3211529) (lf 122058944790596)) (node (lf 927837190414786694) (lf 16443416773) (lf 3162463) (lf 927837190414786694)) (node (lf 86441664369572614550798358) (lf 123709958095008) (lf 1080973874617188416) (lf 86441664369572614550798358)) (node (lf 7315234853) (lf 1639370194860933164) (lf 8781343810401557757964) (lf 7315234853))) (node (node (lf 2483134469) (lf 598025) (lf 3391763) (lf 8191093043734633545754)) (node (lf 10671562903) (lf 1117015867118911640) (lf 3244397) (lf 10671562903)) (node (lf 10625756967207516225564) (lf 16443613413) (lf 8707502788712033533960) (lf 10625756967207516225564)) (node (lf 16040452263) (lf 8855513644349823500462) (lf 120955675049996) (lf 16040452263))) (node (node (lf 11208302727) (lf 1925315) (lf 3424567) (lf 8781650068370359042084)) (node (lf 102815008792731) (lf 68725987057755) (lf 3383707) (lf 102815008792731)) (node (lf 55528894308389) (lf 130857387704486) (lf 8707601867903835865096) (lf 55528894308389)) (node (lf 1396149973103722518) (lf 16980549845) (lf 87970459942926) (lf 1396149973103722518))) (node (node (lf 1155085) (lf 2752584) (lf 3260753) (lf 1155085)) (node (lf 6241361933) (lf 53332690001951) (lf 136355548954635) (lf 6241361933)) (node (lf 31338833158153) (lf 7315742819) (lf 6051171644292049518604) (lf 31338833158153)) (node (lf 12953575599) (lf 8389501021) (lf 120956614574106) (lf 12953575599)))) (node (node (node (lf 1597573) (lf 8412670172896167502018) (lf 3195149) (lf 122060555403356)) (node (lf 88520417992845) (lf 6376054807) (lf 3391845) (lf 88520417992845)) (node (lf 122606352326811) (lf 8634112179769926238370) (lf 6051162634893771505672) (lf 122606352326811)) (node (lf 59926403915789) (lf 9298240007368016167116) (lf 8117306059743079727116) (lf 59926403915789))) (node (node (lf 11074084997) (lf 13490495625) (lf 3522841) (lf 120956614574106)) (node (lf 18143619768329) (lf 6241869851) (lf 3482023) (lf 18143619768329)) (node (lf 123705863938193) (lf 16443547813) (lf 90169080578056) (lf 123705863938193)) (node (lf 131403384938639) (lf 16175194349) (lf 129751768203276) (lf 131403384938639))) (node (node (lf 9740205143286557491204) (lf 15906480325) (lf 3547567) (lf 130852890460196)) (node (lf 981886983818403986) (lf 12839492372788973043740) (lf 16107307019) (lf 981886983818403986)) (node (lf 6641602578041397330052) (lf 16712081637) (lf 8191237149027105013768) (lf 6641602578041397330052)) (node (lf 8120639529) (lf 206716307144760) (lf 90169483231246) (lf 8120639529))) (node (node (lf 95118293082253) (lf 6107619411) (lf 3391829) (lf 95118293082253)) (node (lf 121506840682637) (lf 9371954918371161194654) (lf 131954281414720) (lf 121506840682637)) (node (lf 11342766217) (lf 13355992209000642732130) (lf 8707502790911056789516) (lf 11342766217)) (node (lf 12819226783) (lf 139105000128732) (lf 90170691190816) (lf 12819226783)))) (node (node (node (lf 1335443) (lf 8412670172895966150788) (lf 3326221) (lf 129757271130206)) (node (lf 87970662170764) (lf 122060220809366) (lf 3408231) (lf 87970662170764)) (node (lf 122606352326799) (lf 59930162274341) (lf 8707493781512778776584) (lf 122606352326799)) (node (lf 130303739076749) (lf 9298226494919463764140) (lf 90169349013516) (lf 130303739076749))) (node (node (lf 13221798021) (lf 1695949) (lf 3277089) (lf 8117450188125295378468)) (node (lf 10805780631) (lf 14832853203) (lf 3252619) (lf 10805780631)) (node (lf 6644080675) (lf 130307497435301) (lf 130851011411976) (lf 6644080675)) (node (lf 167128854790184) (lf 1666398940121808978) (lf 90169483231246) (lf 167128854790184))) (node (node (lf 7379382255801213173892) (lf 15906480269) (lf 3293509) (lf 120959433146436)) (node (lf 2214830107) (lf 9298167940976811344076) (lf 878307491996762156) (lf 2214830107)) (node (lf 6912548903) (lf 16174882985) (lf 8707854069482969071624) (lf 6912548903)) (node (lf 12416524441) (lf 17114833147) (lf 107761669537806) (lf 12416524441))) (node (node (lf 918828892453732493) (lf 1744981) (lf 3408215) (lf 918828892453732493)) (node (lf 18144022454287) (lf 6510338141) (lf 131956428898400) (lf 18144022454287)) (node (lf 12550791341) (lf 1941739) (lf 90169349013516) (lf 12550791341)) (node (lf 532537) (lf 140203773386943) (lf 1310752) (lf 532537))))) (node (node (node (node (lf 90117) (lf 1728707) (lf 3514795) (lf 130852890460196)) (node (lf 96216999387271) (lf 14295916741) (lf 3195229) (lf 96216999387271)) (node (lf 17044242358287) (lf 123710025212065) (lf 1080969475228434476) (lf 17044242358287)) (node (lf 1417261) (lf 2056427) (lf 130851279847436) (lf 1417261))) (node (node (lf 872488965) (lf 1646665) (lf 3293455) (lf 1949806)) (node (lf 115459056910483) (lf 1008923978503880856) (lf 3441003) (lf 115459056910483)) (node (lf 1318945) (lf 15369789605) (lf 7231763262812585050120) (lf 1318945)) (node (lf 7449600047) (lf 132507191861423) (lf 107761535320076) (lf 7449600047))) (node (node (lf 122887) (lf 1794255) (lf 3244337) (lf 8707854084876131860516)) (node (lf 12416393353) (lf 14967070875) (lf 3187075) (lf 12416393353)) (node (lf 1368227) (lf 1612349146651181094) (lf 8707556831907562078216) (lf 1368227)) (node (lf 16376070325) (lf 8121131093) (lf 1163278) (lf 16376070325))) (node (node (lf 106507) (lf 130856783569038) (lf 3178833) (lf 8781713149551467921500)) (node (lf 2214830093) (lf 9298167940976408625308) (lf 1116999922857476160) (lf 2214830093)) (node (lf 2751782921) (lf 1117024664285675688) (lf 129751499767816) (lf 2751782921)) (node (lf 8389140509) (lf 16846119099) (lf 129751902421006) (lf 8389140509)))) (node (node (node (lf 1106053) (lf 1459221259681832964) (lf 3227913) (lf 129755526299716)) (node (lf 927837191354318991) (lf 134705007206597) (lf 3318163) (lf 927837191354318991)) (node (lf 88521357615255) (lf 6913040483) (lf 5239505895649074839560) (lf 88521357615255)) (node (lf 368653) (lf 1639378441399517228) (lf 84671790792716) (lf 368653))) (node (node (lf 4630618117) (lf 4899512329) (lf 3375385) (lf 8707745992987516633114)) (node (lf 10268893319) (lf 1794139) (lf 3309933) (lf 10268893319)) (node (lf 88521357631633) (lf 15906676933) (lf 78074452492296) (lf 88521357631633)) (node (lf 12819226767) (lf 9372026984762365821102) (lf 8707863078881247084556) (lf 12819226767))) (node (node (lf 10134610055) (lf 1925339) (lf 3473719) (lf 122056797306916)) (node (lf 120409073901723) (lf 12839492374438441861204) (lf 13087408139) (lf 120409073901723)) (node (lf 88255274414894044227608610) (lf 16711999717) (lf 8781388844198808289288) (lf 88255274414894044227608610)) (node (lf 1564857) (lf 16980549813) (lf 7231862345302922264590) (lf 1564857))) (node (node (lf 1206980094170578948) (lf 2752608) (lf 3293521) (lf 1206980094170578948)) (node (lf 88521223397517) (lf 12913288357932669026334) (lf 900814493138354220) (lf 88521223397517)) (node (lf 3825541129) (lf 8255283307) (lf 7231763265011608305676) (lf 3825541129)) (node (lf 12819325103) (lf 139105067180253) (lf 122056126218266) (lf 12819325103)))) (node (node (node (lf 1204359) (lf 7822338331541218279556) (lf 3244301) (lf 129757136912476)) (node (lf 88520417992841) (lf 1540282755446358038) (lf 3457381) (lf 88520417992841)) (node (lf 88521357582479) (lf 1876069) (lf 7231754255613330292744) (lf 88521357582479)) (node (lf 11611185293) (lf 9298240007368016167084) (lf 8191093036038052151308) (lf 11611185293))) (node (node (lf 13221568645) (lf 1646729) (lf 3162395) (lf 90170691190816)) (node (lf 31338296188937) (lf 8255168603) (lf 3359091) (lf 31338296188937)) (node (lf 7084274890716363292816) (lf 15369543845) (lf 107761266884616) (lf 7084274890716363292816)) (node (lf 131404458745999) (lf 16175186156) (lf 130851279847436) (lf 131404458745999))) (node (node (lf 9740205152082650513412) (lf 13758931085) (lf 3178821) (lf 8191345268403510935620)) (node (lf 981886983952621714) (lf 139103322218715) (lf 16107724944) (lf 981886983952621714)) (node (lf 8412490009117514285188) (lf 16175112393) (lf 8707745983091911983112) (lf 8412490009117514285188)) (node (lf 12416622761) (lf 206716307144760) (lf 8117450176030667472910) (lf 12416622761))) (node (node (lf 774704907479523460) (lf 5839151123) (lf 3473749) (lf 774704907479523460)) (node (lf 120957017759898) (lf 9371954918371161129118) (lf 1008916277358231624) (lf 120957017759898)) (node (lf 12416524453) (lf 16040960235) (lf 78074720927756) (lf 12416524453)) (node (lf 17114325167) (lf 2089087) (lf 120957017227296) (lf 17114325167)))) (node (node (node (lf 1597587) (lf 6912925769) (lf 3162383) (lf 130856782774366)) (node (lf 87970662170760) (lf 16711868629) (lf 3424615) (lf 87970662170760)) (node (lf 122608365609119) (lf 64328208785445) (lf 8781280757807751200776) (lf 122608365609119)) (node (lf 129753983254668) (lf 9298240007367613317292) (lf 8117450174931155845132) (lf 129753983254668))) (node (node (lf 1105927) (lf 1679555) (lf 3326241) (lf 8191237164420267802660)) (node (lf 10268893321) (lf 16846135515) (lf 3375481) (lf 10268893321)) (node (lf 1306097770557636643) (lf 134705543946405) (lf 1114120) (lf 1306097770557636643)) (node (lf 167130062766124) (lf 2007267) (lf 107761669537806) (lf 167130062766124))) (node (node (lf 7379454313395251101828) (lf 1062970472097415308) (lf 3162439) (lf 122058944790596)) (node (lf 51129505521691) (lf 8265136760400524181660) (lf 900827140743299136) (lf 51129505521691)) (node (lf 6912598055) (lf 1117024664420122792) (lf 8781641045777941495816) (lf 6912598055)) (node (lf 12819325083) (lf 16980599019) (lf 8707854072781503954958) (lf 12819325083))) (node (node (lf 918828892453707908) (lf 51132995625029) (lf 3424599) (lf 918828892453707908)) (node (lf 52229017165851) (lf 53332690051105) (lf 131956831551590) (lf 52229017165851)) (node (lf 102266259734690) (lf 16040943843) (lf 107761535320076) (lf 102266259734690)) (node (lf 532513) (lf 140204511707326) (lf 107763145932836) (lf 532513))))) (node (node (node (node (lf 286725) (lf 1859779) (lf 3383707) (lf 1343524)) (node (lf 96217938927759) (lf 14832804037) (lf 3277149) (lf 96217938927759)) (node (lf 52228882915343) (lf 15101321377) (lf 1080973873275011116) (lf 52228882915343)) (node (lf 368677) (lf 1941613) (lf 1146892) (lf 368677))) (node (node (lf 2483101701) (lf 598085) (lf 3326223) (lf 7231862351899992031258)) (node (lf 5838675991) (lf 1117015867253227672) (lf 3178861) (lf 5838675991)) (node (lf 53330676293663) (lf 130307497681093) (lf 8117206978352254140424) (lf 53330676293663)) (node (lf 7449468943) (lf 9372026984762366017742) (lf 8707854071681992327180) (lf 7449468943))) (node (node (lf 9597689991) (lf 1925327) (lf 3309873) (lf 8781641061171104284708)) (node (lf 1269787) (lf 16846119067) (lf 3219847) (lf 1269787)) (node (lf 1859747) (lf 16040911075) (lf 87970057289736) (lf 1859747)) (node (lf 134152768102564) (lf 7852564565) (lf 7231817309306648477710) (lf 134152768102564))) (node (node (lf 122891) (lf 22549364808) (lf 3211601) (lf 129757136912476)) (node (lf 51129505521677) (lf 1826911) (lf 1135014321366990912) (lf 51129505521677)) (node (lf 3825541157) (lf 1925227) (lf 130851011411976) (lf 3825541157)) (node (lf 4228243487) (lf 2072701) (lf 90170288537626) (lf 4228243487)))) (node (node (node (lf 1204357) (lf 11953940565910847266820) (lf 3326217) (lf 130855037943876)) (node (lf 927837191354310790) (lf 1761367) (lf 3514795) (lf 927837191354310790)) (node (lf 88521357615247) (lf 7181492323) (lf 76974940848136) (lf 88521357615247)) (node (lf 892973) (lf 1639378441399468076) (lf 87970325725196) (lf 892973))) (node (node (lf 4630814725) (lf 1646789) (lf 3408153) (lf 8781532969282489057306)) (node (lf 7895918115861830975622) (lf 6376104027) (lf 3285391) (lf 7895918115861830975622)) (node (lf 88521357598865) (lf 15906676901) (lf 84671522357256) (lf 88521357598865)) (node (lf 16040583343) (lf 9372026984762097385646) (lf 122055186694156) (lf 16040583343))) (node (node (lf 11208351879) (lf 1053962173398220994) (lf 3522871) (lf 8781713118765142343716)) (node (lf 981871590655615122) (lf 12839366271999406669852) (lf 107215269789760) (lf 981871590655615122)) (node (lf 88255274378863047984037892) (lf 15504023721) (lf 90169080578056) (lf 88255274378863047984037892)) (node (lf 1515687) (lf 16443547861) (lf 8117306060842591354894) (lf 1515687))) (node (node (lf 1206988890263601156) (lf 22549364808) (lf 3342673) (lf 1206988890263601156)) (node (lf 121506840682651) (lf 9371954918371161194702) (lf 131952939237420) (lf 121506840682651)) (node (lf 92919941079177) (lf 7449960547) (lf 8117206980551277395980) (lf 92919941079177)) (node (lf 12819325087) (lf 139104664527069) (lf 129752707727386) (lf 12819325087)))) (node (node (node (lf 1335431) (lf 8412634141899923931268) (lf 3260685) (lf 130856648556636)) (node (lf 88520417976457) (lf 14967038163) (lf 3539301) (lf 88520417976457)) (node (lf 122606352326807) (lf 59930162520133) (lf 8117197971152999383048) (lf 122606352326807)) (node (lf 15906218149) (lf 8855504637150434525356) (lf 8707601870102859120652) (lf 15906218149))) (node (node (lf 11074117765) (lf 876635) (lf 3195163) (lf 107762877497376)) (node (lf 1261038684137005078) (lf 6376087579) (lf 3391859) (lf 1261038684137005078)) (node (lf 8265006124671624741008) (lf 134706081079493) (lf 120955406614536) (lf 8265006124671624741008)) (node (lf 1071961176664227982) (lf 1007699) (lf 84671925010446) (lf 1071961176664227982))) (node (node (lf 84122371432583) (lf 15906611405) (lf 3195205) (lf 8707854102468317904964)) (node (lf 1286173) (lf 139103053766813) (lf 136352529252472) (lf 1286173)) (node (lf 8412526037914533249156) (lf 16175112361) (lf 107761266884616) (lf 8412526037914533249156)) (node (lf 12416622745) (lf 2040053) (lf 8191237152325639897102) (lf 12416622745))) (node (node (lf 918820095555379332) (lf 14698586323) (lf 3490133) (lf 918820095555379332)) (node (lf 120957017759884) (lf 9371954918370892693662) (lf 131954818285640) (lf 120957017759884)) (node (lf 11342749833) (lf 15906726115) (lf 84671790792716) (lf 11342749833)) (node (lf 17114325151) (lf 69827243663455) (lf 129753110380576) (lf 17114325151)))) (node (node (node (lf 1597603) (lf 179226167279622) (lf 3211535) (lf 1818718)) (node (lf 87970662154376) (lf 14430150809) (lf 3457383) (lf 87970662154376)) (node (lf 122606218076303) (lf 13134604257418382426148) (lf 76974940848136) (lf 122606218076303)) (node (lf 1433647) (lf 1957999) (lf 8191237151226128269324) (lf 1433647))) (node (node (lf 1006706695) (lf 1794253) (lf 3359011) (lf 8707745998485074772004)) (node (lf 101715631349897) (lf 14832853147) (lf 3408249) (lf 101715631349897)) (node (lf 11208532131) (lf 1892455) (lf 6051225685288554807304) (lf 11208532131)) (node (lf 167130062749736) (lf 2056403) (lf 120955809267726) (lf 167130062749736))) (node (node (lf 7379454317793297612932) (lf 16040845519) (lf 3227975) (lf 130855037943876)) (node (lf 1946378253) (lf 9298167940976811344028) (lf 1026927930309902400) (lf 1946378253)) (node (lf 11745435815) (lf 1080990369708572840) (lf 120955406614536) (lf 11745435815)) (node (lf 16845889723) (lf 16980599003) (lf 120955809267726) (lf 16845889723))) (node (node (lf 1171471) (lf 64327672045637) (lf 3473751) (lf 1171471)) (node (lf 18144022421519) (lf 6510338081) (lf 7379562406379015110684) (lf 18144022421519)) (node (lf 128654538801314) (lf 16846282987) (lf 120955675049996) (lf 128654538801314)) (node (lf 12953567392) (lf 140204511576254) (lf 120957285662756) (lf 12953567392))))) (node (node (node (node (lf 155655) (lf 1613893) (lf 3178761) (lf 120959433146436)) (node (lf 927828394321764486) (lf 16443482325) (lf 3293533) (lf 927828394321764486)) (node (lf 52228882882575) (lf 15101304993) (lf 7379562419573154644020) (lf 52228882882575)) (node (lf 3020201997) (lf 1639378441399517284) (lf 6051225687487578062860) (lf 3020201997))) (node (node (lf 4630585349) (lf 4899512329) (lf 3358995) (lf 8117306067439661121562)) (node (lf 5838725143) (lf 1117015867253129368) (lf 3195245) (lf 5838725143)) (node (lf 10625756950164884652056) (lf 130307497681061) (lf 8190993954647226564616) (lf 10625756950164884652056)) (node (lf 11745419407) (lf 9372026984762366017710) (lf 8781641047976964751372) (lf 11745419407))) (node (node (lf 10134560903) (lf 1794243) (lf 3408183) (lf 120957285662756)) (node (lf 85232590831888008332066826) (lf 1810525) (lf 3416479) (lf 85232590831888008332066826)) (node (lf 1351717) (lf 16040911015) (lf 8117306057544056471560) (lf 1351717)) (node (lf 16376045732) (lf 16712114357) (lf 8707556835206096961550) (lf 16376045732))) (node (node (lf 221195) (lf 22549364808) (lf 3244369) (lf 130857722298476)) (node (lf 6241394717) (lf 53332690034719) (lf 131956428505099) (lf 6241394717)) (node (lf 2751766537) (lf 7449976939) (lf 78074720927756) (lf 2751766537)) (node (lf 12953575611) (lf 8389615725) (lf 107762474844186) (lf 12953575611)))) (node (node (node (lf 1335429) (lf 125908377247941) (lf 3178765) (lf 1605700)) (node (lf 79724190736521) (lf 6376054867) (lf 3375461) (lf 79724190736521)) (node (lf 105014166282395) (lf 15504023779) (lf 5682227753418909384712) (lf 105014166282395)) (node (lf 7315234829) (lf 139104396091627) (lf 7231862344203410636812) (lf 7315234829))) (node (node (lf 9463472261) (lf 13490495625) (lf 3490073) (lf 107762474844186)) (node (lf 1253401) (lf 8255152219) (lf 3309935) (lf 1253401)) (node (lf 123705863954577) (lf 16443547845) (lf 87970057289736) (lf 123705863954577)) (node (lf 16040452239) (lf 9372022478413690945710) (lf 8781713105571002810380) (lf 16040452239))) (node (node (lf 1122313) (lf 14832738501) (lf 3350935) (lf 129753378816036)) (node (lf 981886983952629915) (lf 12839492374438441861148) (lf 109964250185800) (lf 981886983952629915)) (node (lf 88255274414894044227608580) (lf 16175128777) (lf 8117450172732132589576) (lf 88255274414894044227608580)) (node (lf 104465954029718) (lf 16443416757) (lf 8707601871202370748430) (lf 104465954029718))) (node (node (lf 1206988891270258698) (lf 5839167571) (lf 3375445) (lf 1206988891270258698)) (node (lf 121506572230797) (lf 8265145767599913156766) (lf 1008911879311720512) (lf 121506572230797)) (node (lf 11342766245) (lf 8255299691) (lf 8190993956846249820172) (lf 11342766245)) (node (lf 17114325179) (lf 139105000128748) (lf 130852219371546) (lf 17114325179)))) (node (node (node (lf 1597575) (lf 8412670170696942895236) (lf 3293453) (lf 1802332)) (node (lf 79724123619464) (lf 14967038103) (lf 3359079) (lf 79724123619464)) (node (lf 105014166282383) (lf 55531981545509) (lf 8190984947447971807240) (lf 105014166282383)) (node (lf 15906218125) (lf 9298240007368015970476) (lf 8781388846397831544844) (lf 15906218125))) (node (node (lf 13221601413) (lf 181426532859914) (lf 3440927) (lf 129753110380576)) (node (lf 88520954929289) (lf 14967087323) (lf 3473779) (lf 88520954929289)) (node (lf 2617548835) (lf 134706081079461) (lf 129751499767816) (lf 2617548835)) (node (lf 3154485289) (lf 811091) (lf 87970459942926) (lf 3154485289))) (node (node (lf 6198790635083801870468) (lf 14832738445) (lf 3227973) (lf 8781641078763290329156)) (node (lf 18143888236557) (lf 139103322218701) (lf 878307491728326696) (lf 18143888236557)) (node (lf 8412526040113556504708) (lf 16712081609) (lf 8191345235418162102280) (lf 8412526040113556504708)) (node (lf 16711622837) (lf 2039993) (lf 8707745986390446866446) (lf 16711622837))) (node (node (lf 918828891648401540) (lf 8043744303020015894674) (lf 3359063) (lf 918828891648401540)) (node (lf 1302559) (lf 1843297) (lf 131955757809750) (lf 1302559)) (node (lf 12416524425) (lf 16846266603) (lf 87970325725196) (lf 12416524425)) (node (lf 1581121) (lf 140204578824415) (lf 130852622024736) (lf 1581121)))) (node (node (node (lf 873787397950718084) (lf 179227241021446) (lf 3244303) (lf 130857722298476)) (node (lf 1234031379621265427) (lf 15101239449) (lf 3506535) (lf 1234031379621265427)) (node (lf 122606218043535) (lf 15906676963) (lf 78074452492296) (lf 122606218043535)) (node (lf 3154436111) (lf 1648386740300103726) (lf 8707745985290935238668) (lf 3154436111))) (node (node (lf 73735) (lf 1925325) (lf 3195173) (lf 107763145932836)) (node (lf 10805780617) (lf 14967070931) (lf 3449251) (lf 10805780617)) (node (lf 1351843) (lf 7449927779) (lf 7231817306008113594376) (lf 1351843)) (node (lf 3825639461) (lf 137455329886418) (lf 129751902421006) (lf 3825639461))) (node (node (lf 7379454317793767399558) (lf 14966972559) (lf 3162443) (lf 8707863122861712195676)) (node (lf 51129237069837) (lf 9298167940976811278492) (lf 1035935129564659776) (lf 51129237069837)) (node (lf 8486285992611741450374) (lf 1117019166727536808) (lf 8781650052977196253192) (lf 8486285992611741450374)) (node (lf 16845856923) (lf 16980598971) (lf 122055320911886) (lf 16845856923))) (node (node (lf 1215988393071165446) (lf 1531287651155091538) (lf 3490135) (lf 1215988393071165446)) (node (lf 34636831121423) (lf 6510321697) (lf 1080969474154692636) (lf 34636831121423)) (node (lf 128655344107682) (lf 1958123) (lf 122055186694156) (lf 128655344107682)) (node (lf 12953518240) (lf 3195139) (lf 122056797306916) (lf 12953518240))))))
set_option maxRecDepth 524288 in
private def p14130 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ea3a5c19700f51d260c3806c8e8f051410244c58062131236ac09304c21a7408986d48e8b024c02286c184c21b021bbc37706ea0efa3a1c21f033a0cf41d4474187ca0b2a39fc2bb077e0ddc126473d8402094412640d1858a077c068473b82c2014a388c2510e211ce600c81528e230ce43884715830e059c38a867e8e6f075c0e144c98cea132433d4735832a054a399c18300d9112e24c844b06391c4e12a839107da0fac15d8713077d1c5638a86ce8e630c7405a843109291cbe082807e8e5b096401780950e57065c03b4503832a04fc0ba8502862309441958310843300e419c82188e2f0f741df412b811204ac04643b9863a117c1dc41c9893a072237ac0870096073a36ec37307620e52356c1d3038502f61418289077d02de05e80b68d2b088c351450380620cb40a944c9833a19aa263c1eb03c113160ba805687c70f8c38644438cea01fa1e6c21504260a0c1e68321077d0b0e12e82c283ef07dc2214073806a064c03944c384a61a52191c03d0d0905060a08322897f117424c42f1875e0bc425cc33d051a088225bc38b046a0b3a25ac107086912c6118805e894700f403f432386460d141024493839e057e1a3815e892305d402e448d834a19ea227c105089e001e003807e89130c0c15b825d05e511fe130850288a3097437a444f80ce1ab2063c067018d01fe032807e80d7018c035406f80c601ba1d5c261075510c62288430884f12fc2134425889e109211bc4c5046d00262628008887f131421f4475891a11fa230c48d08e9117e258849288bb131c25a43ff898e0ffa225c4c7092104ee264813a813f132404f440189721002224c4b908b910a62618428887b130c24443b9896e0ee21b8c4a306e108de23082368853117c11b41c988960722213c449039104ee21e813a813f109c04f43ff8852027a004c3ff0011100620080088cf7019433d43118066085213bc20304ed084e1008212840b081418842118402084210cc2010431085e1008216842b080410a428b84020a2a34ec2610e2d19ae0ca869c86770804335428b8072093c145833b04310aee15d86dc8dd7093c37544af8472090c16d448b891612ba394c321065e0efa35fc25f056e0c0c35f472787be05fa392c0470e491c76031871c8e43025439047258092073a391c25d056e0c0c17744a989520e22390c25701e21c7e01780748e330894015871904d11c76011871c881b113c206471d8e32018234bc24f0d2d1c6e07681fe8e331194208806a80c308a4134405f80be002c03046cb8402093c1428039042519fe01f86ca888f07241dc867f088d1c5e02681b101111b7615c83be889b05dc0e74435839211442264363898a10d21b0c1930db90c3e1b18361061e0d22354c201049e08c401986a88e2b1024208c4c508211c4e101824c8e23080401c82148e1f0fa41c541ab8356073a386c1ed03c11c2e0d7866c8e1307ec0dd470783261a42382c1930e0704fc0bf449b897e126a364c37f0d9112d625a83b88def00540a94503835e0dfc37b44f189e2140c03884fe8e03120c23244a7894e13142324443815e04d2205c40b0972110a23dc4bf08f51bfe09f81548dfb01140478088875706bc1d546fb808a00bc047805a887711b4227843a8df30df41bd83be825307ec09446f78302005404644b3840200cc117821488e312cc23846f587f20bca256c03509591bce1bf86f183261a6a377c13f02f51bb60758075047a0332372c035027e1b92375c28505b512b60c9807a887312b421c4483898a120a1d5c37f07551ba61bf8181003a0932373c37f04991b960c981508dc7022c370c08d0dbf011404e46dd835e0dfc34d46db808a023c04346d981ce0b3a36bc20104a600dc19982148dab011404980868da70dfc0c046d184ae024407880748d9f008c03646cd847e069c0a1817c8d97008c02946c9827e0602363c03300b91b1609f81528ce719cc03644878956121a339c67307151b0e1f2838a8d8306bc04444458916111235fc11905dd1af600686bb84b201ea346c2550d19044e0898117039d1ae60ac866884db0bfc13644ab891612aa17ac25300f50bc617a824305e1125e122824b05dd07be0f784968d6f0f7c1f741d583aa070a20dc41b0986101a35ac45508c9106620c844f08d91ace25c840a8d631074357c4c5094d1ab615a8105018d1aae20e8455898a1152354c28504251a8e05f805885030a041df41f383e60ea223bc3c30ce20f4c35184768d4f131c23846a58796070a351c4c909750fc61e583f08d4311f424ec4b1093912ce263842c880b101425983b8892f0f841fe442f8992125a201c403085d1a7e26484768d3b0de434dc13f02f91a6609e815e83ff0af406641fd83fe072c0fe469781e21a5601b80748d27066412c803500ed12a625484578972115a335c0370cd51a4601b825300ed121625684848d1f0c64016820a84eb09d41df468d86f20932345c37304991a260cb83948d0f0afc1df4685834a0202161c2c3049901b6031806c844f00b40b382270d0700fc029408180ca0202340c293077211e433fc4c70969116e261845a8cfb10fc26284088cf7010c040467982ea016a33bc40f0ceb130c20d40b7816e073a219c4c3086519ce255848b082d19c613782928cdf07bc1f081e08cdb0984046466b84a60852334c30b0685) (ReplayFast.packedGroup 6 0xe7e1b3802704160c543c883c50112091434d81830716068e013816d0f0a1fac0b5816304de02c40bd83e70346111a1a0c7050a19096e0d78705013a09841ce8225040e02243718015002e1b4c06586e704b60b1c402850c8167009c134846508aa082c10483c508ce1acc231845b08d6122c3f587c10f0a0cfc1a0831d016602c4137848f092a10d41dc869f080a068c1cf83f505252016013806102da1194231816308aa116c104820b0f821e141e2866904fe1186230849e892300c4119849090070ac43c947e786ce12a23b9c2330e1f05d437d44a9805a0c640c484a88e1308cc37d4705844a16140478233066a09841d984f488f70ecc1ae417b831a1c2207dc2330fcd036607d80d882bf1e7434740d981b204a206dc18d0e1d0216158808481930d9c23d40a384ae03bc256408581b60b3203dc25700f5020e0a1815e803f0adc12b830104be00d409f8193095a01dc042877305e60a5c14a866f01461c14124817b0106007a042c193027e0214378817b0706032234cc7f70e76118a1a3c3470d311fee15e80ce8e77019c3fd4335808a023c01783348e73003439c467f80761cec33f4393821a033a125c2550726092c1cc45f381d217ca400c2f90ac11ffe01587718ee209a239fc2550e7d1ff63f883ac8ff70ad4214466185fa19823fcc22504d1131e0bf84c702f90f2e0ab83cb07311fde17e826a84cb099410447f588ca1f1a3dbc25f0232022a37ac1130de91d1e01582250fe5106620c87c8879b08b41e6413d806204f203ac09100e90e061c087468f0709843c14277857e09da254c4a904151c0e1bc870286f700dc3db414186f605023f9c2690fe31ad410547ef860e0b6a3f6c17500bd07ce0f983a485eb00dc17a47eb807e1e9a3f4c2290f811d6e15b875a84cb1ad413247e788e601723eac7c908321f52351c04501261a8a3f2c0cd0486021a3acc091032e1eaa169c2d304991cde1bc8758878f0f1c39b47e3855a0b3a3f0c19907311f7e11686d68fbb00943edc16702d91f663e6867a8faf0cac25f47b3859a12143d9477b86f205f210cc25104310f8e12b877a8197032c1f143d182ce0cda1d6c2fd04cd0e9e01b82850f6d0bbe1d68245074d0a5e14b82ee87830ba43dc41d9879e07520ebc3c103a307441e841c583ae0f1c0e24075821a03ac3768075002608e4043415d83e205720e7c1d9039d1f56072806e873706bc1cd47d3830a1c2203dc0ef00f51f46074806e8e9300a43a447cf830a1eb23e6c19d0de51f2e22081b88f930bfc135477784920eba0b6c03f045205b2380c701059d1bde3bb82648083010407e807e8cff002c37b4337807a05b6134840d00a505461148061081a19fa085c25701de1c7a050c0a10216033209ec16d027a0542193c337064e0efa3e3c2f904d51f16019821681ff03fc2514703832a1c0a1dcc36706de0ee23e1c32d04b2066436e4743808619d422d874301011eb60fd81bc818f0ac406d80c68f23009c11582088dfb011404783358dfa0cd40ae44bf845a0a143d6438f86160dac25f866885c3116c33a80430f1601fc146879084970954125838f05c11f0601f821e8f7f063c03647bd85760b623ddc32d07251ee605386708f6f094c109477b81de1dea3dac0c100a113f60fe84fc84ff09bc13f47b388d2099a399c4110e651ec6005875687bf0c1c1ef47af832601da3d6c24f04211eae12b80f100f1110e01e844300a51ea633783ae8f4f08ac01380508f4b06a40d681ce8e8f0c841a28746889f118c1344433886619d422747a38822119413447a1828a0aea3cfc13f006205520f6c1f103da1b4a3cec6b504d11e6e0128799807a014a355c6ab0cf51e5e33a867a8f2b1c9402e479386ce10a23c8c0f705dd1e3e017809500b11e36156823685c7010c10f42dd85ba08f4171415d80b2016c0ae84728f17010c10e4789883209aa3c3c22504d91e1601f821c87bb1ad4104439b84c21bf21c9c393047e0e6a1edc3db07ba09323c1c1b3022e022a386c22504cd0f7e12b80f105b50f2e1e583df03c2072c0f5866b03890326064870c8f03119c13443fd84d2109404043d987b20ff23bfc2b704ba09323bec029032201b2252c2f904c9125e3ba806088f710a4252838a87f7126c23d8343076e0a4a0fac49705da07d41fd4773856e1dca3bdc2bd05b5030620682668173030405c81ce8887110c203477986561b72236c25f0232021a212c42508d91dde2148462881b103423647758892119a3b9c25f05dd1dc620c806c8edf0ac411b476d88ce0992220c67508811dae009805c8cfb0f7c0f0414d8cfa05323b4c32b045a0cea3b3c22d06260cea395c2590e55015e22680568ec30b043b0432585820afc1924765858209323b1c04300fd1b6e119805e862308c418843358db607c437e4325864a0cd41df4761870609323afc25309591d7601b8253050a08b4109475b86020b623acc25507291a361b38388889b05c42264473818602ec0e741ab856e1a320d3c1b10366073a090c1a70355047e08f8121039d117e137830b04fe0c7422f847288f309bc149827f0d4e11e23abc01502a9108621c84208eab0cac1084677820201fa13bc29504ed035e02180f901ae01fc33b806a85870dcc161475386fe0b0a3a5c2590e951d4601b819705e91d3e017809500e91d3612c8199006a)) (q (ReplayFast.packedGroup 6 0xd7a14cc2fb0fc50a4607687fa84ff0dbc15984288077089401d818b0ffd07de1c1817c8347029405a847104fd05ce3d187be825b119420887490c01045e015874704d20c4c232873302a5044e0188678821b00c43514075821a01d2064c303056e114204fc2df050e1ada01dc2250075012e243838c8077027c08b803b009502e62428469094900ee09680c90122057c01d800b006a043423680b904d2119423186af08aa1e4413c81130bca130430141138122180c1b3873b0c4e1eac18380f103061b0c16e40b982be1924314836704d2019c2328463046e115426082ab0f22190413c83de807704b40af80c9004e024401d826908ca118c23384550d66082c189831501720ab4089879307661342089c123034502e636880750122044c1b3873b0172189a089c6d10122191405cc193080a01dc366867f02e608e40898086807709a405c846500761abc24a861a81730244368815f004e09a4232845504160c4c01d8641032610140c684eb06b213b201dc4670d6611ac222809102320c1423687b7017200ec0ce81830f4e07dc0dd410d80160034048810d01d61f92096c123025a09a2064c091072603220d1c4a508c6116c3c284a508ce1acc231845b004e05b43f487eb052205ac0b182b50685032604886c1002a09a4233844900ea09843f4833d035e0dfc0d14057816e015a025c09f022e0e3c1a0804b019200d429c8367095214c2064c0750da20a6405c80c90a6a129425b84648193157c2a08557031a032205cc09100ee08e403a8119060a11b400a80b88533060c0c9829907561a3c18c845909560ee21d5c54b0a7a032603382b101910a662ad87e70a8d02e603b823d047e0bcc0bf83e1098d012e04882610f061a740d7837f0d821edc04580150076012c08686d30cde078437a80b907560ebc1de83d7067a0d3c14c821f054e112417b876c87730fa41c6439380161b021c7c537068300bc11986a2822f089408b4179889a02dc02f411788ae027c08b858102f2009c134846508aa119c359846308b61abc091803f02da1e1410f87eb02d60a441a0836701b616a21a0c02704160bbe35c82b5893e100c05a417984d2119422a879108ce1acc231845b004e048c0b687850fd60e4c0b580a5090210c405a40b1807e02c2096c467025a05563598226825b009c090c46508aa082c3c883c508ce1acc231845b007e1e1410f87eb00a60294185816b0e61045e22b809f0b02045c009846f0076057c013826908ca118c233845508b61acc3c8820b00a60f140b181210b0e1e14033817904de164c15a84af071d0486013803b04d2119c359805302c2119422a820b06260054005815504d2119c35987a7015e119422a879104f2118c22d83070f0a0a341e382a48163009c0584117822e057c183826908ca118c357845508b61e4413c81790b2604842cb83670e76161c07682dd031a1b0a090c15f04d2118c22d81790b26119422a879104f20c1c1ce83410e76161c0d7812c822f009c134846508aa082c18983b9022e11841778367024211ea177c02708ca1154105831305de1624090c10d02410bbe177846288c30ee4134846508aa1e4413c8307025a1184257c36708f709a4231873b0b15118623284550f2209e409684630b120bbe1a0873a825b043407684af0119045e1dc826908ca11543c8827908c6116c0d78116825709fc23086b8822f098417283070cda02240958117025a0b7401f8785043e0a3419e82a3054a0d5c1ec82ee877309a4231845b02f215fa1c9c7850fd6029433840b182da1e1410f87eb014a02c20bcc6bf051a1e12090c0ed057a02841c9871b02f2003400c87390242074c0ab436d86da0ee223ac19b02f911be086871a88af143422b809f017e1604049819b031a08cc02f850502ee1b541d94457813e024c02280bf09890e3e22d8429071e087a223c27d04f61a02200c475052503261f480c883471ea4369409f8e0a089404f81a28713115c23387f881670a541df409f813e02cc0af85f107120f4e134802708ca11541058313088d02ce2fa809f871201841c480b3013e1a6c23286af0906057c2fe82ff07cd02c633886a10d71027e13483890dc602cc013846508aa082c18a83130f220f1413c84670d66118c22d815f058e00fc402816d0f0a1f043f5839d06ce05840b5816304fe09bc19e80b108de1a9c23c813b097a1cec1e9809f0802179423d83e305420ecc27446e381660e2434dc26908d61114300858d82ce1f3a297c23f0de1112e0c687ac816709a40598389004e119422a820b062611ac222844a888f111c0b64341807e0d02059c38906c2187c0a380b287130e2429744c180ce200a1c4c3890a6e057c29843898a6e0e2413444b78d5e14e429a8495831a0fa41fac36707150e26235844508ca1abc0c687ad02f605840ce83f50712122e1898404889706343d6844782c2101601a81930d890fd61b286f087cf06341f480e7096d0e7e185844b06850d06013846508c6119c22a845b0d661e4410587c10f0a014c1e2815904de0e3a0d1c1a3044a096c2c041d783ae1274260425b82be15e20d1c58d044a16040d1819d04d211ac222817a83470d0412d85810e0a0274112826908ca11ac23184670d5e115422286b30b060d9c013820b0626116c1cf867f03060e2c013820b062a1e441e2845b0345) (q (ReplayFast.packedGroup 6 0x1acc113801b0c65074600b82010c6a024c12482410ff2118c33a87430ae904c600b8249040204c409486350c6e00ec2db804302be0ff427486328263024c094c01703fa07ec2704093802e080411286348037092411d832d0729005e00b8093012204a4112801b012a14ac013816d0fe605840b38313080a1742049c12903a2089400d801d002215cc01d8131065a024c0b08734812707440948017044a006c2b980930a3a009c0b641318252074400b8225003615cc049851d004e1f6c2cc401b83a208ac021842f0b66005c123823b0482006c13483fd08c6067433a845b0dd21d8c10f80f7067a12c40f7866f05c204c4066422b80860f4400b8095049208ac275854c845704a421780b1804e0cdc0b1816b004e08ac104820b0086018424383fd08c6119c35c81a10cea116c35980b1094212d425143d1802e04a40af802d012a114c1e8856288a7114c094802d002e0254217856502ce1622229c129005a092411d824107621d0c22983c283e30074008832d03e110be09482df891a19d413fc4630ff107460948247047615fc0e880d504f21fbc16f41d1844a00ac15a405b817e08cc3c74017802e016c2bb853a80b704a40138017099e132c01f84d30fe601840b68487056a0d5c231846702d60c2c1e284d508b61acc0e887850f4e12ec25e80a5085e016c23b827f0d71005e100801706070c0c11485548aef08cc26740178022005c34a44e584021086112860e8253080430741018086040403f842102510ee61dc848c827b07340e1813c8407080c07180e70af911d619282510429012e1bd833b04f20c4c02582d0864f06b41bf8474840717cc2bb41578406139419381568cef08bc363466d8f4601ba335c44d04661e52330c0190da50f5601682b4800f001c13543a586e60ec41d240b385520a8c1ea80b287e3020c07d43cb8486052a18fc7890f7d090e15c8243063d0c96192855c83d3064c09f83cb0809079e0f381e90da5055e1f881568be3065c12c8379073200d409f85f1080919260b38025007918a6114826c884b01fc212826c85970aac165462785f20ab43d9461b8ee205440c181610d8917de1148714845708ac3ce439787560e5a2fac37904b209322f8c15703a61a921e5c6ad02ad07ae1bc87030cd6096419681eb0cfa0e6219cc37904a21c0c09f833900720f2a19ac25f0669165e0ce848b832e1dea214c19300ed106e245868c8787082c18981970db90b5e12c819700ed00f601e879908361a12169c2310d9505760ae808684df0194214417985ae0b4a02ac0550139016e1e1826f08b9012602d8049008e05e202dc05900b605c405b458b845a13d22c4c22b066d12be04983d88707010c0d284ae847f08fc1c183cc8aeb12342fb44c1898216940c48590811b00bc35d40558132015404644b184821dda179c259072108e611c823d05e50f7e1ef857501c215f2239c0bf09610f6605f86da86a308e41d441f3889a11ca0f8c19902a5073e1a882a8829f07cc1ec4077805e023c03b40a984c2011434e805900b607c405481ce829709843454005829e00140a54587820a110a2bfc0630e31157e3b184250e1915761b9825d0e79156e01b837d04a609742ab43e187c209aa262c03f0989125e37c8496850f0a1c3ad447380be016c02484728aaf08043b283cc86fb08fc1be454b836619b21d6c3ad084a19da2a0c037032e1d2c34880f1013506a633b84250fed05be01281670d0501360b7804c810706a40414479812a11e2064c11b01910bc612e82f088b3116424643478cea116c1a3453d812a02fc11987ec8a1f00ec0478692800f119400384628a0b00bc3a54329804a059c029431f863e0ca2276c1670f350df61be83cc89d70ff4274c19d0de1134623282c904d50536012814d0f31022e130808a898f0eac1cc44c584521ed21cac1990729032e34686b10919022e360837f035e005400b824d0116032c36944c3802a003c02d44c1830e063c32144b7808615aa257c7cb010112a612c84a6890b024434b410b811e042a166c2f9055a0b34234c48508d21f1a253c0eb0e9d0d8e13c8740800f0d8c33a80068223044438d43e785fe1f2423284830d5e0f9a07cc0f90ec502ae04a84c2815302a4055808686eb0dd410244978402093c3bf41f1811207c4043449580621d5c02e4487892e1fa2191c269084a0c8a23dc37304aa1dfa23cc25301d61c7a238c22d0e2111be1fe80010ee111b6130866d0dbe022a1adc02706b51186128832b07211106112815e883311040bd40e581ca106403544598cea118c3e4432986521cfa22bc4c108c5047608e850e852b1e3423284a4848b0bfc2ae41f5848a0c0414a81f486b700fc112846508c6119c22a845b0d66082c3f4805306260cf40b0835a86930eec0e683488357097c0d544518d1a0c4c25f444f84a208b43aa4431806608bc35144038af600a42fd43e1894e1a321efc0dd01d217a21eec2ff0cc1031e3c4806c800f03e400380c68497082c104831304f2092a1e0c0e90c250ee633a844e87571c9c2634393900215720a1c14303010e3e0808762868f0b8c3c587630cf6056c33486a10781047612f811d010d0c660528478862b03942fe404d809a0d1a181c22b0a750bee00a800f00b10b7e0748616846b08d416542dd84f20ad61ee826885030a1c14042b3867a) (ReplayFast.packedGroup 6 0xbc22085d3011e011414e82690fee088c329825f01110a7623584450f9e0584384421b805e17340478045007618e4129823109660dec02cc6fb00b20d341aa829d09f613d410d84f6852700bc2ed808f008a00ec32a8253046212cc1bd80890df6016412f8355053e197c17e84f884e303dc23f4169855605a4115c3e70bf105a62fc82ab0a6e0f9c115860081ff08a402183ad004a019423184670cea116c359867b008203fc3f487850f32056c0b484350942120414983b704e21e4c1a142b9891a069420c42ab8bfa1f7429a42a1807616e213fc36f068502c601d82250a8e02c42e6427d801a1daa13dc2250f0e00b43f841d184ba0c3c0804155804e0894232846308ce115422d86b30f22082c3c287eb06360c62042c25906f21a22003c34506e900060008007010903d60d7817c800f17e40aa8311000e166c07381fb076203d40fe84fe82030974343824c800f0c4411980a903a2001c073818503f60402003c259000d04061d881fd09e1001e17f85cb01ce040431d82c3000e18920aac3b102aa027411b85790456143211bc59b0a2a08b411484f4845718a40d8c40d02dd02160008085062215ec2fc81b10f920746188860683630c440d8831105ae183422c85ba8373061428041b188c619d432b848d05ae174a042c0010bf206c42d487c9013a16a4042811d84521432042c4670d66119424182ff0af205bc289851b045a0944195844f08b213cc10a82790a160c240058085023906c62fc81558ed2196417f826b0ed217ec23386b3023f05bc29940018bf2055408f858500021fe401681b0800308cc1d881b90f0e118c11983b106e608940e88001015216e41d6874304ba17fa0e8c1b10f0d06e61b982250152173402183ad0c8209743a1827e815300bc04780a8823f05542fc811f037207443c3822788ce1acc113851c83a300b43ed8514837314440b88590823f17e40dc802d076209641b9839d044a047c17f878708ca119c24184550d66082c1048227062608ac28f82f302960f9415586d8823f1fe423386b3023d06e62fe853102e3009c0b841b184b208942328455078505c63c3846508c60bfc0d841558bf205540dc802d046605c42bc82ff0466089430182df03a216e20dcc155044a17e40dc878708ca11541058209046e09ec11980e701ea07ec27e427b85be0b5c2e142378b060bfc112822b046607442e0422b8f0e118c22d8675044a010c1d684250cf60b8c15c878a8373055430a81b90af907460478335061213ca0dcc2df05ae16f20b8c5910c8a096416f87f90b9a11ac03b86fb088a060c0b087ac82ab0554013802d0a6105562fc8171037214ec2fc878702aa119a0dcc1710f0e119423182ff036214c2033c0670edd06c61128455041209ec13e827904160c4c22d838502da121c262878502c2058c0bf833d015e0a3410f82e5055a05dc0d8835d0542139c1b6823682ef0c2411541718ff2119c35985fd023f089c29a408784be01140b0817702e206e408f819d03a2021a178c0f7033a0bc20bcc2bb066d00460088178867300442fa414b8022052a161c011058506ae00881aa866f0044373431d80221d4a187c01107b50c2e008877e85df00443b0424d802209320c8c36700c600a40c8877d0ce6103c20884d10f25044e118833302ea044c3f687c503b21ec2089c2310225090e08f846c83d700ac11281ea83e300441d8837304aa052c0f8824307760d143d0820485c3004423d42d188ae09a2167c1a507f90b2601687f285731ee40cf86a10cd10a9623186750fb10a8e0c683e900950926134846508c6120c35782d1059e0d1c1c6422f831a0fa4117804a848f03cc245424186f20e5a0a7c01106e609640a583b104c211ec0f88243068a0bcc0a783a484770194012803f0452119423184670cea116c359867b0ec61fa43c2805302b607940538169084e10d421b84a106860c3411b878d056204220f4c33303d108ae15183570549087e3f982b5078a0e7a100c2ef0fe50486013822902421fe20bfc2290ff21fcc15a848708c6119c1e2830b08b61acc18e87850fd6123c052817e83eb103425241f180220dcc130825507961c4a0f5c18b0ee1075e19685f083a70d9427441d18dc202620b7c22902dd073602181a883931c343ba821e83630d6c1334195839a074c187417f8d3e19c20aec2c9046d02260ae808881270ae40494157832607aa098c2590fc104a60ca8338822f09443bc404d83620132079c00f0e550376112811681270ef40fa40718076026a00ec5e701ba15ea00bc18b030a163a008c0110b0a0804307801701c615fa00dc1c90685005e00b85f88023005c100801b002218d4049801d076600ec31b85b70086057c1fe87cd0c65007600b8201002218d400e87f908c619d403885c901e60b5c2a240f3802e004410086350ff2119c3598093004e00fc11380530c6605840f840718086165c04040118402183c00d801107660e74272801703f607f426d835306b20d3c1ab84dd09ae137c27181d70d710046008874b0252006c00b81fd03f6133403884d9030a04c4266807107ca005c124801d002203cc0bf81df02ae1812094c01b002e07f40fd84cd04920074094807101de0eac098c22509b6092411d8353073104a6008874a803704a400b81d10b92080431a813109a61fe404784670a8a)))) (q (q (ReplayFast.packedGroup 6 0x198c2ed82df0ca9014e281805281270b7c2de405381361a4a006c5f9001a0f9c029408d81ce1b1a044c5af0126146a029c0d90007000404480030262023400080890006014c098c03b0b3d014e0008089000615ec0068001028e05c42fc40038bf2014c1f387df00a6000c0eb803b0ee6154a001c003021700ec3054003845217e4314846308b61e14146846509060bfc0a381990e9a0cb406a810b0c4e0a6413c83e50f7604c41b28295000613140578176821705fc30440ff804e08a40b68159043d014e3ef80530fbe075c01d8654811317e400683e701110036000800d0af903f63e2805d01cf076437f408981120366000800d08e21602044c001001a022406c859f0a06144a06cc001001a00ec046c5030a190226172814702fe15ea006c00d0bf21f7c1f38053870a00ec303400d801a1f7c0eb860a801b075c01d40018bf200040298077011a02242bc80d90bf2000402980770112003407386a901fa145c0e6850a81fb042c114826701fe159a073c59d096e06a42b5400d8bf2000402980770112168c1278285045a12fc109832f001a09dc24b40d984c215ec12784bf06420cbc0bc40c184c205e2046c08901ce1602044c089011a0bf42d682e10b6102362cc839d01fa15cc0f8803a80ef014c00080770112160c2bc85a3011a0bdc1278367050a1aa425f831306420cbc15d82d907ca0e1c255846b00c21472046c4bf062606241f04089844a096a03bc0530b020004029808d018201dc2fc81b90111030606c85ae811b01dc02982df0b6501de04685f90002014c03b8579028a167c2d586a905fa146411480c0828b000402980e78fae15ea060c03f018103663eb85a0811b014c2bc80d9011a08943fc846b088a08cc073410b85fa16b2073c3130bf207f40fd87cf02c2052428381c50382071c1a4835e81b3089c3fc407780ee15e2049c3110b4101de04980770ae21f5c2b5407784be036435480770b3d036612f807702aa1462049c57304be00ec03bc2b704aa01dc12640898fae163a03bc25501ce024a029c00100ee004604485f90022014c123875d0bf2010c0d48608811317e400880530112091c3ae87dd01b21d740a285bb021614ca0a2c75d01a6179a06cc5d507361542069c2fd04d610ec06c408984ca014e220822502be010c1d682470bfd00462fc801100a61d743074053873a014c327816901f9014e0218225075a06aa008c01100a60224069814504c21aa4119829281131d740a785ba80a717e40448011039200fc11485f905c21d740a785d505fa0302008c5f90112014c044802d002209d2123c25700e30dfc185401185c2004417e8071046602a42ef407185c2053c293401187620dcc11282570e1a119422a820b06260e440fe81fb002208cc284401180e213bc00882610a3d014e163839d00a60bf413a81ab85c21872044c75d011206ac0a785ca811302241238233015216e2123c549029e1482044c2c701120bf430082e10bfd05fe013817e80e301c40a7809a836312cc118805906f501de03b8001048e17e413d82b9036109ee2fc81b106ce09943ee875d0a6616ec08582330bce0cd434c860884cb1d742fd424780ee057c16f84410c05057e112838502be0a8203bc001011e01dc0e442098eba18aa0e4c75d0c1506ae3ae863c80ef01dc16f866682d308941ea87f9011a0d1c231408f800201dc0b4808f035617e40d881b9834a123421184450fa506c63ae865c835717e416f808f032e08942b281fb046607f40dc40fd844a010c1d6802d0abe1c340e480fd08ca118c22a867508b60824105867b0f160c5c0ad86710d420d0a0b4c077011e08a4027807d0136010c19484070cea19ec0ce8246811f1d742fd82df0ca101de03b85f9011e09d40aa81450d52182a0aac229007e0ca4205858c828b1d742a940d38eba175a047c5cf0eba023a046c225059101de2fc80d3011a05140cb82570a761aa403b85d8828b02342fc8229007e051406082fd0eba196a0a2c1ab02d1023601685f902aa051404682fd0bbe0b5c2b0408d805a08940cb837904ae1c34232845504160c4c1cc853b032e095c03b808d04c60b5419c4145844a0b74180825701ce065c1bc875b07c60fac1d58019028a09dc1df40d38eba17ec0cb82c70362034c044853104ae01dc2dc41b1835617420b4c7690b750306060832882ab0b1c0b482fd02aa1fe20b4c1b10e1904ae359816e80a7009401f822903921c34232846308ce055422a845b0d661ff43c8878500a60c6c09540e787da0a1a049c09306ed034e17e864a811300fc11480270e1a0724232846308aa116c3c8820b043a0f1422f40418ec619ec07b819d0cc2034a000c0010b0a01042fc83e70111010604481690bf20a74020823106f609e413280e70599099622c861f0ab61862020c5f901120a74300860b0f92118c33a80410cf6116c02181a900ca0bfc112827b005a0724132878b062e056c338844708fa0abc24e827f0ded0a760b4829d053f08c41bd8253096601642df429d84ea182a149c02f0dfa175a13ac03b0b7d023e01d863c811305a42fc80890c26023c323825309660cbc1908313008606240d480cb0c2a18441bf825d05de040210dc25d066e0bbc13a408f8c26191c2208606811305a42fc821b0112094c259823106f616f402cc02f011e011402c40898526) (q (ReplayFast.packedGroup 6 0x9c2fc817b033a112c0b0818d08c619d401e84650d5e1bcc20d807a807b009c0bc403b804e01a400081570c41009e016875d005a03c4390812304ae0b1c01384ad04d2119c359816d0095009e013802d01e21c8412b84ad024214ca013c02d004e00ec1038209005a02ac01dc027005a1c8401e85430c5600ec2e382df006900f601680f10e9a009c12b80b70e96065c02b8021001e01e4120862501220ec40b385c5007a18b205bc02d01e2009c39080570a7d009e0168027040e0724055c4850e42150202bc02d0ff21ad43a5800f0042065c1bc80aa804f00b40788257095a009c085802d0eb2009e0168721004e015c3598780804f00b43908027016e14dc30086490c3d02de1bc80b6804f00b4390825706fe0c2c05b85370c16180430c802702ce161a05bc02d01e21c843a581970042003c0be819d0cf6107420f84550d66012c055c3ab049500b6034814f01b200b405b80190bd202ac04a869103060354129826908c612cc118843106260cbc190837b0b7a032c21986150436184206cc02d016e025401b8019029902de00c802d0a6a1f7401f85fd03261a4404885bd07fa0b3c0ce86f30c2900b601680190c0d02b63ee852280370da400d40a98cea116c33d82e3033e0c341a1849b06e1006600c8069029e00b405480ad0bce03642da40ad805a02a4034814f015a1f7c05b40d981221c1a05bc5bb0c160b441b0860c815b1a4c04881290b7502a60168043059e1f7c073860c803301a400c814e80af16e40b7851e8097047c2fd4019803200b4025872d011602a42f380570b6902a615882d1015202ac06a822e815318341cd85ba81170a7c305405784a606c2025c019005a012c02b87dd0bf617942dc825305a20244045860280af14cc296851f04a60b44048808b0a71012e02586010fba14da025c76901e50066034814f008600b406c82cf04d2118c22d878b051a0b8c19e86750cf606743b180f708ca042404a802f0152012c2f7837f0031012e01780950562019c1b280190c1a180c118818907d20384025401984ba0ebc33783f90302050c00c8015016e02b402b40a98ec604142ff85eb030a0ac41f480a8820b0ab408285e70bca02ac0c283e901aa0922084c043059e010c13484630cea1cb430585ed0c3e094c397823109660e0430c837b065e086a06cc53b0fba1812016c069029e04dc084802d0127024c29e80d88127010c1c2803b0126039c30a4137805a042422085fc821300b409b8109070a00ec2da82df00860ff43e685ee821300b40918109005a04dc1c2803b027214f428f4139805a04dc02187f907fa04e4232410985a204c2053c7630cf60b8c3c581e502b6029c08483fb086d04de0af81370882179209bc2d105620fa4070818d049104862208530805b00b40a38123024200b409b853d0a6d04e60e98066826f1a4c04a853a805b00b40918170805b04dc01d82d7005a00ea09bc1370a3e1cb42df4137827204da0a6c72b0c2504e63968620826f0b7c0b48536800b192401284ed02ce05342048407088604e409b843f0cea116c002867b0f0a1fa40df81a1014e006a0b6c027007e01840b682b50fe6118c233816b078a116c359878503461e9a0bcc069000103ce034814f02b203cc299803f04d2119c3598177865217ea079c069029e0e140918171005b01d404882590a6200b43f98313032e0de407984c682b305642dd83850246147c0b8c02702da059c09041598246056429983b90bf608ec134415982b20b7c0b4c531032e0964016838902d1056616f838502b21fe20b4c20b06261b7429c4159847604820aac23b09490526294816f0b9d04c6134846308b61e1424384670d66009c3f5816d014a05ac10040ff844a08a42a740b1873a0e1407f8131016103fe22087dd0a9d02c6058863881b70fa411a80da80e7025403940fd8a5e12b207cc229064502a60708248811b08a4134846308ce19d4359848d02de04842eb4035804e121c0b6816701fd007e01a801f051607a203dc5c101f217ba00fc03504ae17e40eb801f01361eba00fc035032601ec01d801f0bce034c3044053866608c43e2817500620114046400d80620ccc0ba80fc800700040068053000617e405483e70291053e000800d00a616120a4c51d0c52118c2648580800717e405487c9000608ac054400380020034029856708ca120c2fc80a905fe0004006805300061604130837307620864230873d04f20f9416540fd846203f2054c001001a15f4029c0a90bf20f9c02940a98bf2014c05481458de6067420c867a8263010c073c7cd07f902a63ef80e70446089411485d30152153a073c0530262039c28785bc82630364073c3610ba503661c2803b07a61492029c5f900a6036409886d70446039a098c7c30bf2014c06c80e7044a182a073c2a504d903663e1861280a70d843e185be801b00042fc800d00a603642b380e708b2160a073c567026200e42d383330772088c11482170a2a05d404c80e700bd04c62b3858305be15ea06cc5f90fbe0f9c06c861505be181a06cc3e70b79014e006800100a603642fc84710b5e169422c857081b3000400680530b02000400680530bf203640988503028e116402185a10a3608941d6817e8263051c2b581710a06142a06cc5a70ada0b7c2cd40538fbe03642fc80530c3e11642df40d980a6) (ReplayFast.packedGroup 6 0x2fc02a83f903e500b633a876301ee09740218081033a00cc1be8049005a0fe41fb8283007a02f4394829700b5009e0138610805b08c4016402780060c4426085fd0e9200a42078675018e0e3c2fc80bf008602040ce872f04620bdc318837f0702009c05e802d8f8a073c02c4017803200dc00b860f005a0c44310406186221802016c18f0faa00b42fc405b868a081422680150ced00b61bf8381005a1872013c2c5004d016611880330f8a084c154834b06a1005e01b801900b2000c3e384650822005c3e8405980b20c4409687c680b30be418f80290c0900b612e82310066010c05f83050aae00b411e83f704720bb407b811502361134146866b0ec60f5c20f82a90892083c02bc2b30441013e18885b08093010c33a845b01020bc43b1403d847a0afc39484b2807705940fc81bc806f000c2c2402f84a20cac23083630421006600c802f006e00f401d826b0446158c181804187620dcc128832b08c2084410a83c9001e001c0e88392807b09a401dc46508221d242984037803e00be0178035804608a40a880610ee2118c0db8796805f0064001807d012e00bc2d283b1046d0096114804309da00940b3823b0812101c22184a50cea116c01e80810f821e140818067033e0c340548343076a100424f402f8002048c114839d0006018411d85950b1e0ec42c5402d817a02ca00cc0190a75006e22d804305ce0ba4083826f0036088200fc0030a19006611480050023008c0b9400580061f742bc4003800601a400887210002001412b80a3085204fc0c9802f02ea054c3728331038604f40e581b503ee07843774005800a088c001806900221c84000870f0f86000c00280110e421aa4112860b000601a400085f9044a095c00c80a30b8a034c03885d4803301a400081450bf100460028225045214cc11183a700050016001801f01de0014390801104ae12b40348076800b000c00f80ef04ae12b4008801f00d2001403a80768023000c00f80ef04ae12b400180190e42004200cc003003e001403a8010800b001401a851e800b00640028003003e03bc3a6838500fa01a404780ef057a065c19c86bd0222098a00cc003003e03bc0028505005a001400f8003008601f40778257032e006404d8078805b001400f800301de1d4200cc0ef057a1c8412b8373049a1d340cb874b0f561af4010800f03fe1dec07b812f074601fc16d8737083a107c13c831308aa1acc10681770aa900160018257003e03bc2568003003e03bc15e804304d2118c33a807f01ee033c034800104ae0c1c04f82da800700dc00c802d00060014034814f01d61d34309403780060014034814f0a7a088c36b80fe803301a40a780190006024c002401980d2053c016807501d6000c00280190ebe174a00cc02d01d6001403980030032153c07c80b10cad006601680eb0ebe0012001c069029e000c29e8004800701a40018019006e0c0a00cc037000a006403a803b0a3e0f4c2dd403b808603ac1fe819d01f900de00286d7044600ea002c617008200dc0348005029e089418183410b75010601b8069000a053c0208303012a00bc112872b0c15010601b804f00d200140a780950446089401785fb03120fa402480bf07b20bec0b083830c1a079c0f6813502660c1406a80410c11013e01b83030009010615682f90e021f1a01bc04f006e0104002822306760894195808a809f00dc0208069000a053c111833b06f6094c3a780d508f201642da82b1045d00de002822300d2053c020804f012a1a4412980370676060c19580bf08e60f3411f804905f605840ee8383030206b430f404f800a01a40a78041012a1a440c182530e9e035423c822306760c4c065804f05620a8a027c5ef0ab60a8c15685ea80970cac2944041800a08a429d403b800a007c034814f01d61d7a002c005003e01a40a780750b7a00ec002801f00d2053c03a8041009612a42df801f00d2053c03a84410b75012e020801f00d2053c03a803b000a012c07985be809711040564041803e01a40a78075000a16e201dc00500d2053c00f847900ea14ac00f8075006b1f742e8400580d200140a7402783be0102002c027000a048c01a87dd0bfa007c07582f503060184231867508b61e2c243804307fa067c23286af09060b3c0918065018a029c17c878d051e0da41b58343093211741f480db078a0e3201ac043059e1f7409885fa804f009c00f84790a75009e13484630cea1d8c07b801f004e00d40178530806b14c404a804b0dd9009e00284410c1d001600280270076048c00f80c5006a010c167864d0cc605bc11d8407094a00f633a845b014d00ee0138005024601f401d808d0c3d00ee013804f00760b7c32480f30c7100ee013804f000a007c075807d0e96003c245819d0cf6107c35984ed02b2191201ac01f01d61d42002c39d003e03ac0918027006a094c01b82f503060c743a5803b0c861d9c002403b8c02055430c4035804e007c075803b0c160e7401a403b809e1d2c010800f0916067433d841f0d6613b407983b1007618e2013c01f004e11e401b80eb0e9614da013c03d047a009c00f80eb04d2118c33a876301ee0334025c01300b5009e03e8026807b007c03e84a7004d00ee3a58085001e0c4c245820b033a1aaa013c53502b214da00fc02d004e00f400f8257085200ec134846b088a))) (q (ReplayFast.packedGroup 6 0xdc004c18f0cd900160008005001e08c419987c502ea00241ce879f079e070c1e383b30329003e004860b001b00040ba8014800b0014354800d000a0c441e08036801b003c0028037031601bc207841108ca116c0218001066608c40ba800d0f8a1ec41e783c703aa0d7c19e822104d60a3417b82a6801f0014188800f0bc20114002800d0001003e00286a9000a0c4401b818b0002000c1e0806f082a10e40ba82310062003c2fc81130132013402280fb0d8e072c0d9854b015e090c07b83dd024d00560008031006e04fc06e4005800a00243054005806e00ac0008147000a002413a4011878e1252005c231021900262818001800200da002c2250ff2118c33a845b0cf60b8c0cf821e800307ac30780010012001400586a900161d240c38417095617dc22887d70ac5002e3a4818700521dc4111840f0cea12340058311002219943ea85f9062200cc35185e28023064430b400b8bee14ea002c0050c4500262fd8001000a180c00580090fae1802004c0090bf20044030805501ca151a008c3150e390026008843100aa14c40918229007e09a438e8151090e1194231846702c605ac19f845b0d66087402880a500c602d4215842d0276002413983ff01be17f2008c01100c214c2008c0350b71002e008800b0d5214c2005c00b0bf2063c017400b801610c400d400b8ba2001e0c7848d034a107421184110d5e111403783f503c606ea000c073000200643548006800301cc00580190002000c3ee84310a19002e00c80050006002c00a85a70b4a15b42468311083e04ac28a40158032000409180050006013c00180150fba142a00ac0030086005408e82ce802b000c01280888017000c2be80030ae60624032804300160d9c342841d0cea1abc231838b02ba09aa005c0030b65001e3ee801e800b183c0028017000e08b412782850426008400584bf06420cbc18986a90fae000c01e8015013a1b0402585f70b9d0056116824f050a084c01084bf06420cbc35487d7060e0aec37582d901aa01ac20986b30292098418783ee800f005c0028015045a000c0038311006601843a48187082e10442228465001e17e401385db0fee012432f4027802a018400785f9030e1f52007c3110862178a003c017000a005401380070bee1d242088465045a09ac0208562800f08b4325864f0aba0c9423a8373089e0944160800f0512001c0804027802e001400a802d045a01642fb8559004e149202cc22d0c861734013c3730762113c128832b08c20984013402d80b200b43a4405980aa1f1c232841100da060c08b860080ab008c298402d88221fd200ac22d0006063c00a8033005a00a43be831f082e111401d85f90faa17741ee8049808a021c02e80c30176069c0418242807710c42e1402d831e00b42fc802f8faa17f2016c4310ba10056008801b00520c7c00a82450bf10056014831f0022000c0168385002a0e4a016c0110a55006e298801184520042002c001002e000c016801b002e12fc19783210d52093c00180050182142a00dc001002e000c00d802d8ad6163c3a2802c804f0c3c10a802f0179006e11680010006006c01d802700aa01641b983b1089e0944195846105120a0c10a800f000e0744024856e80b3000c3ee851880ab16542b4859306e60ec422782510656118413082890aae0744017c00f000d009e116802f004d00ee18884310ae100be116800300760dcc1d8844f04a20cac230828905060854007800700aa0ab417c8469005d01562b680498e2e052a01dc0030b4a146411481f502dd009e00185950b220dcc18883b1055a0be4288802f045202e200dc0010006006c01d87dd0092009c1c2850b002b04641bf870b002a066c07a40498ade10c428b403b8002000c2b48431000a144200dc0010006006c3ee801f004f10c42b9401b85ca000c2c885690f8e0ab417c82610862118c288845b087a08a43e081af06fe0cf41d783f303de09c41754017804e005c034801b00761aa402a85f90c160954024802901ae196c161862e80ab00ec354860b06e60ec40248749081e016c304403b808600ec0d485f8807708cc3548043017e18fc3a4840f0cea1d8c39780f700b218ba00dc069002e009c354818f070a08cc03e8003003617e404c863f0e9200a420b840f063e111433a8763024a06f40b0805f0986030c05d832700cd006e034801b002e009c1c2800300761d2420786750ec603dc02a837f00e2016a02ac6a90c1100ee1c286a9000618ec1bf80550f7e103c33a805b0ec603dc038401b80d2005c013818f00860e7403a87490052105c207831f088a19d40408763033e068401d801a80eb1aa431f4069802e01a40134073800615ea034c00300d101c6064825d056e0dfc18380bf0466122414b83a1089a066c0be8015001e0172034c6a90af5019e3d287250925016e12e80430cea116c0408763033a03dc1d484b90e45016615e80ed0e360a44050827d03b6113202ac6a908050126170863a804f005c0138049006a14ca024c24f050a1f5c25f822d06260cbc1908213004200f430085f70a6d00f60c7831f0f7e0bdc20b84ab071a0f943de402d8fba144a013c003000a143200cc0030af1005e00b80370032196418886650bfa1d242078675008602040ce876301ee00a4118803300060c7c17b802704ba0df401680490176) (q (ReplayFast.packedGroup 3 0xc1014009801a001400080370006063c004806f0446103c208845b08ca09ac17b800f008605d419987c50026005c0ba80bf00220a9a00bc07d002b0264089400f801a00ec0074013851a0a6c02b400f806e00140068001031e01bc208846504d617e417f82d300a616f2006c00d002e003c0028037000e063c0008175000600dc00a80d50c1a04fc0a08013044602fc248827d003a011c06880e90c0e1c6c1838281021e0aa41eb8066802700040ba8031006e000c2378269033a118c3648675003a076c3b180e901ee181c38d801307e1005e0068017000205d425785ba802f003c01b801581c617e2007c421000a) (ReplayFast.packedGroup 2 0x1000a0ccc01b8003004608a401c861a8007000c29d4005800a08a43d18005006e062c3674005800a07ac01b40058a66000e00680010012001401b8003001601f4003801502ea08c419987c505a6035405f827d01d218540a080bd01a20f7a005c00d001200041698037001e002c07485bc801f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14130 : (runProg 6 (evenMask 217) (s14130,get4 s14130 0) p14130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h38 h39 h56 h64 h74 h85 h94 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6229 u10 10) u64 64) u74 74) u128 128)
  have u89 := (R (R (R (R Z6230 u10 10) u64 64) u74 74) u128 128)
  have u59 := (R (R (R (R Z6231 u10 10) u64 64) u74 74) u128 128)
  have u123 := (R (R (R (R Z6232 u10 10) u64 64) u74 74) u128 128)
  have u30 := (R (R (R (R (R Z7247 u10 10) u64 64) u74 74) u94 94) u128 128)
  have u35 := (R (R (R (R (R Z7264 u10 10) u64 64) u74 74) u99 99) u128 128)
  have u40 := (R (R (R (R (R Z7271 u10 10) u64 64) u74 74) u104 104) u128 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s14130 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u101 (R u65 Z1692 65) 101),Z3321,(R (R Z7212 u10 10) u74 74)⟩,⟨(R (R Z323 u8 8) u39 39),(R u108 Z2144 108),Z3724,(R (R Z323 u8 8) u39 39)⟩,⟨Z733,(R u108 Z2462 108),Z5454,Z733⟩,⟨(R u85 (R Z1094 u69 69) 85),(R u101 (R u85 Z2745 85) 101),(R (R Z6914 u10 10) u74 74),(R u85 (R Z1094 u69 69) 85)⟩⟩,⟨⟨Z35,(R (R u35 (R Z1791 u33 33) 35) u39 39),Z3386,(R (R (R (R Z7291 u10 10) u64 64) u74 74) u128 128)⟩,⟨(R u65 Z443 65),(R u108 Z2266 108),Z3792,(R u65 Z443 65)⟩,⟨Z770,(R u116 Z2570 116),Z6734,Z770⟩,⟨(R u24 Z1156 24),Z2841,Z6999,(R u24 Z1156 24)⟩⟩,⟨⟨(R u1 Z99 1),(R u101 Z1894 101),Z3545,Z7552⟩,⟨(R u108 Z610 108),(R u101 Z2316 101),Z3862,(R u108 Z610 108)⟩,⟨(R u65 Z866 65),(R u35 Z2613 35),Z6774,(R u65 Z866 65)⟩,⟨(R (R (R Z1354 u74 74) u89 89) u94 94),(R u57 Z2948 57),(R (R Z7051 u10 10) u74 74),(R (R (R Z1354 u74 74) u89 89) u94 94)⟩⟩,⟨⟨Z193,(R u101 Z2000 101),Z3663,(R (R Z7836 u64 64) u128 128)⟩,⟨(R u30 Z681 30),Z2380,(R Z4540 u56 56),(R u30 Z681 30)⟩,⟨Z989,(R u116 Z2698 116),(R (R Z6877 u64 64) u128 128),Z989⟩,⟨(R (R Z1496 u89 89) u94 94),(R u121 Z3144 121),Z7170,(R (R Z1496 u89 89) u94 94)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z1734 u33 33) u38 38),Z3352,(R (R Z7252 u10 10) u74 74)⟩,⟨(R Z349 u69 69),(R u108 Z2157 108),Z3750,(R Z349 u69 69)⟩,⟨Z747,(R (R Z2485 u104 104) u128 128),(R Z5713 u56 56),Z747⟩,⟨(R u24 Z1108 24),(R (R Z2776 u38 38) u56 56),Z6930,(R u24 Z1108 24)⟩⟩,⟨⟨(R u1 Z41 1),(R u40 (R u35 Z1825 35) 40),Z3403,Z7315⟩,⟨(R u91 Z544 91),(R u108 Z2275 108),Z3813,(R u91 Z544 91)⟩,⟨(R Z801 u8 8),(R u116 Z2578 116),Z6745,(R Z801 u8 8)⟩,⟨(R u85 Z1187 85),Z2855,(R (R Z7026 u64 64) u128 128),(R u85 Z1187 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1899 101),Z3575,Z7559⟩,⟨Z647,Z2332,Z3881,Z647⟩,⟨Z898,(R (R Z2646 u99 99) u123 123),Z6803,Z898⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R u121 Z2978 121),(R (R Z7081 u64 64) u128 128),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩⟩,⟨⟨Z247,(R (R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40) u56 56),Z3692,Z247⟩,⟨(R u30 Z691 30),Z2389,(R Z4709 u56 56),(R u30 Z691 30)⟩,⟨Z1003,(R u37 Z2706 37),Z6887,Z1003⟩,⟨(R u91 Z1584 91),(R u30 Z3178 30),(R (R Z7182 u10 10) u74 74),(R u91 Z1584 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1759,Z3373,(R (R Z7278 u10 10) u74 74)⟩,⟨Z381,(R u35 Z2188 35),Z3776,Z381⟩,⟨Z754,Z2537,Z6717,Z754⟩,⟨Z1114,Z2800,Z6953,Z1114⟩⟩,⟨⟨(R u65 Z64 65),(R u116 Z1860 116),Z3439,(R (R Z7387 u64 64) u128 128)⟩,⟨Z570,(R u37 Z2285 37),Z3830,Z570⟩,⟨Z818,(R u116 Z2582 116),(R (R Z6750 u10 10) u74 74),Z818⟩,⟨Z1193,(R u116 Z2886 116),(R (R Z7035 u64 64) u128 128),Z1193⟩⟩,⟨⟨(R Z163 u8 8),(R u101 Z1937 101),Z3620,(R (R Z7566 u64 64) u128 128)⟩,⟨(R Z669 u69 69),(R Z2354 u38 38),(R (R Z4033 u8 8) u56 56),(R Z669 u69 69)⟩,⟨Z930,(R u116 Z2684 116),Z6843,Z930⟩,⟨(R u27 Z1403 27),(R (R (R Z3074 u52 52) u59 59) u64 64),(R (R Z7094 u64 64) u128 128),(R u27 Z1403 27)⟩⟩,⟨⟨Z287,(R u57 Z2076 57),Z3708,Z287⟩,⟨Z712,Z2431,(R (R Z4855 u8 8) u56 56),Z712⟩,⟨(R u116 Z1025 116),(R Z2722 u21 21),Z6898,(R u116 Z1025 116)⟩,⟨(R u91 Z1596 91),(R (R Z3207 u94 94) u128 128),(R (R Z7188 u10 10) u74 74),(R u91 Z1596 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1763,Z3380,(R (R Z7284 u10 10) u74 74)⟩,⟨(R (R Z403 u88 88) u104 104),(R (R Z2222 u99 99) u123 123),Z3786,(R (R Z403 u88 88) u104 104)⟩,⟨Z759,Z2560,Z6728,Z759⟩,⟨Z1140,Z2804,(R (R Z6958 u64 64) u128 128),Z1140⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1889 101),Z3472,Z7525⟩,⟨(R u108 Z598 108),(R u101 Z2307 101),Z3854,(R u108 Z598 108)⟩,⟨(R u1 Z840 1),Z2586,(R (R Z6762 u10 10) u74 74),(R u1 Z840 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7039 u10 10) u74 74),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩⟩,⟨⟨Z189,(R u101 Z1941 101),Z3639,(R (R Z7758 u64 64) u128 128)⟩,⟨(R u30 Z674 30),Z2376,Z4328,(R u30 Z674 30)⟩,⟨(R u27 Z945 27),(R u116 Z2692 116),Z6871,(R u27 Z945 27)⟩,⟨(R u91 Z1428 91),(R u121 Z3132 121),(R (R Z7136 u64 64) u128 128),(R u91 Z1428 91)⟩⟩,⟨⟨(R Z297 u69 69),Z2117,Z3718,(R Z297 u69 69)⟩,⟨Z726,(R u40 Z2437 40),(R (R Z4885 u8 8) u56 56),Z726⟩,⟨(R u85 Z1070 85),(R u101 (R u85 Z2736 85) 101),(R (R Z6903 u10 10) u74 74),(R u85 Z1070 85)⟩,⟨(R u30 (R u24 Z1617 24) 30),Z3257,(R (R (R (R Z7201 u10 10) u64 64) u74 74) u128 128),(R u30 (R u24 Z1617 24) 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u101 (R u65 Z1703 65) 101),Z3337,(R (R Z7213 u10 10) u74 74)⟩,⟨Z332,(R u108 Z2145 108),Z3743,Z332⟩,⟨Z735,Z2465,(R Z5460 u56 56),Z735⟩,⟨Z1095,(R u101 (R u85 Z2746 85) 101),(R (R Z6915 u10 10) u74 74),Z1095⟩⟩,⟨⟨(R u1 Z36 1),Z1818,Z3388,(R (R (R (R Z7292 u10 10) u64 64) u74 74) u128 128)⟩,⟨(R (R Z455 u74 74) u89 89),(R u108 Z2271 108),Z3805,(R (R Z455 u74 74) u89 89)⟩,⟨Z777,(R u116 Z2571 116),Z6738,Z777⟩,⟨(R u24 Z1157 24),Z2842,(R (R Z7000 u64 64) u128 128),(R u24 Z1157 24)⟩⟩,⟨⟨(R u35 (R u1 Z101 1) 35),(R u101 Z1895 101),Z3547,Z7554⟩,⟨(R u108 Z611 108),(R u101 Z2317 101),Z3866,(R u108 Z611 108)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2616 u52 52) u59 59),Z6776,(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R Z1356 u74 74) u89 89) u94 94),(R u57 Z2949 57),(R (R (R (R Z7052 u10 10) u64 64) u74 74) u128 128),(R (R (R Z1356 u74 74) u89 89) u94 94)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z2009 u99 99) u104 104),Z3689,Z7840⟩,⟨(R u30 Z685 30),Z2381,Z4544,(R u30 Z685 30)⟩,⟨(R u24 Z995 24),(R u116 Z2699 116),(R (R Z6882 u64 64) u128 128),(R u24 Z995 24)⟩,⟨(R u30 Z1516 30),(R u121 Z3150 121),(R (R Z7171 u64 64) u128 128),(R u30 Z1516 30)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1735 u33 33) u38 38),Z3353,(R (R Z7254 u10 10) u74 74)⟩,⟨(R Z350 u69 69),Z2160,Z3756,(R Z350 u69 69)⟩,⟨Z751,(R u57 Z2490 57),Z6713,Z751⟩,⟨(R u30 (R u24 Z1109 24) 30),(R (R Z2777 u38 38) u56 56),(R (R Z6931 u64 64) u128 128),(R u30 (R u24 Z1109 24) 30)⟩⟩,⟨⟨(R u1 Z42 1),(R u40 Z1831 40),Z3432,Z7359⟩,⟨(R u91 Z546 91),Z2276,Z3816,(R u91 Z546 91)⟩,⟨Z805,(R u116 Z2579 116),(R (R Z6747 u64 64) u128 128),Z805⟩,⟨(R u85 Z1188 85),Z2856,Z7028,(R u85 Z1188 85)⟩⟩,⟨⟨(R u65 Z125 65),(R u101 Z1901 101),Z3577,(R (R Z7560 u64 64) u128 128)⟩,⟨Z660,(R Z2350 u38 38),(R Z3894 u8 8),Z660⟩,⟨Z905,(R u116 Z2675 116),Z6804,Z905⟩,⟨(R u91 Z1379 91),(R u121 Z2979 121),Z7085,(R u91 Z1379 91)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u56 56),Z3694,(R (R Z269 u8 8) u38 38)⟩,⟨Z699,(R Z2406 u39 39),(R Z4803 u8 8),Z699⟩,⟨(R u24 Z1006 24),(R u37 Z2708 37),Z6891,(R u24 Z1006 24)⟩,⟨(R u91 Z1590 91),Z3192,(R (R Z7183 u10 10) u74 74),(R u91 Z1590 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1760,Z3375,(R (R Z7280 u10 10) u74 74)⟩,⟨Z384,(R (R Z2193 u44 44) u59 59),Z3780,Z384⟩,⟨Z755,Z2541,Z6721,Z755⟩,⟨(R u85 Z1127 85),Z2801,Z6954,(R u85 Z1127 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u116 (R u108 Z1864 108) 116),Z3441,(R (R Z7410 u64 64) u128 128)⟩,⟨Z582,(R u37 Z2290 37),Z3833,Z582⟩,⟨Z824,(R u116 Z2583 116),(R (R Z6754 u10 10) u74 74),Z824⟩,⟨Z1194,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R Z7036 u64 64) u128 128),Z1194⟩⟩,⟨⟨(R Z164 u8 8),(R u101 Z1938 101),Z3632,Z7754⟩,⟨(R Z670 u69 69),Z2358,(R (R Z4036 u8 8) u56 56),(R Z670 u69 69)⟩,⟨Z932,(R u116 Z2685 116),Z6845,Z932⟩,⟨(R u91 Z1422 91),(R (R (R Z3076 u44 44) u52 52) u59 59),Z7131,(R u91 Z1422 91)⟩⟩,⟨⟨(R Z294 u69 69),(R u57 Z2080 57),Z3712,(R Z294 u69 69)⟩,⟨(R (R Z720 u74 74) u94 94),Z2432,(R Z4861 u8 8),(R (R Z720 u74 74) u94 94)⟩,⟨(R u116 Z1030 116),(R u101 Z2729 101),(R (R Z6900 u64 64) u128 128),(R u116 Z1030 116)⟩,⟨(R u91 Z1597 91),Z3211,(R (R Z7196 u10 10) u74 74),(R u91 Z1597 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u35 Z1773 35),Z3382,(R (R Z7285 u10 10) u74 74)⟩,⟨(R (R Z404 u88 88) u104 104),(R u108 Z2252 108),Z3787,(R (R Z404 u88 88) u104 104)⟩,⟨Z760,Z2561,Z6729,Z760⟩,⟨(R (R Z1147 u88 88) u94 94),Z2805,Z6995,(R (R Z1147 u88 88) u94 94)⟩⟩,⟨⟨Z88,(R u101 Z1890 101),Z3475,Z7526⟩,⟨(R u108 Z600 108),(R u101 Z2310 101),Z3858,(R u108 Z600 108)⟩,⟨(R (R Z852 u21 21) u25 25),Z2587,(R (R (R (R Z6763 u10 10) u64 64) u74 74) u128 128),(R (R Z852 u21 21) u25 25)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R u121 Z2932 121),(R (R Z7043 u10 10) u74 74),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩⟩,⟨⟨Z190,(R Z1957 u104 104),Z3642,(R (R Z7762 u64 64) u128 128)⟩,⟨Z675,Z2377,Z4516,Z675⟩,⟨(R u27 Z954 27),(R u116 Z2695 116),Z6872,(R u27 Z954 27)⟩,⟨(R u85 Z1487 85),(R u121 Z3136 121),Z7160,(R u85 Z1487 85)⟩⟩,⟨⟨(R Z298 u69 69),Z2122,Z3719,(R Z298 u69 69)⟩,⟨Z728,Z2439,(R (R Z4894 u8 8) u56 56),Z728⟩,⟨(R u85 (R Z1089 u69 69) 85),(R u101 Z2738 101),(R (R Z6907 u10 10) u74 74),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u30 (R u24 Z1620 24) 30),(R (R Z3259 u123 123) u128 128),(R (R Z7205 u10 10) u74 74),(R u30 (R u24 Z1620 24) 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u101 (R u65 Z1704 65) 101),Z3341,(R (R (R (R Z7214 u10 10) u64 64) u74 74) u128 128)⟩,⟨Z334,(R u108 Z2154 108),Z3746,Z334⟩,⟨Z739,(R u108 Z2468 108),(R Z5469 u56 56),Z739⟩,⟨(R u30 (R u24 Z1106 24) 30),Z2753,(R (R (R (R Z6916 u10 10) u64 64) u74 74) u128 128),(R u30 (R u24 Z1106 24) 30)⟩⟩,⟨⟨(R u1 Z38 1),(R u40 (R u35 Z1819 35) 40),Z3390,Z7310⟩,⟨(R u27 Z522 27),(R u108 Z2272 108),Z3810,(R u27 Z522 27)⟩,⟨Z787,Z2573,Z6742,Z787⟩,⟨(R u24 Z1158 24),Z2853,Z7024,(R u24 Z1158 24)⟩⟩,⟨⟨(R u65 Z115 65),(R u101 Z1896 101),Z3550,Z7555⟩,⟨Z618,(R u101 Z2322 101),Z3868,Z618⟩,⟨(R u85 (R u65 Z875 65) 85),(R u116 Z2621 116),(R (R Z6792 u64 64) u128 128),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1357 u74 74) u89 89),(R u57 Z2954 57),Z7058,(R (R Z1357 u74 74) u89 89)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u56 56),Z3690,(R (R Z7841 u64 64) u128 128)⟩,⟨Z686,Z2382,Z4548,Z686⟩,⟨(R u24 Z1000 24),Z2700,(R (R Z6883 u64 64) u128 128),(R u24 Z1000 24)⟩,⟨(R u27 Z1570 27),Z3158,(R (R Z7174 u10 10) u74 74),(R u27 Z1570 27)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1736 u33 33),Z3359,(R (R Z7255 u10 10) u74 74)⟩,⟨(R Z352 u69 69),Z2170,Z3763,(R Z352 u69 69)⟩,⟨Z752,(R u57 Z2499 57),(R (R Z6714 u10 10) u74 74),Z752⟩,⟨(R u30 (R u24 Z1110 24) 30),(R (R Z2779 u38 38) u56 56),(R (R Z6945 u64 64) u128 128),(R u30 (R u24 Z1110 24) 30)⟩⟩,⟨⟨(R u1 Z45 1),(R u116 (R u108 Z1858 108) 116),Z3433,Z7360⟩,⟨Z560,(R u37 Z2278 37),Z3823,Z560⟩,⟨Z808,(R u116 Z2580 116),(R (R Z6748 u10 10) u74 74),Z808⟩,⟨(R u85 Z1189 85),Z2857,(R (R Z7030 u64 64) u128 128),(R u85 Z1189 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u101 (R Z1904 u69 69) 101),Z3579,Z7564⟩,⟨(R Z666 u69 69),(R Z2351 u38 38),(R Z4008 u8 8),(R Z666 u69 69)⟩,⟨Z906,(R u116 Z2677 116),(R (R Z6805 u64 64) u128 128),Z906⟩,⟨(R u91 Z1380 91),(R u121 Z2980 121),Z7089,(R u91 Z1380 91)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),Z3696,(R (R Z270 u8 8) u38 38)⟩,⟨Z701,Z2429,(R (R Z4809 u8 8) u56 56),Z701⟩,⟨Z1018,(R u37 Z2712 37),Z6895,Z1018⟩,⟨(R u91 Z1591 91),Z3201,(R (R Z7185 u10 10) u74 74),(R u91 Z1591 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1761,Z3376,(R (R Z7281 u10 10) u74 74)⟩,⟨Z390,(R u108 Z2197 108),Z3783,Z390⟩,⟨Z757,Z2547,Z6725,Z757⟩,⟨(R u85 Z1128 85),Z2802,Z6956,(R u85 Z1128 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u37 Z1885 37),Z3443,(R (R Z7452 u64 64) u128 128)⟩,⟨(R (R Z588 u10 10) u44 44),(R u37 Z2291 37),Z3835,(R (R Z588 u10 10) u44 44)⟩,⟨Z828,Z2584,(R (R Z6758 u10 10) u74 74),Z828⟩,⟨(R Z1199 u88 88),(R u57 Z2924 57),(R (R Z7037 u10 10) u74 74),(R Z1199 u88 88)⟩⟩,⟨⟨Z172,(R u101 Z1939 101),Z3633,Z7756⟩,⟨Z671,Z2365,(R Z4040 u8 8),Z671⟩,⟨Z933,(R u116 Z2686 116),(R (R Z6847 u64 64) u128 128),Z933⟩,⟨(R u91 Z1423 91),(R u116 (R u108 Z3092 108) 116),Z7132,(R u91 Z1423 91)⟩⟩,⟨⟨(R Z295 u69 69),(R u121 Z2096 121),Z3713,(R Z295 u69 69)⟩,⟨(R (R Z723 u74 74) u94 94),Z2433,(R (R Z4864 u8 8) u56 56),(R (R Z723 u74 74) u94 94)⟩,⟨(R u116 Z1031 116),(R u101 Z2732 101),(R (R Z6901 u10 10) u74 74),(R u116 Z1031 116)⟩,⟨(R u91 Z1598 91),Z3225,(R (R Z7199 u10 10) u74 74),(R u91 Z1598 91)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u35 (R Z1787 u33 33) 35) u39 39),Z3384,(R (R (R (R Z7286 u10 10) u64 64) u74 74) u128 128)⟩,⟨(R (R Z405 u88 88) u104 104),(R u108 Z2253 108),Z3789,(R (R Z405 u88 88) u104 104)⟩,⟨Z765,(R Z2563 u52 52),(R (R Z6730 u64 64) u128 128),Z765⟩,⟨Z1148,Z2806,Z6996,Z1148⟩⟩,⟨⟨(R u1 Z89 1),(R u101 Z1891 101),Z3477,Z7528⟩,⟨Z608,(R u101 Z2311 101),Z3859,Z608⟩,⟨(R u65 Z859 65),Z2594,Z6765,(R u65 Z859 65)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R u121 Z2940 121),(R (R Z7047 u10 10) u74 74),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩⟩,⟨⟨Z191,(R u101 Z1998 101),Z3645,(R (R Z7768 u64 64) u128 128)⟩,⟨(R u30 Z679 30),Z2378,Z4532,(R u30 Z679 30)⟩,⟨(R u91 Z967 91),(R u116 Z2696 116),(R (R Z6873 u64 64) u128 128),(R u91 Z967 91)⟩,⟨(R u85 Z1488 85),(R u121 Z3137 121),(R (R Z7162 u64 64) u128 128),(R u85 Z1488 85)⟩⟩,⟨⟨Z300,Z2134,Z3721,Z300⟩,⟨Z729,(R u40 Z2444 40),Z5138,Z729⟩,⟨(R u85 (R Z1091 u69 69) 85),(R u101 Z2740 101),(R (R Z6911 u10 10) u74 74),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R Z3260 u123 123) u128 128),(R (R Z7209 u10 10) u74 74),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1712,Z3351,(R (R Z7251 u10 10) u74 74)⟩,⟨(R Z348 u69 69),(R u108 Z2155 108),Z3747,(R Z348 u69 69)⟩,⟨Z742,(R u108 Z2474 108),Z5598,Z742⟩,⟨(R u24 Z1107 24),(R (R Z2774 u38 38) u56 56),Z6918,(R u24 Z1107 24)⟩⟩,⟨⟨(R u1 Z39 1),(R u35 Z1822 35),Z3401,Z7314⟩,⟨(R u27 Z531 27),(R u108 Z2274 108),Z3811,(R u27 Z531 27)⟩,⟨(R Z799 u8 8),Z2574,Z6743,(R Z799 u8 8)⟩,⟨(R u85 Z1186 85),Z2854,Z7025,(R u85 Z1186 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1898 101),Z3574,(R (R Z7556 u64 64) u128 128)⟩,⟨Z640,Z2329,Z3875,Z640⟩,⟨Z883,(R u116 Z2627 116),Z6800,Z883⟩,⟨(R (R (R Z1358 u74 74) u89 89) u94 94),(R u121 Z2976 121),Z7065,(R (R (R Z1358 u74 74) u89 89) u94 94)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40),Z3691,(R (R Z7852 u64 64) u128 128)⟩,⟨(R u30 Z687 30),Z2386,(R Z4657 u56 56),(R u30 Z687 30)⟩,⟨(R u24 Z1001 24),(R u37 Z2703 37),(R (R Z6884 u10 10) u74 74),(R u24 Z1001 24)⟩,⟨(R u91 Z1580 91),(R u30 Z3167 30),(R (R Z7178 u10 10) u74 74),(R u91 Z1580 91)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1755,Z3372,(R (R (R (R Z7256 u10 10) u64 64) u74 74) u128 128)⟩,⟨Z380,(R u35 Z2181 35),Z3775,Z380⟩,⟨Z753,(R u121 Z2516 121),Z6715,Z753⟩,⟨(R u24 Z1111 24),Z2781,Z6949,(R u24 Z1111 24)⟩⟩,⟨⟨(R u65 Z62 65),(R u108 Z1859 108),Z3437,(R (R Z7361 u64 64) u128 128)⟩,⟨Z565,(R u37 Z2284 37),Z3824,Z565⟩,⟨Z812,(R u116 Z2581 116),(R (R Z6749 u10 10) u74 74),Z812⟩,⟨(R u85 Z1190 85),Z2858,Z7034,(R u85 Z1190 85)⟩⟩,⟨⟨Z141,(R u101 Z1936 101),Z3613,(R (R Z7565 u64 64) u128 128)⟩,⟨(R Z668 u69 69),(R Z2353 u38 38),(R Z4012 u8 8),(R Z668 u69 69)⟩,⟨Z909,(R u116 Z2679 116),Z6842,Z909⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u121 Z2982 121),Z7092,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R u57 Z2067 57),Z3707,(R (R Z271 u8 8) u38 38)⟩,⟨Z706,Z2430,(R Z4852 u8 8),Z706⟩,⟨(R u116 Z1019 116),(R u37 Z2714 37),Z6896,(R u116 Z1019 116)⟩,⟨(R u91 Z1592 91),(R (R Z3206 u94 94) u128 128),(R (R Z7186 u10 10) u74 74),(R u91 Z1592 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1762,Z3378,(R (R (R (R Z7282 u10 10) u64 64) u74 74) u128 128)⟩,⟨(R (R Z402 u88 88) u104 104),(R u108 Z2203 108),Z3784,(R (R Z402 u88 88) u104 104)⟩,⟨Z758,Z2551,Z6726,Z758⟩,⟨(R u85 Z1131 85),Z2803,Z6957,(R u85 Z1131 85)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u39 39),Z3463,(R (R Z7487 u64 64) u128 128)⟩,⟨Z596,(R u101 Z2304 101),Z3839,Z596⟩,⟨(R u1 Z833 1),Z2585,(R (R Z6761 u10 10) u74 74),(R u1 Z833 1)⟩,⟨(R u24 Z1202 24),(R u57 Z2926 57),(R (R Z7038 u10 10) u74 74),(R u24 Z1202 24)⟩⟩,⟨⟨Z188,(R u101 Z1940 101),Z3635,Z7757⟩,⟨Z673,Z2369,Z4272,Z673⟩,⟨Z934,(R u116 Z2690 116),Z6869,Z934⟩,⟨(R u91 Z1424 91),(R u116 (R u108 Z3098 108) 116),Z7134,(R u91 Z1424 91)⟩⟩,⟨⟨(R Z296 u69 69),Z2112,Z3716,(R Z296 u69 69)⟩,⟨Z724,Z2435,(R (R Z4879 u8 8) u56 56),Z724⟩,⟨(R u116 Z1035 116),(R u101 Z2734 101),(R (R Z6902 u10 10) u74 74),(R u116 Z1035 116)⟩,⟨Z1606,Z3251,(R (R Z7200 u10 10) u74 74),Z1606⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u35 (R Z1788 u33 33) 35) u39 39),Z3385,(R (R Z7290 u10 10) u74 74)⟩,⟨(R (R Z429 u10 10) u25 25),(R u108 Z2262 108),Z3791,(R (R Z429 u10 10) u25 25)⟩,⟨Z768,(R u116 Z2568 116),(R (R Z6731 u10 10) u74 74),Z768⟩,⟨(R u24 Z1154 24),(R (R Z2830 u39 39) u56 56),Z6998,(R u24 Z1154 24)⟩⟩,⟨⟨(R u35 (R u1 Z92 1) 35),(R u101 Z1892 101),Z3489,(R (R Z7530 u64 64) u128 128)⟩,⟨(R u108 Z609 108),(R u101 Z2313 101),Z3861,(R u108 Z609 108)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u35 Z2606 35),Z6769,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u30 Z1318 30),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7050 u10 10) u74 74),(R u30 Z1318 30)⟩⟩,⟨⟨Z192,(R u101 Z1999 101),Z3661,Z7834⟩,⟨Z680,Z2379,Z4536,Z680⟩,⟨Z985,(R u116 Z2697 116),Z6876,Z985⟩,⟨(R u85 Z1493 85),(R u121 Z3138 121),(R (R Z7166 u64 64) u128 128),(R u85 Z1493 85)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z2140 u10 10) u44 44),Z3722,(R (R Z322 u8 8) u39 39)⟩,⟨Z732,(R u40 Z2450 40),(R Z5144 u56 56),Z732⟩,⟨(R u85 (R Z1093 u69 69) 85),(R u101 (R u85 Z2742 85) 101),(R (R Z6912 u10 10) u74 74),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),Z3319,(R (R Z7210 u10 10) u74 74),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14130 ok14130)
