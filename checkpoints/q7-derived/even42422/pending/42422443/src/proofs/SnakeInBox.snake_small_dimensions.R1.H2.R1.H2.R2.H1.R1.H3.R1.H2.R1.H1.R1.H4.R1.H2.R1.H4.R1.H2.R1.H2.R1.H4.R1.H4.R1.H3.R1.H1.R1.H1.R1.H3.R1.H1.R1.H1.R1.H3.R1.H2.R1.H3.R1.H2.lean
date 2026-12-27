import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s29791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 57349) (lf 57349)) (node (lf 53330676293663) (lf 1044909888327450632) (lf 53330676293663) (lf 53330676293663)) (node (lf 6912925767) (lf 1062926485121794060) (lf 6912925767) (lf 6912925767)) (lf 8855513644349823500462)) (node (node (lf 95118293082253) (lf 1144019868133081152) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339370061833) (lf 1044933530176258074) (lf 31339370061833) (lf 31339370061833)) (node (lf 14832803989) (lf 87970862596116) (lf 14832803989) (lf 14832803989)) (lf 13872528070710259417144)) (node (node (lf 117110136316053) (lf 9371909845535072895004) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751733905) (lf 130853897093200) (lf 106114751733905) (lf 106114751733905)) (node (lf 9371954918371161194702) (lf 792721500716531744) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889590881)) (node (node (lf 51129237069845) (lf 138554572636284) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325083) (lf 9127378952) (lf 12819325083) (lf 12819325083)) (node (lf 66527500738601) (lf 1044956066809086022) (lf 66527500738601) (lf 66527500738601)) (lf 3178789))) (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 106113677893785) (lf 98415686582284) (lf 106113677893785) (lf 106113677893785)) (node (lf 1794253) (lf 6493947546356924235790) (lf 1794253) (lf 1794253)) (lf 1153054011731804336)) (node (node (lf 96217938927759) (lf 774704908015468568) (lf 96217938927759) (lf 96217938927759)) (node (lf 15772016813) (lf 98418102501424) (lf 15772016813) (lf 15772016813)) (node (lf 6376087579) (lf 9932767252) (lf 6376087579) (lf 6376087579)) (lf 16980598971)) (node (node (lf 10671546515) (lf 1116987276192055326) (lf 10671546515) (lf 10671546515)) (node (lf 3825639445) (lf 15839158380) (lf 3825639445) (lf 3825639445)) (node (lf 70925010214945) (lf 1071944679627030560) (lf 70925010214945) (lf 70925010214945)) (lf 141303419248833)) (node (node (lf 121506840682651) (lf 1135039059975962682) (lf 121506840682651) (lf 121506840682651)) (node (lf 1423205655862738972) (lf 129751499767816) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 7449976939) (lf 15972810832) (lf 7449976939) (lf 7449976939)) (lf 3473719))) (node (node (node (lf 1105927) (lf 810733704497758236) (lf 1105927) (lf 1105927)) (node (lf 319523) (lf 12013649934) (lf 319523) (lf 319523)) (node (lf 5436465167) (lf 9530032142) (lf 5436465167) (lf 5436465167)) (lf 1859795)) (node (node (lf 97317584773257) (lf 1144046256949018648) (lf 97317584773257) (lf 97317584773257)) (node (lf 61026184060943) (lf 120954265763910) (lf 61026184060943) (lf 61026184060943)) (node (lf 12839492374438441861148) (lf 720660607472500762) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224653533)) (node (node (lf 88520954929289) (lf 9371756729744811786280) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466535) (lf 1112516666208354398) (lf 1466535) (lf 1466535)) (node (lf 1053968771944571042) (lf 11811733552) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3195149)) (node (node (lf 52229017165851) (lf 1080990369439334496) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325179) (lf 6493920523659648335884) (lf 17114325179) (lf 17114325179)) (node (lf 200119438647402) (lf 1153052355081388112) (lf 200119438647402) (lf 200119438647402)) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 136350985748600) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342766243) (lf 12013699092) (lf 11342766243) (lf 11342766243)) (node (lf 102157552558725185994768402) (lf 127552879132686) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16443547861)) (node (node (lf 14161240211) (lf 837764099160358940) (lf 14161240211) (lf 14161240211)) (node (lf 16040452239) (lf 2023504) (lf 16040452239) (lf 16040452239)) (node (lf 9298167940976811344028) (lf 1153006175592693786) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304358887615)) (node (node (lf 85232590957988797898440714) (lf 1008905284121002036) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825541145) (lf 81372987424776) (lf 3825541145) (lf 3825541145)) (node (lf 108203214755541699262988326) (lf 8560289146082511536176) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375385)) (node (node (lf 122606352326799) (lf 806225706286743560) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115288670369) (lf 792710504929165324) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826438291503) (lf 8560289170271767347292) (lf 69826438291503) (lf 69826438291503)) (lf 3342685)))) (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 10625756950164884652056) (lf 1153019920025387016) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 5436399625) (lf 122055186694156) (lf 5436399625) (lf 5436399625)) (lf 132507192107241)) (node (node (lf 918828891648401540) (lf 1144031962760986710) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128104447402121) (lf 87965628260384) (lf 128104447402121) (lf 128104447402121)) (node (lf 1761367) (lf 792714903646765076) (lf 1761367) (lf 1761367)) (lf 1153058410315284712)) (node (node (lf 7822230218758660702340) (lf 9371954881531346681884) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8855301943827497320592) (lf 140749501890640) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9371954918370892693662) (lf 87966299504672) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 14167680482238421467200)) (node (node (lf 18143888187405) (lf 8264979113515059462196) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362559541) (lf 1071931485487415304) (lf 4362559541) (lf 4362559541)) (node (lf 136904835916005) (lf 1044957166320730182) (lf 136904835916005) (lf 136904835916005)) (lf 3309861))) (node (node (node (lf 872488965) (lf 16107307075) (lf 872488965) (lf 872488965)) (node (lf 123708011454621) (lf 16577036300) (lf 123708011454621) (lf 123708011454621)) (node (lf 1925339) (lf 8559982882616152113166) (lf 1925339) (lf 1925339)) (lf 2023669)) (node (node (lf 927837190414786694) (lf 9297861658262689251352) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 128654538801314) (lf 990890336124108848) (lf 128654538801314) (lf 128654538801314)) (node (lf 16846135515) (lf 1062930883168305172) (lf 16846135515) (lf 16846135515)) (lf 16846119099)) (node (node (lf 14429642887) (lf 1080987066475216926) (lf 14429642887) (lf 14429642887)) (node (lf 7852171285) (lf 16577839214) (lf 7852171285) (lf 7852171285)) (node (lf 123710025212065) (lf 127554087092256) (lf 123710025212065) (lf 123710025212065)) (lf 9482770506746634698944)) (node (node (lf 88521223348365) (lf 9298167925027583557696) (lf 88521223348365) (lf 88521223348365)) (node (lf 8523358271) (lf 8560289124092278980616) (lf 8523358271) (lf 8523358271)) (node (lf 15906726115) (lf 1062970465587003472) (lf 15906726115) (lf 15906726115)) (lf 3277117))) (node (node (node (lf 2617368583) (lf 756691608480841758) (lf 2617368583) (lf 2617368583)) (node (lf 6778429475) (lf 1044933529370951694) (lf 6778429475) (lf 6778429475)) (node (lf 7449862223) (lf 1062927584633339918) (lf 7449862223) (lf 7449862223)) (lf 2007157)) (node (node (lf 792721505079378056) (lf 7895918118056491204636) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11879702695) (lf 127555362160710) (lf 11879702695) (lf 11879702695)) (node (lf 139103322218715) (lf 8560009910810986151962) (lf 139103322218715) (lf 139103322218715)) (lf 1153060609606910172)) (node (node (lf 101715631349897) (lf 9298023796645367906344) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023615) (lf 630578719320277000) (lf 2023615) (lf 2023615)) (node (lf 7852630117) (lf 999895880608383024) (lf 7852630117) (lf 7852630117)) (lf 3326221)) (node (node (lf 17044242358287) (lf 9298276029010826690656) (lf 17044242358287) (lf 17044242358287)) (node (lf 1581121) (lf 8117234002149041668108) (lf 1581121) (lf 1581121)) (node (lf 132507057823917) (lf 130856648556636) (lf 132507057823917) (lf 132507057823917)) (lf 3293521))) (node (node (node (lf 756688309476966532) (lf 864790094165835828) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11745419427) (lf 1044933529773604884) (lf 11745419427) (lf 11745419427)) (node (lf 14430134419) (lf 8560280120191559106574) (lf 14430134419) (lf 14430134419)) (lf 1040503)) (node (node (lf 29139004497941) (lf 1135001674567352348) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 135804450734160) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 1044919782925271066) (lf 1826911) (lf 1826911)) (lf 9445881521099734106334)) (node (node (lf 837756402579759250) (lf 864793394579767354) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622745) (lf 693629114774667272) (lf 12416622745) (lf 12416622745)) (node (lf 1108016365787996386) (lf 122052099571782) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3162395)) (node (node (lf 122606218076303) (lf 98415418064904) (lf 122606218076303) (lf 122606218076303)) (node (lf 869299194036617376) (lf 76971183226892) (lf 869299194036617376) (lf 869299194036617376)) (lf 13503584176538181550126) (lf 3440993)))) (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (node (lf 88521357631641) (lf 666609718650896396) (lf 88521357631641) (lf 88521357631641)) (node (lf 745551) (lf 140746884644876) (lf 745551) (lf 745551)) (lf 132507192074417)) (node (node (lf 25840603750407) (lf 131956697333860) (lf 25840603750407) (lf 25840603750407)) (node (lf 128105521160329) (lf 87968916832288) (lf 128105521160329) (lf 128105521160329)) (node (lf 1108007568553951382) (lf 81369229738004) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153058410315186360)) (node (node (lf 2080579607) (lf 9372062967922403770396) (lf 2080579607) (lf 2080579607)) (node (lf 417827) (lf 14765416540) (lf 417827) (lf 417827)) (node (lf 70925010329693) (lf 1062937480237989920) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002305)) (node (node (lf 51129505521677) (lf 1080987067951611956) (lf 51129505521677) (lf 51129505521677)) (node (lf 8389091381) (lf 999873890375827464) (lf 8389091381) (lf 8389091381)) (node (lf 132506789388457) (lf 1071984262045827142) (lf 132506789388457) (lf 132506789388457)) (lf 3178801))) (node (node (node (lf 106501) (lf 138554572242955) (lf 106501) (lf 106501)) (node (lf 123708011454609) (lf 1044933529236733964) (lf 123708011454609) (lf 123708011454609)) (node (lf 1679501) (lf 8117288046444081840142) (lf 1679501) (lf 1679501)) (lf 2007219)) (node (node (lf 88520417992845) (lf 8264898033328603856920) (lf 88520417992845) (lf 88520417992845)) (node (lf 11879686285) (lf 12013142086) (lf 11879686285) (lf 11879686285)) (node (lf 14967070875) (lf 122055723565076) (lf 14967070875) (lf 14967070875)) (lf 70926889492573)) (node (node (lf 18143619751945) (lf 837764099965665320) (lf 18143619751945) (lf 18143619751945)) (node (lf 134152566751380) (lf 17181892736) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709958095008) (lf 8191345248612301635616) (lf 123709958095008) (lf 123709958095008)) (lf 3195139)) (node (node (lf 720662262378037388) (lf 1135039060378615872) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8523341871) (lf 8781713103371979554824) (lf 8523341871) (lf 8523341871)) (node (lf 16846282987) (lf 1062971565098647632) (lf 16846282987) (lf 16846282987)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 94569275457576) (lf 11208302727) (lf 11208302727)) (node (lf 1315106069458206724) (lf 1112473780288176148) (lf 1315106069458206724) (lf 1315106069458206724)) (node (lf 14966972559) (lf 990869989521752078) (lf 14966972559) (lf 14966972559)) (lf 8389566565)) (node (node (lf 1812111379) (lf 9371657643955939688476) (lf 1812111379) (lf 1812111379)) (node (lf 97318524477583) (lf 130853897093190) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709890928845) (lf 8560081968405024210970) (lf 123709890928845) (lf 123709890928845)) (lf 70927023726687)) (node (node (lf 828746454143238280) (lf 9371954888128416448552) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361316282518) (lf 639585919246123016) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 134706081112293) (lf 122057602613296) (lf 134706081112293) (lf 134706081112293)) (lf 3260687)) (node (node (lf 86441664369572614550798358) (lf 1117024664285020260) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362477601) (lf 693631313797922828) (lf 4362477601) (lf 4362477601)) (node (lf 9298240007368016167084) (lf 130856782774366) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3490133))) (node (node (node (lf 122891) (lf 1135006071808557108) (lf 122891) (lf 122891)) (node (lf 8486285992611741450374) (lf 98416626024474) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1531287651155091538) (lf 6493947549655459119124) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 2089207)) (node (node (lf 83418980732527781374738436) (lf 8486313007608072929308) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 167130062790696) (lf 135804584968272) (lf 167130062790696) (lf 167130062790696)) (node (lf 69825498701855) (lf 120956614574106) (lf 69825498701855) (lf 69825498701855)) (lf 9408965512754617893054)) (node (node (lf 981886983952621714) (lf 131954281644096) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711688377) (lf 720650711867850760) (lf 16711688377) (lf 16711688377)) (node (lf 1108016365720846502) (lf 140746078945350) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3326235)) (node (node (lf 8191075032088930599054) (lf 9127223304) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1153027619828400288) (lf 1044912086343794700) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 140203907735783) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 106113677910169) (lf 1112485874379390988) (lf 106113677910169) (lf 106113677910169)) (node (lf 876611) (lf 666610814874189838) (lf 876611) (lf 876611)) (lf 141303419347121)) (node (node (lf 9961593105864873598986) (lf 138554572406908) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8560118009301034123400) (lf 16577200160) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6376104027) (lf 1044916484390305812) (lf 6376104027) (lf 6376104027)) (lf 8523833403)) (node (node (lf 10268893331) (lf 810742501530304542) (lf 10268893331) (lf 10268893331)) (node (lf 1466531) (lf 14899142750) (lf 1466531) (lf 1466531)) (node (lf 70925010329633) (lf 990879885126402080) (lf 70925010329633) (lf 70925010329633)) (lf 141304224751809)) (node (node (lf 6241361941) (lf 8265006138411358617658) (lf 6241361941) (lf 6241361941)) (node (lf 8389140509) (lf 1152996279988125704) (lf 8389140509) (lf 8389140509)) (node (lf 1080992019110461608) (lf 14764703824) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3326257))) (node (node (node (lf 1122437) (lf 810731505474502680) (lf 1122437) (lf 1122437)) (node (lf 8265006124671624773776) (lf 98415820718094) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1695823) (lf 8191147080333092323342) (lf 1695823) (lf 1695823)) (lf 2023603)) (node (node (lf 97317584773263) (lf 1008900884732313624) (lf 97317584773263) (lf 97317584773263)) (node (lf 129754184654988) (lf 974918) (lf 129754184654988) (lf 129754184654988)) (node (lf 68725987057755) (lf 140747421515796) (lf 68725987057755) (lf 68725987057755)) (lf 141304224768221)) (node (node (lf 10330428896601853558792) (lf 6862999535715749363752) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515687) (lf 1071977669606621276) (lf 1515687) (lf 1515687)) (node (lf 1859683) (lf 9445723845626832846880) (lf 1859683) (lf 1859683)) (lf 3178761)) (node (node (lf 990878240020267148) (lf 9372081002112122585152) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 78074720927756) (lf 12953575583) (lf 12953575583)) (node (lf 1941613) (lf 1071984262045827152) (lf 1941613) (lf 1941613)) (lf 3162443))) (node (node (node (lf 1122313) (lf 1144006673993547816) (lf 1122313) (lf 1122313)) (node (lf 6912548903) (lf 98416223371284) (lf 6912548903) (lf 6912548903)) (node (lf 184724396580942) (lf 1071934784022380558) (lf 184724396580942) (lf 184724396580942)) (lf 16712114357)) (node (node (lf 10134659219) (lf 8264898035527627112476) (lf 10134659219) (lf 10134659219)) (node (lf 11745419407) (lf 140754065293382) (lf 11745419407) (lf 11745419407)) (node (lf 139103322218653) (lf 999883785980395546) (lf 139103322218653) (lf 139103322218653)) (lf 115457138711701987074490430)) (node (node (lf 32437673615379) (lf 9298275998224501112872) (lf 32437673615379) (lf 32437673615379)) (node (lf 3825639449) (lf 5682263782215928414216) (lf 3825639449) (lf 3825639449)) (node (lf 1099008067021611234) (lf 140749300564016) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3195157)) (node (node (lf 105014166282395) (lf 1144052859924365436) (lf 105014166282395) (lf 105014166282395)) (node (lf 96718788228421268019740704) (lf 720652910891106316) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9298240007367613317292) (lf 140753058660456) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3195229))) (node (node (node (lf 147335430619140) (lf 1135009370343440442) (lf 147335430619140) (lf 147335430619140)) (node (lf 3825606697) (lf 12013748250) (lf 3825606697) (lf 3825606697)) (node (lf 14832804051) (lf 8117261028144852451348) (lf 14832804051) (lf 14832804051)) (lf 13872528070710259515496)) (node (node (lf 117108257235091) (lf 1080969474154692636) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766697) (lf 129754385449040) (lf 106114751766697) (lf 106114751766697)) (node (lf 105785658228184424664186958) (lf 130852219371546) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023841345)) (node (node (lf 2214830107) (lf 131956429127776) (lf 2214830107) (lf 2214830107)) (node (lf 1531963) (lf 792708306576998408) (lf 1531963) (lf 1531963)) (node (lf 8121032807) (lf 15838576710) (lf 8121032807) (lf 8121032807)) (lf 3244321)) (node (node (lf 8191210140077751713934) (lf 990890333439754248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14228750468) (lf 9395896332) (lf 14228750468) (lf 14228750468)) (lf 140203773485287) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3211631) (lf 155653) (lf 155653)) (node (lf 53330676293661) (lf 1112516660436992008) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687948871) (lf 1071933684510752780) (lf 56630687948871) (lf 56630687948871)) (lf 9372026984762365821102)) (node (node (lf 112710479126669) (lf 131955623592020) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727649128457) (lf 1112516661644951578) (lf 57727649128457) (lf 57727649128457)) (node (lf 134705007206549) (lf 8117288049742616723476) (lf 134705007206549) (lf 134705007206549)) (lf 141303956283625)) (node (node (lf 6641530511650192507012) (lf 8486511165991677591580) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607889) (lf 130849870561360) (lf 132504104607889) (lf 132504104607889)) (node (lf 8265145767599913156766) (lf 96767761055776) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889590849)) (node (node (lf 1946378253) (lf 139654084264062) (lf 1946378253) (lf 1946378253)) (node (lf 16845889723) (lf 990866690986786824) (lf 16845889723) (lf 16845889723)) (node (lf 7047258153) (lf 1062970465587003462) (lf 7047258153) (lf 7047258153)) (lf 3195173))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 123705863938201) (lf 76973800554508) (lf 123705863938201) (lf 123705863938201)) (node (lf 1925325) (lf 693632412638461966) (lf 1925325) (lf 1925325)) (lf 1153054011597586608)) (node (node (lf 113810124972175) (lf 6641530511643681980440) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550774947) (lf 135801497845808) (lf 12550774947) (lf 12550774947)) (node (lf 104576584825608357357961242) (lf 990873288056635412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17114816747)) (node (node (lf 14429642899) (lf 1080962877219045406) (lf 14429642899) (lf 14429642899)) (node (lf 7852204085) (lf 16577822828) (lf 7852204085) (lf 7852204085)) (node (lf 12987084341976450695200) (lf 1153009474127659040) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9482770506747171700960)) (node (node (lf 86322065875085) (lf 9298122889031309770816) (lf 86322065875085) (lf 86322065875085)) (node (lf 1423205656265392156) (lf 130851011411976) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 7315742819) (lf 17180917840) (lf 7315742819) (lf 7315742819)) (lf 3522871))) (node (node (node (lf 1006706695) (lf 864776900026302492) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 16577052686) (lf 1368227) (lf 1368227)) (node (lf 6375989319) (lf 990869989521670158) (lf 6375989319) (lf 6375989319)) (lf 1859763)) (node (node (lf 720655664502898824) (lf 6641539521041959993372) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 61026049777679) (lf 135804450734150) (lf 61026049777679) (lf 61026049777679)) (node (lf 12839492372788973043740) (lf 720660608143589402) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104664527069)) (node (node (lf 88520954912905) (lf 7084387486198430908456) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466519) (lf 1071978769118249054) (lf 1466519) (lf 1466519)) (node (lf 1876069) (lf 990888681219342384) (lf 1876069) (lf 1876069)) (lf 3244301)) (node (node (lf 18144022421519) (lf 1117024664016584800) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819226783) (lf 666609715362562060) (lf 12819226783) (lf 12819226783)) (node (lf 1639378441399517284) (lf 122060555403356) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178833))) (node (node (node (lf 6198790635083801870468) (lf 864786795630952494) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745435815) (lf 16577101844) (lf 11745435815) (lf 11745435815)) (node (lf 14430150867) (lf 129751902421006) (lf 14430150867) (lf 14430150867)) (lf 16443547829)) (node (node (lf 7748434236364146507923) (lf 864785696924631068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 120952453726259) (lf 131403384938639) (lf 131403384938639)) (node (lf 9298167940976811278492) (lf 10335420442) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304358756543)) (node (node (lf 102815008792731) (lf 1035926881885274164) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639513) (lf 8117233999950018412552) (lf 8120639513) (lf 8120639513)) (node (lf 108203214782563847118569510) (lf 8781695110963702595632) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3408153)) (node (node (lf 122608365609119) (lf 806229004821676040) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197695665) (lf 96766418878476) (lf 141300197695665) (lf 141300197695665)) (node (lf 13503584176538450182222) (lf 9445732885811436437596) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3162463)))) (node (node (node (node (lf 286727) (lf 3391859) (lf 286727) (lf 286727)) (node (lf 10625756967207516225564) (lf 806222408020246540) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 7047012361) (lf 127552744914956) (lf 7047012361) (lf 7047012361)) (lf 141303419363565)) (node (node (lf 918828892453732493) (lf 1035951069262037088) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101716705222793) (lf 135800424022048) (lf 101716705222793) (lf 101716705222793)) (node (lf 52232641470535) (lf 96766955749396) (lf 52232641470535) (lf 52232641470535)) (lf 9445854497302812360888)) (node (node (lf 7822230220957683957892) (lf 1080989265364287516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827497287824) (lf 140746079264848) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9371950412022486253726) (lf 10737991712) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 14167680482238421270592)) (node (node (lf 2214830101) (lf 1080966177230372916) (lf 2214830101) (lf 2214830101)) (node (lf 4362559517) (lf 1152996279988043784) (lf 4362559517) (lf 4362559517)) (node (lf 128108608659625) (lf 1062971565098647622) (lf 128108608659625) (lf 128108608659625)) (lf 3326245))) (node (node (node (lf 1409359877) (lf 131951596429336) (lf 1409359877) (lf 1409359877)) (node (lf 106113677861009) (lf 990890333708189708) (lf 106113677861009) (lf 106113677861009)) (node (lf 128657491869900) (lf 720654010402734094) (lf 128657491869900) (lf 128657491869900)) (lf 2056437)) (node (node (lf 927837191354318991) (lf 774706007527112728) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 128655344124076) (lf 1112510066051481648) (lf 128655344124076) (lf 128655344124076)) (node (lf 14832853147) (lf 1071938082557263892) (lf 14832853147) (lf 14832853147)) (lf 9372081034554964132026)) (node (node (lf 7895918115861830975622) (lf 1135039058096914462) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101167217918100) (lf 17180917811) (lf 101167217918100) (lf 101167217918100)) (node (lf 141302345490593) (lf 129753110380576) (lf 141302345490593) (lf 141302345490593)) (lf 9482770504547611443392)) (node (node (lf 121506840682645) (lf 9371954901322555981888) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228341807) (lf 8707908112678497615880) (lf 4228341807) (lf 4228341807)) (node (lf 16846266603) (lf 1071977664975962192) (lf 16846266603) (lf 16846266603)) (lf 3309885))) (node (node (node (lf 4764852231) (lf 94568604368926) (lf 4764852231) (lf 4764852231)) (node (lf 6778429481) (lf 1062947927880466446) (lf 6778429481) (lf 6778429481)) (node (lf 6375989263) (lf 1071934784022298638) (lf 6375989263) (lf 6375989263)) (lf 8121131109)) (node (node (lf 792721505079361672) (lf 8264852999531353325596) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819243183) (lf 135805256138822) (lf 12819243183) (lf 12819243183)) (node (lf 139103053766869) (lf 792718201510559770) (lf 139103053766869) (lf 139103053766869)) (lf 1139548161054703836)) (node (node (lf 6789122479188201341064) (lf 9371810772940340330536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1368215) (lf 630578719991365640) (lf 1368215) (lf 1368215)) (node (lf 130307766132963) (lf 1044931877553176624) (lf 130307766132963) (lf 130307766132963)) (lf 3162383)) (node (node (lf 52228882915343) (lf 9372063005305799114848) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592305) (lf 8559955859918876213260) (lf 4362592305) (lf 4362592305)) (node (lf 139104396091565) (lf 140752253354076) (lf 139104396091565) (lf 139104396091565)) (lf 3342673))) (node (node (node (lf 756688309946753158) (lf 963869285968166964) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 15503515811) (lf 1071955127537877012) (lf 15503515811) (lf 15503515811)) (node (lf 981902380739747986) (lf 9445723835731228196878) (lf 981902380739747986) (lf 981902380739747986)) (lf 974951)) (node (node (lf 46731190542357) (lf 6641611578635998052380) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622121) (lf 122052099571763) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332690034719) (lf 1062934181703188506) (lf 53332690034719) (lf 53332690034719)) (lf 9445881521099734106302)) (node (node (lf 981871590655615122) (lf 131953878990906) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622837) (lf 84671522357256) (lf 16711622837) (lf 16711622837)) (node (lf 9076870068535266394278) (lf 127550328799302) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195163)) (node (node (lf 122606218043535) (lf 135798813409288) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620231119024) (lf 9395814412) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 132507192090855) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 88521357631633) (lf 806229005090111500) (lf 88521357631633) (lf 88521357631633)) (node (lf 876623) (lf 8560289126291302236172) (lf 876623) (lf 876623)) (lf 141303419363505)) (node (node (lf 9961448981879698046982) (lf 131956831551590) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 828759099802173576) (lf 135800424103968) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 135254360342678) (lf 9932685332) (lf 135254360342678) (lf 135254360342678)) (lf 8523849851)) (node (node (lf 5838675991) (lf 9372080982320913285148) (lf 5838675991) (lf 5838675991)) (node (lf 417811) (lf 14764925020) (lf 417811) (lf 417811)) (node (lf 53332690051105) (lf 1071944679626948640) (lf 53332690051105) (lf 53332690051105)) (lf 141304358969537)) (node (node (lf 6241394717) (lf 9298167918430513791028) (lf 6241394717) (lf 6241394717)) (node (lf 8389091357) (lf 1044909887320621064) (lf 8389091357) (lf 8389091357)) (node (lf 136904835899561) (lf 1071986461069115462) (lf 136904835899561) (lf 136904835899561)) (lf 3211569))) (node (node (node (lf 172037) (lf 138554572243011) (lf 172037) (lf 172037)) (node (lf 7084274890716363292816) (lf 1071955127001006092) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15906611405) (lf 792711604440793102) (lf 15906611405) (lf 15906611405)) (lf 2056439)) (node (node (lf 97316511015053) (lf 9150341748868272947224) (lf 97316511015053) (lf 97316511015053)) (node (lf 15906250925) (lf 16576544838) (lf 15906250925) (lf 15906250925)) (node (lf 14698569883) (lf 127553281785876) (lf 14698569883) (lf 14698569883)) (lf 8658067565)) (node (node (lf 31337759285257) (lf 864785697729937448) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123072213014) (lf 999920075568562268) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1153045214564941984) (lf 8560280130087163756576) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3227907)) (node (node (lf 8117288054694580748428) (lf 1144046259633373248) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8523341855) (lf 6493893502061884063756) (lf 8523341855) (lf 8523341855)) (node (lf 1958123) (lf 1071978764487606352) (lf 1958123) (lf 1958123)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 864783497096069160) (lf 10134610055) (lf 10134610055)) (node (lf 1315106070263513092) (lf 806241100255068180) (lf 1315106070263513092) (lf 1315106070263513092)) (node (lf 16040714383) (lf 999877188910710798) (lf 16040714383) (lf 16040714383)) (lf 16980582645)) (node (node (lf 5570207763) (lf 6641584557038233780252) (lf 5570207763) (lf 5570207763)) (node (lf 105015240155279) (lf 135805658841158) (lf 105015240155279) (lf 105015240155279)) (node (lf 139103322218709) (lf 84667764621338) (lf 139103322218709) (lf 139103322218709)) (lf 70927023595583)) (node (node (lf 828750302635278472) (lf 1080989266169593896) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515577) (lf 78074452492296) (lf 1515577) (lf 1515577)) (node (lf 15906709733) (lf 127555160834096) (lf 15906709733) (lf 15906709733)) (lf 3293455)) (node (node (lf 86441664369572614550765582) (lf 1117024664419237990) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8657575985) (lf 84671790792716) (lf 8657575985) (lf 8657575985)) (node (lf 8855504637150434525356) (lf 140752387571806) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3424599))) (node (node (node (lf 221195) (lf 1144013271063314484) (lf 221195) (lf 221195)) (node (lf 1384489) (lf 135800021368858) (lf 1384489) (lf 1384489)) (node (lf 1531274456545771540) (lf 693635711173345300) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 2023655)) (node (node (lf 83418980840616371656237074) (lf 1080962877084827676) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 106114751783081) (lf 127555362160720) (lf 106114751783081) (lf 106114751783081)) (node (lf 69825364451415) (lf 122056126218266) (lf 69825364451415) (lf 69825364451415)) (lf 2105473)) (node (node (lf 1286173) (lf 1135012670757371968) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 720650712538939400) (lf 12416524441) (lf 12416524441)) (node (lf 1908841) (lf 14764703814) (lf 1908841) (lf 1908841)) (lf 3440927)) (node (node (lf 8191210140627843104918) (lf 12013600776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 581699) (lf 1062926485121712140) (lf 581699) (lf 581699)) (lf 132507192058031) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 123705863954585) (lf 76970511982604) (lf 123705863954585) (lf 123705863954585)) (node (lf 876635) (lf 666610815545278478) (lf 876635) (lf 876635)) (lf 141303419314353)) (node (node (lf 81605370723245044522893318) (lf 139654084034686) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1044936280432255112) (lf 990879885126164512) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 6241869907) (lf 1062930883168223252) (lf 6241869907) (lf 6241869907)) (lf 17114833147)) (node (node (lf 10671562903) (lf 864785697058848798) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 16577708126) (lf 1466515) (lf 1466515)) (node (lf 70925010313297) (lf 999887084515360800) (lf 70925010313297) (lf 70925010313297)) (lf 141304224686305)) (node (node (lf 6241361933) (lf 1080969476167958586) (lf 6241361933) (lf 6241361933)) (node (lf 8389042205) (lf 120955406614536) (lf 8389042205) (lf 8389042205)) (node (lf 1117024664621465768) (lf 14898937936) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 1008889889079164952) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671624741008) (lf 135799216062478) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5436465223) (lf 8560081961807954444302) (lf 5436465223) (lf 5436465223)) (lf 2056419)) (node (node (lf 88520417976457) (lf 131952939302936) (lf 88520417976457) (lf 88520417976457)) (node (lf 1433647) (lf 2023494) (lf 1433647) (lf 1433647)) (node (lf 68725987057749) (lf 8191345242015231868948) (lf 68725987057749) (lf 68725987057749)) (lf 139105067180253)) (node (node (lf 10330428900450345598984) (lf 7084360464600666636328) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515671) (lf 1153042462899437660) (lf 1515671) (lf 1515671)) (node (lf 6913040483) (lf 9445732852826087604256) (lf 6913040483) (lf 6913040483)) (lf 3211529)) (node (node (lf 990879889489035404) (lf 1144046260975550548) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17114341567) (lf 8559928838321111941132) (lf 17114341567) (lf 17114341567)) (node (lf 68726792478821) (lf 1153049056546455632) (lf 68726792478821) (lf 68726792478821)) (lf 3195211))) (node (node (node (lf 2751668233) (lf 98967590404148) (lf 2751668233) (lf 2751668233)) (node (lf 3154436131) (lf 81371846983700) (lf 3154436131) (lf 3154436131)) (node (lf 1728595) (lf 1152999578523009038) (lf 1728595) (lf 1728595)) (lf 16980549861)) (node (node (lf 10403094675) (lf 1080956280014962716) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 655411) (lf 16040452263) (lf 16040452263)) (node (lf 139103053717661) (lf 1044919782925189146) (lf 139103053717661) (lf 139103053717661)) (lf 141304358985967)) (node (node (lf 85231410240267290920763402) (lf 9372080988917983051816) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639541) (lf 5903624711100845686792) (lf 8120639541) (lf 8120639541)) (node (lf 1892455) (lf 8191345257408394657840) (lf 1892455) (lf 1892455)) (lf 3227925)) (node (node (lf 122606352326811) (lf 9372081032898448162936) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115691323553) (lf 720652911562194956) (lf 106115691323553) (lf 106115691323553)) (node (lf 1957999) (lf 130857722298476) (lf 1957999) (lf 1957999)) (lf 3244381))) (node (node (node (lf 147336437276682) (lf 1035933477075992640) (lf 147336437276682) (lf 147336437276682)) (node (lf 3288670217) (lf 16577151002) (lf 3288670217) (lf 3288670217)) (node (lf 121510330785941) (lf 8781343814799604269076) (lf 121510330785941) (lf 121510330785941)) (lf 113643749955258445950943288)) (node (node (lf 117110136283283) (lf 9298023790048298139676) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318390276241) (lf 129750358917200) (lf 97318390276241) (lf 97318390276241)) (node (lf 105785658228184424664121374) (lf 140747824168986) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023808609)) (node (node (lf 51129505521691) (lf 1135030262943416416) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228341787) (lf 96766150443016) (lf 4228341787) (lf 4228341787)) (node (lf 66527500754985) (lf 15972810822) (lf 66527500754985) (lf 66527500754985)) (lf 3277089)) (node (node (lf 1318945) (lf 999897532694511624) (lf 1318945) (lf 1318945)) (node (lf 15302492292) (lf 990868890010124300) (lf 15302492292) (lf 15302492292)) (lf 140203773452463) (lf 3260781))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 53330676293657) (lf 1062947927477813256) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217821735768159698950) (lf 1152998479011381260) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9372026984762097385646)) (node (node (lf 112711552966797) (lf 1008923973939626070) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318121824393) (lf 1071955127940530202) (lf 97318121824393) (lf 97318121824393)) (node (lf 16443416725) (lf 8707583860102396117012) (lf 16443416725) (lf 16443416725)) (lf 136905641238713)) (node (node (lf 7822122132367603810436) (lf 1080987066340999196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855301943827497320616) (lf 135805658841168) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9371954918371161194654) (lf 8707655924293503942688) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889394241)) (node (node (lf 51129237069837) (lf 1144050656337707128) (lf 51129237069837) (lf 51129237069837)) (node (lf 16845856923) (lf 999873890375745544) (lf 16845856923) (lf 16845856923)) (node (lf 8121032745) (lf 1071977664975962182) (lf 8121032745) (lf 8121032745)) (lf 3227941))) (node (node (node (lf 89070240841860) (lf 3211649) (lf 89070240841860) (lf 89070240841860)) (node (lf 106113677893777) (lf 9395658764) (lf 106113677893777) (lf 106113677893777)) (node (lf 1794255) (lf 693632413309550606) (lf 1794255) (lf 1794255)) (lf 958547)) (node (node (lf 783713206245908614) (lf 7084252369413516525592) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12550791331) (lf 12013928496) (lf 12550791331) (lf 12550791331)) (node (lf 14967087323) (lf 999880487445594132) (lf 14967087323) (lf 14967087323)) (lf 17114816731)) (node (node (lf 10671546503) (lf 1080966175753977886) (lf 10671546503) (lf 10671546503)) (node (lf 434197) (lf 15972810803) (lf 434197) (lf 434197)) (node (lf 12987084341976450596896) (lf 120957017227296) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9482770506747171700928)) (node (node (lf 121506572230805) (lf 1080987068756918336) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592303) (lf 140746616209416) (lf 4362592303) (lf 4362592303)) (node (lf 8255283307) (lf 999920069864292432) (lf 8255283307) (lf 8255283307)) (lf 3440955))) (node (node (node (lf 4764803079) (lf 131951865495580) (lf 4764803079) (lf 4764803079)) (node (lf 1859747) (lf 990890333842407438) (lf 1859747) (lf 1859747)) (node (lf 7449731143) (lf 999877188910628878) (lf 7449731143) (lf 7449731143)) (lf 1728691)) (node (node (lf 792713258540826760) (lf 6862900449926877265948) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11142328850567662002214) (lf 122057803939910) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12839492374438441811996) (lf 87971265249306) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1153060609606975724)) (node (node (lf 101715631349909) (lf 9297996775047603634216) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564839) (lf 1071984262045827123) (lf 1564839) (lf 1564839)) (node (lf 7315693667) (lf 1044931877553094704) (lf 7315693667) (lf 7315693667)) (lf 3260685)) (node (node (lf 34636831121423) (lf 1135039062526099552) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114325167) (lf 666609716033650700) (lf 17114325167) (lf 17114325167)) (node (lf 200119438647396) (lf 127558113624156) (lf 200119438647396) (lf 200119438647396)) (lf 3211601))) (node (node (node (lf 684626317392527492) (lf 1008901983707070510) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11342766215) (lf 990890334245060628) (lf 11342766215) (lf 11342766215)) (node (lf 14698586323) (lf 130851414065166) (lf 14698586323) (lf 14698586323)) (lf 16443416757)) (node (node (lf 1220629) (lf 1008900885000749084) (lf 1220629) (lf 1220629)) (node (lf 131404458745999) (lf 120958292295760) (lf 131404458745999) (lf 131404458745999)) (node (lf 9298154428528259072156) (lf 990876586591518746) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 140204578824415)) (node (node (lf 102815008776339) (lf 131953476337716) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526453) (lf 8559955857719852957704) (lf 12953526453) (lf 12953526453)) (node (lf 131407277777123) (lf 655430) (lf 131407277777123) (lf 131407277777123)) (lf 3424537)) (node (node (lf 87421577519247) (lf 1112473779482869768) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197695649) (lf 8191147079233580695564) (lf 141300197695649) (lf 141300197695649)) (node (lf 13503516619794991923246) (lf 8707908158857985982556) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3318163)))) (node (node (node (node (lf 548871) (lf 3506547) (lf 548871) (lf 548871)) (node (lf 10625756967207516225560) (lf 1112467182681440268) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 7047094281) (lf 129751768203276) (lf 7047094281) (lf 7047094281)) (lf 132507192107185)) (node (node (lf 918828892453707908) (lf 131956428898400) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128105521225897) (lf 87966299349024) (lf 128105521225897) (lf 128105521225897)) (node (lf 12618104422856248672278) (lf 8191147083631627206676) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153058410315284664)) (node (node (lf 7822230220957885309060) (lf 1135039057962696732) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 434227) (lf 140754065293392) (lf 434227) (lf 434227)) (node (lf 1843297) (lf 990879885126320160) (lf 1843297) (lf 1843297)) (lf 141304359002361)) (node (node (lf 51129505521685) (lf 8265006135112823734324) (lf 51129505521685) (lf 51129505521685)) (node (lf 8389140539) (lf 9127460872) (lf 8389140539) (lf 8389140539)) (node (lf 136905372803303) (lf 1071978764487606342) (lf 136905372803303) (lf 136905372803303)) (lf 3440943))) (node (node (node (lf 73733) (lf 94568603738142) (lf 73733) (lf 73733)) (node (lf 123705863905425) (lf 999897532962947084) (lf 123705863905425) (lf 123705863905425)) (node (lf 1810637) (lf 720654011073822734) (lf 1810637) (lf 1810637)) (lf 2007267)) (node (node (lf 927837191354310790) (lf 774711505085333528) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 128655344107682) (lf 999897535378866224) (lf 128655344107682) (lf 128655344107682)) (node (lf 14967070931) (lf 1153002877057892372) (lf 14967070931) (lf 14967070931)) (lf 2072701)) (node (node (lf 1253401) (lf 1144046257351671838) (lf 1253401) (lf 1253401)) (node (lf 134152768102578) (lf 17181335680) (lf 134152768102578) (lf 134152768102578)) (node (lf 141302345474209) (lf 130852622024736) (lf 141302345474209) (lf 141302345474209)) (lf 9482761497348356702400)) (node (node (lf 121506840682637) (lf 9298194946625347829824) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523341883) (lf 8781695088973470040072) (lf 8523341883) (lf 8523341883)) (node (lf 1941739) (lf 1153042459476590672) (lf 1941739) (lf 1941739)) (lf 3326269))) (node (node (node (lf 9597689991) (lf 864777999537930270) (lf 9597689991) (lf 9597689991)) (node (lf 1315079681179140100) (lf 1153019920428040206) (lf 1315079681179140100) (lf 1315079681179140100)) (node (lf 7449731087) (lf 1152999578522927118) (lf 7449731087) (lf 7449731087)) (lf 8121131093)) (node (node (lf 1204243) (lf 1080950782456741916) (lf 1204243) (lf 1204243)) (node (lf 11879702671) (lf 129754385449030) (lf 11879702671) (lf 11879702671)) (node (lf 121510733455517) (lf 792718202181648410) (lf 121510733455517) (lf 121510733455517)) (lf 1153060609204256988)) (node (node (lf 720660063086346376) (lf 1080987067146305576) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2023591) (lf 76974940848136) (lf 2023591) (lf 2023591)) (node (lf 15638241507) (lf 1062946276331094064) (lf 15638241507) (lf 15638241507)) (lf 3211535)) (node (node (lf 52228882882575) (lf 9372081019704308629600) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362543153) (lf 6493947545257412608012) (lf 4362543153) (lf 4362543153)) (node (lf 139104127590573) (lf 127558247841886) (lf 139104127590573) (lf 139104127590573)) (lf 3342675))) (node (node (node (lf 756688309946753156) (lf 1035926880006225972) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 15503581351) (lf 806241100657721370) (lf 15503581351) (lf 15503581351)) (node (lf 1744981) (lf 8781650056275731136526) (lf 1744981) (lf 1744981)) (lf 974935)) (node (node (lf 46732801155093) (lf 7084360458003596869660) (lf 46732801155093) (lf 46732801155093)) (node (lf 167129056133160) (lf 122057803939920) (lf 167129056133160) (lf 167129056133160)) (node (lf 69825498701911) (lf 1071941381092147226) (lf 69825498701911) (lf 69825498701911)) (lf 9445881521099733975230)) (node (node (lf 981886983952629915) (lf 1135009372222488634) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526441) (lf 8559982879317617229832) (lf 12953526441) (lf 12953526441)) (node (lf 1108013067185963174) (lf 129749620490310) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3244315)) (node (node (lf 122608365592719) (lf 98415418146824) (lf 122608365592719) (lf 122608365592719)) (node (lf 1153027620231119008) (lf 990868890010042380) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 140203907735787) (lf 3408231)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 106113677910173) (lf 1112473779751305228) (lf 106113677910173) (lf 106113677910173)) (node (lf 647179) (lf 5682263785514463297550) (lf 647179) (lf 647179)) (lf 141303419347177)) (node (node (lf 9961593097067773902854) (lf 1135033559599251558) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1044936280432255142) (lf 10737836064) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 135254830145686) (lf 990873288056553492) (lf 135254830145686) (lf 135254830145686)) (lf 8389615707)) (node (node (lf 2080563219) (lf 6641584558137745408030) (lf 2080563219) (lf 2080563219)) (node (lf 1482931) (lf 16577691740) (lf 1482931) (lf 1482931)) (node (lf 70925010329681) (lf 1153009474127577120) (lf 70925010329681) (lf 70925010329681)) (lf 141304358904001)) (node (node (lf 1946329101) (lf 1135039059573309492) (lf 1946329101) (lf 1946329101)) (node (lf 4362510365) (lf 1062924286098538504) (lf 4362510365) (lf 4362510365)) (node (lf 136905372803241) (lf 1153051255569743942) (lf 136905372803241) (lf 136905372803241)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 702645114417414168) (lf 9463472261) (lf 9463472261)) (node (lf 8264866511433774596240) (lf 806241099852414990) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14832738445) (lf 792711605111881742) (lf 14832738445) (lf 14832738445)) (lf 2023651)) (node (node (lf 88520417992841) (lf 9297915701458217795608) (lf 88520417992841) (lf 88520417992841)) (node (lf 15906218125) (lf 573491) (lf 15906218125) (lf 15906218125)) (node (lf 16846119067) (lf 129752305074196) (lf 16846119067) (lf 16846119067)) (lf 8658067549)) (node (node (lf 84626873552489231146975240) (lf 1008900885806055464) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515699) (lf 1112511168515915868) (lf 1515699) (lf 1515699)) (node (lf 140752589668512) (lf 8707854082677108604960) (lf 140752589668512) (lf 140752589668512)) (lf 3514795)) (node (node (lf 990879889489084564) (lf 9298276011418640646208) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953575611) (lf 639588117598289932) (lf 12953575611) (lf 12953575611)) (node (lf 1925347) (lf 1153043558988234832) (lf 1925347) (lf 1925347)) (lf 3162439))) (node (node (node (lf 11208351879) (lf 1008898685172187176) (lf 11208351879) (lf 11208351879)) (node (lf 1315106070263562244) (lf 1112485874916261908) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 130856783569038) (lf 1044913185855504398) (lf 130856783569038) (lf 130856783569038)) (lf 16712114405)) (node (node (lf 1812127763) (lf 6862945485923151052828) (lf 1812127763) (lf 1812127763)) (node (lf 131404458762415) (lf 140749501890630) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709890928797) (lf 10335338522) (lf 123709890928797) (lf 123709890928797)) (lf 115457138711704186634747966)) (node (node (lf 828750302635262088) (lf 1080990365681238056) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362543157) (lf 8559928836122088685576) (lf 4362543157) (lf 4362543157)) (node (lf 16443580645) (lf 129754184122416) (lf 16443580645) (lf 16443580645)) (lf 3326223)) (node (node (lf 88521357615255) (lf 1135043461646352504) (lf 88521357615255) (lf 88521357615255)) (node (lf 8657575969) (lf 8117261023746805940236) (lf 8657575969) (lf 8657575969)) (node (lf 9298240007368015970476) (lf 129757942218856) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3490139))) (node (node (node (lf 1155085) (lf 864793392700719162) (lf 1155085) (lf 1155085)) (node (lf 3288670247) (lf 98416626106394) (lf 3288670247) (lf 3288670247)) (node (lf 1531287650685304852) (lf 693635711844433940) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 2023639)) (node (node (lf 83418980840616371454885892) (lf 7896071240443822080028) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751783057) (lf 135805256138832) (lf 106114751783057) (lf 106114751783057)) (node (lf 69825364451359) (lf 127553684439066) (lf 69825364451359) (lf 69825364451359)) (lf 70927023841401)) (node (node (lf 18143888236565) (lf 131955623821396) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622825) (lf 87970057289736) (lf 16711622825) (lf 16711622825)) (node (lf 7047274597) (lf 14898937926) (lf 7047274597) (lf 7047274597)) (lf 3178785)) (node (node (lf 8191210140627843104910) (lf 9127780360) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15369674885) (lf 1071933684510670860) (lf 15369674885) (lf 15369674885)) (lf 140203907735759) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 106113677910161) (lf 98415686500364) (lf 106113677910161) (lf 106113677910161)) (node (lf 12175328519692063621130) (lf 81373390077966) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1085498367919587504)) (node (node (lf 87420906365063) (lf 1144050654458658936) (lf 87420906365063) (lf 87420906365063)) (node (lf 11745468579) (lf 1112516662047604768) (lf 11745468579) (lf 11745468579)) (node (lf 8255152219) (lf 1071938082557181972) (lf 8255152219) (lf 8255152219)) (lf 16980599019)) (node (node (lf 10268893319) (lf 954857689606422558) (lf 10268893319) (lf 10268893319)) (node (lf 1482805) (lf 15570722920) (lf 1482805) (lf 1482805)) (node (lf 53332555735073) (lf 1044923081460154400) (lf 53332555735073) (lf 53332555735073)) (lf 141304224686273)) (node (node (lf 88521223397525) (lf 1080987068354265146) (lf 88521223397525) (lf 88521223397525)) (node (lf 1423172670513905692) (lf 122054918258696) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1117024664621449384) (lf 15570108496) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3408183))) (node (node (node (lf 1155205) (lf 131951597060120) (lf 1155205) (lf 1155205)) (node (lf 8265006124671490523280) (lf 98415820800014) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 6376005711) (lf 8707655914397899292686) (lf 6376005711) (lf 6376005711)) (lf 2056403)) (node (node (lf 97316510998665) (lf 1144008873553674264) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941189316623) (lf 120952453644339) (lf 26941189316623) (lf 26941189316623)) (node (lf 12839492374438441861204) (lf 8707908119275567382548) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224719085)) (node (node (lf 88520954929301) (lf 8264952085320225423400) (lf 88520954929301) (lf 88520954929301)) (node (lf 2023609) (lf 1153057309057876060) (lf 2023609) (lf 2023609)) (node (lf 15504023779) (lf 8707908125872637149216) (lf 15504023779) (lf 15504023779)) (lf 3227913)) (node (node (lf 1302559) (lf 1080987070233313366) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 5682263784414951669772) (lf 12819325103) (lf 12819325103)) (node (lf 1639378441399517284) (lf 1071986461069115472) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3260747))) (node (node (node (lf 9740061028098481635332) (lf 126455381098598) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154436103) (lf 98416223453204) (lf 3154436103) (lf 3154436103)) (node (lf 5839167571) (lf 120955809267726) (lf 5839167571) (lf 5839167571)) (lf 16980549845)) (node (node (lf 14161191059) (lf 9297915703657241051164) (lf 14161191059) (lf 14161191059)) (node (lf 12819226767) (lf 1466448) (lf 12819226767) (lf 12819226767)) (node (lf 9298167940976811344076) (lf 1062934181703106586) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304358985951)) (node (node (lf 85232590831888008332066826) (lf 837768498280611892) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543145) (lf 666607516339306504) (lf 4362543145) (lf 4362543145)) (node (lf 61029942616135) (lf 8560280138883256778800) (lf 61029942616135) (lf 61029942616135)) (lf 3277077)) (node (node (lf 88521357582479) (lf 806221308240166920) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744817) (lf 87970325725196) (lf 141300197744817) (lf 141300197744817)) (node (lf 61030076833839) (lf 140753327095916) (lf 61030076833839) (lf 61030076833839)) (lf 3277149))) (node (node (node (lf 1206980094170578948) (lf 131954281414720) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7046832169) (lf 990890334647713818) (lf 7046832169) (lf 7046832169)) (node (lf 14295916693) (lf 720657308937617428) (lf 14295916693) (lf 14295916693)) (lf 13872528070710259515448)) (node (node (lf 117108525703317) (lf 1080980469271134236) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766673) (lf 135805524607056) (lf 106114751766673) (lf 106114751766673)) (node (lf 123710025162911) (lf 8191345245313766752282) (lf 123710025162911) (lf 123710025162911)) (lf 70927023808577)) (node (node (lf 15944730714125) (lf 131956831780966) (lf 15944730714125) (lf 15944730714125)) (node (lf 8254873627) (lf 8560081958509419560968) (lf 8254873627) (lf 8254873627)) (node (lf 7047274537) (lf 17180917830) (lf 7047274537) (lf 7047274537)) (lf 3293473)) (node (node (lf 53328528793629) (lf 1044909887320383496) (lf 53328528793629) (lf 53328528793629)) (node (lf 15302557828) (lf 999876089399083020) (lf 15302557828) (lf 15302557828)) (lf 9372026984762366017742) (lf 3309933))))) (node (node (node (node (node (lf 90119) (lf 3309935) (lf 90119) (lf 90119)) (node (lf 10625612834976808796184) (lf 1071955126732570632) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 7047094343) (lf 120955675049996) (lf 7047094343) (lf 7047094343)) (lf 9372022478413690945710)) (node (node (lf 918820095555379332) (lf 131955757809750) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 128104984289447) (lf 1112519960179884058) (lf 128104984289447) (lf 128104984289447)) (node (lf 1098999269653364884) (lf 792714902975676436) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141303956185273)) (node (node (lf 7822230220957885309074) (lf 9298167905236374257692) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8855234388183685070992) (lf 140746078945331) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9371954918371161129118) (lf 8781442900588476366880) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926620958785)) (node (node (lf 6241361947) (lf 1080987067548958766) (lf 6241361947) (lf 6241361947)) (node (lf 1126004372998078618) (lf 1062924286098456584) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 132506789404901) (lf 1153042459476590662) (lf 132506789404901) (lf 132506789404901)) (lf 3260709))) (node (node (node (lf 1089541) (lf 3342721) (lf 1089541) (lf 1089541)) (node (lf 123705863938193) (lf 12013633548) (lf 123705863938193) (lf 123705863938193)) (node (lf 1925327) (lf 84671925010446) (lf 1925327) (lf 1925327)) (lf 111830139851395718072385586)) (node (node (lf 927828394321764486) (lf 8264843990133075312664) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 102266259734690) (lf 16577331248) (lf 102266259734690) (lf 102266259734690)) (node (lf 14832853203) (lf 1044916484390387732) (lf 14832853203) (lf 14832853203)) (lf 17114816699)) (node (node (lf 14429708439) (lf 1080969474288910366) (lf 14429708439) (lf 14429708439)) (node (lf 958517) (lf 15973376110) (lf 958517) (lf 958517)) (node (lf 141302345490653) (lf 122056528871456) (lf 141302345490653) (lf 141302345490653)) (lf 9482770506747171569856)) (node (node (lf 121506572230797) (lf 9150593972437638709312) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592287) (lf 8560280116893024223240) (lf 4362592287) (lf 4362592287)) (node (lf 16040960235) (lf 1044956066809086032) (lf 16040960235) (lf 16040960235)) (lf 3195197))) (node (node (node (lf 1543626759) (lf 1134992877669023772) (lf 1543626759) (lf 1543626759)) (node (lf 3557105699) (lf 999897533097164814) (lf 3557105699) (lf 3557105699)) (node (lf 5302181903) (lf 1044913185855422478) (lf 5302181903) (lf 5302181903)) (lf 9224480056518695862450)) (node (node (lf 792721505079378060) (lf 7084261378811794538524) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11142328850567594819598) (lf 135804584968262) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123709890978005) (lf 8117288053041151606810) (lf 123709890978005) (lf 123709890978005)) (lf 1153060609606975708)) (node (node (lf 101715094446217) (lf 8265006128515753967656) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564823) (lf 1112519965682810988) (lf 1564823) (lf 1564823)) (node (lf 7315726437) (lf 11811815472) (lf 7315726437) (lf 7315726437)) (lf 3293453)) (node (node (lf 52229017165839) (lf 1144046261780856928) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114325151) (lf 81373255860236) (lf 17114325151) (lf 17114325151)) (node (lf 139104127639781) (lf 129757136912476) (lf 139104127639781) (lf 139104127639781)) (lf 3260753))) (node (node (node (lf 756683911430455428) (lf 837768496401563700) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15503532199) (lf 999897533499818004) (lf 15503532199) (lf 15503532199)) (node (lf 14295916691) (lf 140747018862606) (lf 14295916691) (lf 14295916691)) (lf 991351)) (node (node (lf 46730922074131) (lf 131952939335708) (lf 46730922074131) (lf 46730922074131)) (node (lf 8781505959783715618958) (lf 120954265763920) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9298167940976408625308) (lf 999883785980477466) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 140203773386943)) (node (node (lf 120409073901723) (lf 1135006073687605300) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 693629114103578632) (lf 12416622761) (lf 12416622761)) (node (lf 131407277777063) (lf 120952453726278) (lf 131407277777063) (lf 131407277777063)) (lf 3490073)) (node (node (lf 105014032031887) (lf 806241099449761800) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197630113) (lf 8560081960708442816524) (lf 141300197630113) (lf 141300197630113)) (lf 13503584176538449985582) (lf 3375457)))) (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 10625756967207516209176) (lf 806225706555179020) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 180326886932488) (lf 130851279847436) (lf 180326886932488) (lf 180326886932488)) (lf 141303419363561)) (node (node (lf 1171471) (lf 1135030261064368224) (lf 1171471) (lf 1171471)) (node (lf 128104984289417) (lf 98417028759584) (lf 128104984289417) (lf 128104984289417)) (node (lf 135254830145746) (lf 8560081965106489327636) (lf 135254830145746) (lf 135254830145746)) (lf 1121531563521933496)) (node (node (lf 1677910035) (lf 1144046257217454108) (lf 1677910035) (lf 1677910035)) (node (lf 483379) (lf 14764703795) (lf 483379) (lf 483379)) (node (lf 53332690051153) (lf 999887084515278880) (lf 53332690051153) (lf 53332690051153)) (lf 141304359002353)) (node (node (lf 2214830093) (lf 1080981570393391156) (lf 2214830093) (lf 2214830093)) (node (lf 3959857181) (lf 990866690986868744) (lf 3959857181) (lf 3959857181)) (node (lf 136905372803301) (lf 1062977062656868422) (lf 136905372803301) (lf 136905372803301)) (lf 3522863))) (node (node (node (lf 1409392645) (lf 138550008840259) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454617) (lf 1112511163147206668) (lf 123708011454617) (lf 123708011454617)) (node (lf 1941709) (lf 87970459942926) (lf 1941709) (lf 1941709)) (lf 2007251)) (node (node (lf 79724190736521) (lf 7084306412609045069848) (lf 79724190736521) (lf 79724190736521)) (node (lf 128655344124066) (lf 1112511165563125808) (lf 128655344124066) (lf 128655344124066)) (node (lf 16846151899) (lf 120956211920916) (lf 16846151899) (lf 16846151899)) (lf 8389615709)) (node (node (lf 13745439023113) (lf 810742502201393192) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296319124) (lf 17180917879) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140752589668572) (lf 140748226822176) (lf 140752589668572) (lf 140752589668572)) (lf 3162371)) (node (node (lf 121506572181645) (lf 1117024661869101120) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228243487) (lf 9445777875628221857800) (lf 4228243487) (lf 4228243487)) (node (lf 16040943843) (lf 1044957166320730192) (lf 16040943843) (lf 16040943843)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 131951999713310) (lf 10134560903) (lf 10134560903)) (node (lf 1315106070263562274) (lf 806229005626982420) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 16040845519) (lf 9530114062) (lf 16040845519) (lf 16040845519)) (lf 8121131061)) (node (node (lf 1543675923) (lf 9297870667660967264284) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 135805524607046) (lf 16040468655) (lf 16040468655)) (node (lf 139103053766813) (lf 96767358402586) (lf 139103053766813) (lf 139103053766813)) (lf 2089087)) (node (node (lf 828750302635278484) (lf 9298167911833444024360) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2023575) (lf 8707493781512778776584) (lf 2023575) (lf 2023575)) (node (lf 15906676963) (lf 120958090969136) (lf 15906676963) (lf 15906676963)) (lf 3244303)) (node (node (lf 52231030431759) (lf 1080990369707769956) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362543137) (lf 693631313126834188) (lf 4362543137) (lf 4362543137)) (node (lf 9298240007368016167116) (lf 129757271130206) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3391829))) (node (node (node (lf 106507) (lf 131953476108340) (lf 106507) (lf 106507)) (node (lf 15503515783) (lf 1112485875318915098) (lf 15503515783) (lf 15503515783)) (node (lf 51132995624981) (lf 5903651739295679725588) (lf 51132995624981) (lf 51132995624981)) (lf 2040055)) (node (node (lf 83417800140907063963435012) (lf 7896017197248293535772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 167130062790702) (lf 122053777408080) (lf 167130062790702) (lf 167130062790702)) (node (lf 53332690001951) (lf 1153006175592775706) (lf 53332690001951) (lf 53332690001951)) (lf 9445881518900173848766)) (node (node (lf 981886983818403986) (lf 1008911881190768704) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526425) (lf 8707556831907562078216) (lf 12953526425) (lf 12953526425)) (node (lf 1108016365787996326) (lf 130849266335814) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3277083)) (node (node (lf 7010483411371519295630) (lf 74774777298952) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1153027620231053472) (lf 999876089399001100) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 132507192090799) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357598865) (lf 806241099718197260) (lf 88521357598865) (lf 88521357598865)) (node (lf 745539) (lf 6493920524759159963662) (lf 745539) (lf 745539)) (lf 132507057856689)) (node (node (lf 9961593105863866925062) (lf 136355549151352) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1044931881915957384) (lf 12013797408) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1794139) (lf 999880487445512212) (lf 1794139) (lf 1794139)) (lf 8523833435)) (node (node (lf 5838725143) (lf 9297915704756752678942) (lf 5838725143) (lf 5838725143)) (node (lf 1532083) (lf 14899634270) (lf 1532083) (lf 1532083)) (node (lf 53332689952801) (lf 10738073632) (lf 53332689952801) (lf 53332689952801)) (lf 141304224751857)) (node (node (lf 51129237020685) (lf 1144046258828066868) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389140533) (lf 1071931485487497224) (lf 8389140533) (lf 8389140533)) (node (lf 9150666052579048063144) (lf 1153052355081388102) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309873))) (node (node (node (lf 10000343173) (lf 94568201715736) (lf 10000343173) (lf 10000343173)) (node (lf 8265006124671624773784) (lf 1112485874513608718) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15906480269) (lf 96766553096206) (lf 15906480269) (lf 15906480269)) (lf 2023635)) (node (node (lf 97316511015049) (lf 810742501127651352) (lf 97316511015049) (lf 97316511015049)) (node (lf 130304007577741) (lf 1466438) (lf 130304007577741) (lf 130304007577741)) (node (lf 1810525) (lf 130851816718356) (lf 1810525) (lf 1810525)) (lf 8389501021)) (node (node (lf 10330428900450345598996) (lf 131952939434024) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564857) (lf 1112516666074136668) (lf 1564857) (lf 1564857)) (node (lf 140752589652128) (lf 8781641058972081029152) (lf 140752589652128) (lf 140752589652128)) (lf 3383707)) (node (node (lf 990879889489084556) (lf 9372062987713613070400) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953575599) (lf 639588118269378572) (lf 12953575599) (lf 12953575599)) (node (lf 2056427) (lf 1062977062656868432) (lf 2056427) (lf 2056427)) (lf 3490121))) (node (node (node (lf 747680011046158471) (lf 131952670801960) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 3154452519) (lf 81368558493716) (lf 3154452519) (lf 3154452519)) (node (lf 6510223439) (lf 1062927584633421838) (lf 6510223439) (lf 6510223439)) (lf 16712114389)) (node (node (lf 5570256915) (lf 7084306414808068325404) (lf 5570256915) (lf 5570256915)) (node (lf 131403519221903) (lf 140746079264838) (lf 131403519221903) (lf 131403519221903)) (node (lf 139103322218701) (lf 990876586591436826) (lf 139103322218701) (lf 139103322218701)) (lf 115457138711704186634616894)) (node (node (lf 1269787) (lf 1117024660258488360) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 8707502788712033533960) (lf 3825639465) (lf 3825639465)) (node (lf 16443613413) (lf 130853695766576) (lf 16443613413) (lf 16443613413)) (lf 3178773)) (node (node (lf 88521357615247) (lf 1144050660901109880) (lf 88521357615247) (lf 88521357615247)) (node (lf 70922862469153) (lf 8559982881516640485388) (lf 70922862469153) (lf 70922862469153)) (node (lf 9298226494919463764140) (lf 130857453863016) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178845))) (node (node (node (lf 1206980094170578948) (lf 131953878761530) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26940786663433) (lf 135800021450778) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531287651155091476) (lf 84672327663636) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 2039929)) (node (node (lf 83418980840616371656237060) (lf 8486367050803601473564) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 132503030849681) (lf 129749620490291) (lf 132503030849681) (lf 132503030849681)) (node (lf 69825364418591) (lf 129752707727386) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841377)) (node (node (lf 18143888236557) (lf 131955758039126) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 8707583853505326350344) (lf 16711622809) (lf 16711622809)) (node (lf 57731273498665) (lf 15570108486) (lf 57731273498665) (lf 57731273498665)) (lf 3211553)) (node (node (lf 8191210140627843072142) (lf 16577003528) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15302557900) (lf 1152998479011299340) (lf 15302557900) (lf 15302557900)) (lf 140203907735727) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 123705863954577) (lf 135799081844748) (lf 123705863954577) (lf 123705863954577)) (node (lf 1695949) (lf 8559955861018387841038) (lf 1695949) (lf 1695949)) (lf 1153054011731837104)) (node (node (lf 96216999387271) (lf 1144052853481914492) (lf 96216999387271) (lf 96216999387271)) (node (lf 12550791341) (lf 98418102419504) (lf 12550791341) (lf 12550791341)) (node (lf 6241869851) (lf 1153002877057810452) (lf 6241869851) (lf 6241869851)) (lf 16980599003)) (node (node (lf 14429659287) (lf 131952939352094) (lf 14429659287) (lf 14429659287)) (node (lf 466997) (lf 16577790056) (lf 466997) (lf 466997)) (node (lf 70925010313249) (lf 1062937480238071840) (lf 70925010313249) (lf 70925010313249)) (lf 141303956250817)) (node (node (lf 88521223397517) (lf 9298167921729048674362) (lf 88521223397517) (lf 88521223397517)) (node (lf 1423205656265441308) (lf 127552476479496) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 1925227) (lf 15838576720) (lf 1925227) (lf 1925227)) (lf 3424567))) (node (node (node (lf 1220741) (lf 94568470151196) (lf 1220741) (lf 1220741)) (node (lf 1335331) (lf 135799216144398) (lf 1335331) (lf 1335331)) (node (lf 7449747535) (lf 78070694854670) (lf 7449747535) (lf 7449747535)) (lf 2056371)) (node (node (lf 97317584773261) (lf 1080987066072563736) (lf 97317584773261) (lf 97317584773261)) (node (lf 34637904994319) (lf 120958292295750) (lf 34637904994319) (lf 34637904994319)) (node (lf 12839366271999406669852) (lf 8781713109969049321492) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224719069)) (node (node (lf 84122774184073) (lf 9297969753449839362088) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 1044957171353976926) (lf 1564851) (lf 1564851)) (node (lf 15504007331) (lf 8781713116566119088160) (lf 15504007331) (lf 15504007331)) (lf 3178765)) (node (node (lf 18144022454287) (lf 1080989269927690336) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325087) (lf 5903624713299868942348) (lf 12819325087) (lf 12819325087)) (node (lf 200118431989860) (lf 1153051255569743952) (lf 200118431989860) (lf 200118431989860)) (lf 3293515))) (node (node (node (lf 92919001325703) (lf 16107536528) (lf 92919001325703) (lf 92919001325703)) (node (lf 6912598055) (lf 135799618797588) (lf 6912598055) (lf 6912598055)) (node (lf 6107603027) (lf 122055320911886) (lf 6107603027) (lf 6107603027)) (lf 16980549813)) (node (node (lf 10403111059) (lf 810742501396086812) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 974928) (lf 16040583343) (lf 16040583343)) (node (lf 8265136760400524181660) (lf 1071941381092065306) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358887647)) (node (node (lf 85232590957989897477251082) (lf 864790096044884020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543129) (lf 666607517010395144) (lf 4362543129) (lf 4362543129)) (node (lf 108203214782563847118798886) (lf 8781641067768174051376) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293461)) (node (node (lf 105014166282383) (lf 806222407751811080) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197744801) (lf 8117288045344570212364) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826438324271) (lf 140753461313646) (lf 69826438324271) (lf 69826438324271)) (lf 3293533))) (node (node (node (lf 95117487743109) (lf 1135012668878323776) (lf 95117487743109) (lf 95117487743109)) (node (lf 7046766601) (lf 1112510064575086618) (lf 7046766601) (lf 7046766601)) (node (lf 16443482325) (lf 720657309608706068) (lf 16443482325) (lf 16443482325)) (lf 13872496543863466164280)) (node (node (lf 117108257235077) (lf 8265105201110486532124) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030833297) (lf 130849266335795) (lf 132503030833297) (lf 132503030833297)) (node (lf 140202699612319) (lf 8560280126788628873242) (lf 140202699612319) (lf 140202699612319)) (lf 70927023611969)) (node (node (lf 1946378261) (lf 136355549380728) (lf 1946378261) (lf 1946378261)) (node (lf 11585104751532957909018) (lf 8707655911099364409352) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8121032805) (lf 999920069864292422) (lf 8121032805) (lf 8121032805)) (lf 3326241)) (node (node (lf 35736342749209) (lf 1044933528968298504) (lf 35736342749209) (lf 35736342749209)) (node (lf 125358554316932) (lf 1044912086343876620) (lf 125358554316932) (lf 125358554316932)) (lf 9372026984762366017710) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p29791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cce28e8f169e0f0f44209850d0fbe17043fb881b0eee1e4c178805b1e0e083a3efc7df1b053cc621f84130822364c6c285c11e5f14740c987fb1c4e130278fcd0b087e2d746878439086a129478f8d971e5b16cc2154f1f88720f442098f1f0dbe364c795c5c10fee206c794c7931e193c0625285069a1f0ba421c8d0f07a23c0440d879305de0aec793c0ab1e4b02b4791c04d01953c0620987f70b823c02790cb8517122e2c78ec4a50dbe3c72687c43d087e10e420a84131a2a343c6898edd0dbe343478fc4a51e3b149c2834f1b98562f6478c8b7096bb11045ae8c409e2b11046204f138cba1b125aecb5d082635e42e087fb100a1f743fb881b0f2610e478983d305de0aec05580b11e293c6602680af014d3c563c9843908220f4c17782bb015602b4057801900a62dc42908f1517063c5e0c984c09e2b20945b885210e161b3c4f5843d170a10e421a84a50a16124c23c83f89e27104c6bc85c10fee206c3c98f1187a63c3613d82f09e0f35cc0c98d0a96bb104c6bc85c10ffa1f943a38441082a2d745da8ee500f63b3c0c1802f02e6310c6118f0f18312d762098d790b821ff43f287470fee206c3c98439082a3c347838f0916923b9403d8ecf030600bc0b98b8316ce2d74787c0db0d993c2602680b5014d3c1e784804d1e0e02b2786cd7917d63c2e0148ee49e130ba406580ab1e0f0aec1e982ee9e0b0e7c1bc8f038b660aba780cbf3087210543a08ee900f601340c780a7016a344277fc18f00f51f7e21e8d8b0fbe05cc0c3819919ba326c77ec0db1df712c40b547df9c562fcc2208c490872104426087df0fb21f9440d87fd0f2e1ddc17782f1057602ac05780b1170e3bbc02d820e9c571054208819b1c553be62e08d789def136477ac973010221fa779c4130b82362a778c435016206b40434eef882617046884eed8a0e2694775c5ed0c3d3ba63a087f7082617045c38bf31dcf00a403c4ee588263b42771c6750ce2142a770c0b91dbf0b5c0544ebd83c23af276ecd111d9e2f6276dc1e103d2330276cc17700ee0344745476f900a1dba720c6030c260ae20e9c6130c0504560af8161022a39040e94ed78dbe141a76ac03900d13b4e13e8e309d1b1fd43fe88190fca1da43a38e8c9da33b1403c4ecf8d6e066c766c5c11be201ea765cea50fbd3b261ef83e506a13b1e18d831900493b166f885c09d87370c28e8d269d8305240324ebf887a35d275ec2e101593aee096820500d209cc1784eb98d5a170275bc72d0bee1c9a75ac2e101513ace3f287969d6307842814eaf886e0232756c03f085a12041fc4e218866388203bc06f005e062403b4eab80ce01941b9814e9d5307740ef83509d4f00bc03e8df10b7d3a963f287fc8a1310c404645058a12109428245ed8bea17b42154ea382461242735c671078239aa376c6710dd91d2e35086c48e731d2c40c87389d430cec19b81f89d3f14a427147c18f82107274ec7490f5e1f2a39ec80f0e793a6e1b680689d331d3474bc81b0fed38363378e0c9d2b208440f4e938942072c0ae4e91844a0fba747c0d102b93a3603b800302b93a2e0ae8e899bea1cfa743c1271d0b118c2494e8384ce15b2740c54b0c8d39fe33785930d1539a63378e689cfb18f43634e7b878a180273cc1d11c830ccc720877297ab06645ea4e778ce21a6c3744e758e6a04e23cdc3330cfe1e6c41088109ce7196c36347358e6a205a198c315066107d634d86c483e307c41a381f49013206c3bb4765902a1d923f8c8090fe139c6337865906d61a2a3b1c81d0ec539be3b081369cdb14f42b64e6b8d4e1bb239bc7370f360cca6ffc3331bfe1d82734c6530d1531be0c88c6e8ecf06140bb8c828e6b1cd43b34e67862e19c43538646865b0c54196432f862a0cba732c11902a11d76402875c8d9b12ac0b5432b862a0caa364c6cd0c561b22731c8d712760e3c4a14e618cde195471c4e5f8cb61b2c72ec63b0ab1396e3378e5a8f63197436543d9874a0f641998dff0f6138de3378e3687e319cc135853f0ad50556315863d090d05360aa833b02990fbe1f8833707dd396e1ba86570d1d27564d789d50df2275a72cc1ab1caf120426f4e5583b6394e06d816a9ca306b4727c03d010d39360d48e4b8076021a724c3e307ba0d4214cc36d0532391e1a283ea9c8b10d401d81af010d1a461b88690851b00f41464e438f1a390640a879e9c7b19bc71e4e3f807a10c40444e3d86ea1a4271dc11f02a50a6e133856e852f0a5c19c829a9c730dd43474e3786ee1a3a71ac26d0a7a15aa719c6550d1138c6018807905da38be3a0881b0f2538b616786009c5701ec2608e298e8a389e40287dc9c4b11943234e238cb6191a710c5ad0855387e2d3842a9c3b09143234e1b856a174a70cc14302051e263f287889c2f12b43234e158582025a709c4b10855384613082949bdf00c46f780789c1f1adc2e1407980de01e2706c6530d19025e03880969c170b340544e0980420074703c28f00cd381603380651c070dcc14a4e01903a202a3dac8190f6937fe410879a9bfb012c04b4dfb8e7e37e640c874a9bef05041a84df590321da26f9c76b10361d326f8c7fd0fca1d1a6f7c2511bdb1d0c246c80f0f09117622e848c9bd719cc13383509bd30f0435383869bcf114c056428d88620fea143c28d050e0d4233cc6670cf1) (ReplayFast.packedGroup 6 0x27ae1e8820a8f9f1d943e7842d18463d5475f8d6d17d235a42258c3f0d6635c429686ad0872104c61584ab19a6060c4f587470e7e1f9440c87fd0ed216fc17085431eb606f47478c91035612042734f5b815a3d6600c83fa98571ab420a841109c613740b981ab034211b46154f39855e00840564c238d5a105420884a50a52138c26e8173035606842368c2317d230ae6488f5919a5308e2528439082a110421f8c2b18922ed46258c2318321acc03d8c4d0e7e3b5c40c81bd1e7130ae21f8415082230ac3598bf3193633747acc07b005e034439f87431032203c3b4875b1eb130ae21c81e11e1212942748415082230ac790807b00521cfc3a18819101e1da43ad8f5d1e3a327c7ad8ce09ebb10542088c9d19be3d6e0688f5982c20e4407a4f579d920d44343872c9ea71d1c1e9889498572fdc76b8bf48f9f1f3c7ab4bc386ca0fa23e7cd651af2110421f84a5085a1d9435684390d6630ac3e78a3b18962b5e626852715a33c7436f84dd1d0e14023e7c441178610fc3b286ad08722b5c56883d10fbe1d1c3a087e510361e5c3bb82ef05761f3c0554c2b8eca1acc21f842d0d5a0ba421c80c70196013456b8c2b15a3129450f8bf717ea149c78e86df09c613740f481eb0a022b440d84c2b87a211045e184391ea61f7a56bc43f15ae344a5e1cbc31856063c5da4f579d7e35927aacd8d1ade11246b44d8d887e10f46c64f538e8e1d043f2881b0f2e1ddc17782bb015a1f3e0de845704151d8e3b187ce9ea3183c3014f4f81a203ba0fac4a51e3a07d42834f4d86f20ab27a5c245055d3b5e2958ed69e930de41554f478dce141a7a2c62d0c761b2a7a1cd8b1d9e35fa7a0c41508262fdc6ca8ecf1b0d2d2620a841316922e1c7678b829e7f1b7c3014e59885a396279ec12d00b93cee13d8b869e731da47474f1f833e3c7c04347a790361e9a79bc945071224fa79ac36f07d13cce28884c09e630db41f54e8d882a10447464f1f884205aa747c41508223a3a5b8c8190ed22dc40af4f158286019277fc2bb1df30f241774ef3882a104c6c98bf51d9e361266cc0191d691d963b28d64998310a41574c7d88da130a5ecc4b102e12f3e0f48f0e97872f0c0f48bcf1982060c5ec4bc382e631f45ec8bcf031612c47298bc298fb05cc0c7819b030606546868cc11e1e31f25f7c8050f511d263d787488ecb1d9478a49eb882a060c03d47df882a3bfa3b2c7df037a10f421f841508221d940f081d71b1a3bcc66c87f510321da477c89eb17dd3be621c8415082202c45b8815f030e05fc6bf8e45192d2dc61bc82e10b660abc01080a896cf1b7c2528435035e149c26f8ad10a011d963b28ebe8fdf183c36d86028ecb1f7c0de841303d21d943f78d0b07a22d9c0bc8cdd19c2170429087f710361ddc3c9820d00b60bc23bdc8050ef52d9e1e884131e560f446ca852104161df444ac7e50f2e3c323b2c7df037a07a444a8b7107a23be45b381790ec92d9e21c841319ba2d9c2e0804d015e1fdc054881b05761e363c982ee8ecb10e420987650b822e1c02680af1d691d961e8843f0882105420887f50fee1fec40c881b100a1da43bb87930f52057c0ae820705de0bc41d1837b01a2035412b8357058e04e43b2878c9df31f7c0de82e91df22f3e0c78179179d3be620a84131df22f3c7668cdc9df3104c77c841508221fd478dc8190ed2057c1708eef86f23b6e2d982b905552dc63ef81bd112a10e420a84111dde2dc476d804d05c202a40578bd913d7060c74647ef912a1b7c4f58f1b07a210e42098f1f0b82360c78387ef0f263cbe40d87d89e3f16cc79a4f1b8fbe10447778edb1a1a3cbc3fd49eb8fbe07a44f58b8511293c1e17782f105760a0c6c78ee98c1e38ae2d98602970b10d456b4b5d87a23c3256bc4a515a710e47964ad188f6124a4f5c059112a0ba421c84151dd2032c40d879313d634445f983d1031e0bbc03d82bb0e8e02a43f280210f563c124f5c4390826170478587fb17b22f3c40283d102f21ea417080a9113f00847824895887e35ea3efc4410fbe31023f7c4111e651f7e21f8b5d087a10e420a84130fbe3c243f78b87170a2e244f58b8b1e4214ac36f8b830a0e141476784ad169202c4053805309251fbe3ef843f087a10e43f78ad11b1636347858bef01620b8405547ef887e10f45ae8f1f05d210e42098d971b2a2b5c3648f1b0b8202c43fb80ab1132206c15d86230be617dc3c98573112a227c17782ed04b2158c1d486d90fde20544114ad1887e10f45ae87df1e3e10e42958e2b0162029c055805500a60aec1708415082610445698d9315a23b242e0823b04721fd43fb87f9025a05cc0d4819f1032206c4078c9d19be1da43c9875b01a200ac07782ef07120582715c43f08723c1c36f850709623cc45f98d8308ae38aa798c4130822170478587fb17da2f3c797c805030e1f7422b84c09e3f10e46878f071e363c746c58f0b17dd3c6e6ca8f0b17ed3c1e6c98f0b17e9343e0588ef10032029a3efc441087e2d7421e84390826104468780751e321f7c78d8b871e4217047978b828fbf3afc68583d116ba104c2088f1f0fbe17043fd88050fba3c1c7998d869e0f104c1e887df0b823cc421c8f070dbe141c2148f348fbf360c28e87de9e6b0f4421c84110fee1fec40d88050f261f7417782f105760a0c301860f1b02)) (q (ReplayFast.packedGroup 6 0xeac0fa843b088a2e146de41f5894a0eac21a82e907de10ec21c841303ea0f442f685c10fee206c3c981fd03d217e40b98e571e8119de222843b19da3a3c65545f987a210d417485f915a6187a2fcc5f910f907f61748d150a0e02ac7768eeb03f917e679d89708bdb10d4222843b08721ab43598b0d1b822c2456c41f5894a0eac17483ef088a10ec21c84131a46348435983d30b821fd43fb87fb1032206c40287690f2620943d481f5037a07a4661843b152210d417882ef058e05cc0bf84df090231fa0fac4a5086a3c642838b730d9e1c2433b84a50a0e0bc413982831a3a10ac2f685f91362165c32d81f48757111c21d841314460eac5db8c57185a316c3598ec50fbd288e221843b082636d46d886b31d8a3a321d5c445088e10ec1748439094a2b441e883ab0f1b2bdc57d8c010fbe1d1c3f2879705de0aec79381bd03d20d8467543ab87a21114223843b08261e340de81e9160e1acc2e087f50fee1fec3fe8819103620143f287690f261ea43a387df05e20bbc5118bd102f20b1e12b8445088e1054208839f07460c3c1ab83ab02ba03541634b07980a2c2c583836119dd1e361e882e9088a10ec21c84131e4e141c15d8b670d6617043fb881b0f192d9e1f78dc10bee3382568c4131a3e348c5ed86b30b821ff43f2874715a205cc0c1819519862f3c63f4ad1882a01ea093c457088a111c221843b0872049c57b8db115f6315c6de8d1f094a3c740de81e919d60d846008927886a3cb21b0c17907a2105420887df0e8e1cfc3a087e51032206c3cb87690eee0bbc178815d02be081c12b83ab01aa0d84163c3331c860b1a093c457088a111c221843b0872104c56885c10fea1fec40c88050ed21ea466f8435124e28fc51e8c5318b230b425286df1e3a0f4428081bd024e2d9c60d818b1d1e0e7c6128379034e05bc27180e10d7e35a2493c9271de51f3e3e786469e0f0f4478c8f0d1721249e21a84130b821fdc40d87930fea20643b48445087612947838ad3124d3d060bc818b18e9249e1e8843905de0bc415d8cdd04f62e5a0fec92712e207f479dc08111f13c1e222843b08722a4c6908f1d037a07a40f58cc316ce31fc0bf8e8e99bf104c56885c10ffa1f943a38457088e10ec7468cdf176e1f7c6164e8d888610ec5fe87df1a35337e22b841315a217043fe87e50e8e3c1c3fb881b0f2610ec174843919be3c7435c81bd03da07a474683d10fbe0bbc51082bb070e3b6a790c41508221f7c5e881791d1e05741d18207178a033418e812d020d3a365ed8cc303063a32783c445087634843ef8c0299bf115c222843b085a337a77fc17302f2138c2558ce695a31ab422b8445088e110c21d8439085a3bfc51f8c5318b212945684eff88ae10b435684450876337c779c4430876366a66fc43919be36826cbc6df1b2d3b7608d8eaa9d3f3cbc3e24e87836a021a742c7f710361f126cbc7290e460dc41f481ed05ca141c21486029b1f1ca477f86029a2b0aec1774cdf9e3a07ac66f4ce1857225c266cc42d15b11d6640d875895b32b6426e4cd388fe11e46114b8786da0a5256cc47f08f235a2566c6751d0d2afe407875a8fa720543e947cf8b6a10aa3bec5b70b6a191a22bc4571ac91d963b488190ee9115e3e787650872110421f843d08ae334c56c877d1dba1ab405881e10156029c02a8053157e1adc5678acd1b262e1c6ca4abf83c22afc5618d851b0e2e1e76482e50a561b7c393823b06ee0d4256ccd7f0d6e362a3bec7650882115c6698edd087e1f3c21c8cd9037a2b646888d831b2636541e8851d03261b7c17089eb19ba1df45c387e50f2e3c1a66ec04d015e02a266cc7650882115c6698edd087e1f3c21c8f1915b2364c6ca8b870dbe10346c7860f08722d261708e2a95b31adc6b94457887a11043e787650d5a10e421a8457035a2b547aa8c4515af3bc40588cd895ab129474f445788ae3afa51dc0af1c891dfe0268035015e019a3bcc7af0efd115e3e78435087e11043b286ad0872129422b8c491476312c3598ad688af10fc3e787650d5a115c0de81e903d61de435983d31a223374290817913d61ddc3be881b0fca1dac3cb8e8f05e2326c72280af1e751de6252843508722d2466f8d1515aa2b6467083d102f21de464f81af09ca120c23d8d69984610aa3bcce8f0ed220643c8877505e2081c139812d02621de45c54cdf894a149c36f84dd0a0230ae33a8e84984716c42d786469693129421a8d971a26337c29383d102f2138c0d78c9d1d1e1da440c87910eea0bc41038273025a04c45c48779809a00d4057806288af1d9435687cf087e115c3598b851b25115e2528457086a2b4a22bc439087e10f478c8f21094a10d46cb8d130a4e0f4427184dd02e606bc0d3846d193a337c09880d1005603c43ad880f0ef2115c10747cf8eca10e420a84130f9e30ac6b48441087e10f46118cd31de63b747a08f4303c21b7c7ad8f0908522d247af8ecf05c2180c307840d1b1d3d7e21c82e10c06183c7aec40d1b013d0e20a84131e853d6e0f08ed69dbb1acc35a8d829ad335b435b8d6698471d943e78c2b05d210e420a8411088210fc7798c2307a2063c3ef87470e7e1d043f2881910361e5c3b4877705de0aec6698ebf1e4e06f40f489eb0a3a335c777815e99a7312435b8c4298572fcc35b8bec984710542098edd1a19) (ReplayFast.packedGroup 6 0x206c40787690e761d6c1b08ce7034212ac27086cd046e11b406680db025a03c465243618876110c5778aeb008a07ec2238415082204540b0827701a201741b08ca488070f4c21d84390a52129478e8ee31b7e30145848f0b0d5a3362163c445088610ec20a84131b7a300c6d981e11d9e36ac16381730306065420142c7882610ec2228dbd180610e42218db303c23c245cb802900f21d1c3f28743101e1d6c3a0881b0e761cfc40c87690f2e3c2c20a8ecf1b560b1c78645ef88c6191a163c443088a10ec6d98529008a2bfc58181fb088e105420883c9079a0e341e58397058e04540b0827701a201746558361825a06ac11b42c799da068436682370806033409680ee840f183c343872483eb202c313412788ae11142238443087610e42098411024e07d41b08da51b6636c46298d1b0d6e064c1e885c10fea1fdc3fd8819103620143b487770f261ea43ee83a3073e130c18e846d0bd606f41638649040e3292163c4430876111c1638c5286c3115c1b085ee8bf33bd447d45ef8876367a1d5c6df1dd10d860fa812708ae1114223843b082610441b083d1075606f42f78c5118b21adc0c985c10fea1fdc3fd8819103620143b487770f521f741d1839f0986130418e846d0a3e316c36f85f90c92306c103c0ed040d192601d81a301b6042a2fcc379088a111c21d8c59147e06f421c8415082230940ae8e8f019a306c01d85b3021217e408d83c303dd17be1d5843b03d217bc0bc819319c917be1d581e9037a10ec20985ef0c9217043fa87f70ff6206440d88050ed21e4c3d482c787a210ec21c82ef05e20aec66e827b13de0b1c5b4464987a20ba421c841508221ab435986b71b5a339436f867702be1da440c87910eea19246d3860f1b2e143410546498872192233bcae906f20b842d985f88c930bbc17882bb050633745c745ef87a2111421d8415082610446d58ced0d6e17043fa87f70ff6206440d88050ed21ddc3d487dd0cee05741d184c30076033418e846d021204b410343ab87a21114223843b0872104c20885ef075628fc6288c590d6e17043fb87fb103620143c987a90fba0e7c26083790a1a147c62d86df0a0e10a468a85f98c0e180c157860f048a090c2b645ef82e605e40c581930bdb339477e8ca2875710e41e884450876104c1d584391e320f442098dab172e1adc79543ab875617043fd88050f5217b21d5c6b7087636621b0c1f5024e115c2228447087610e420a8413082234646168d210d6e17043fa87f70ff21fec40c881b101e20143b4873b0f0a1ea43ee8361037a07a466181871d1e057c0ae84c318fe0de40668011000611b401d82e10b660aac1578cdd00422dcc054827b0102093418e810a86c3115c21d84451a42111c61681271a3210e41d583610bdb0e7c2f5c3790a4b0b842d98f38875705cc0c3819919863bf463f436188ae10ec2228d2107a6348c36f83cb079a2a440938d1903ea110c21c841109861304236850d0a0e10a425884af06c214943f487e7102a2084409881f0db2244c48787170d962444324867c86c310ec66183cb079a10e42238c2d1e322dcc02284451a422a345488443082a10440da803b06c20e8408a8161063a09dc06680031e7a04221b0c37905c20aac04080aa83eb049c22b84430876105420981f503fb36945fe8ecf1b6107d60938457088e10ec20a841303ea2edc6288ecf18ad07d622b843b088e049c0fa83d1088a0ba421c878d08ae10ec093844703ea0eac1e88445082610440fe81bd03d206dc1b086b70b821fd43fb87fb0ffa206440d88050fca1da43bb87a90fba1d1c63e8f2086c32b9c5718bfb06c233920fec4570876111409381fd05d210e41708f268757063c0c98bfa83fb10542098dab1d9e300a0fac4150826347c68c8ecf17b5049e09381fd0a6a115c21d8d9f08ae111c21d8c4f08ae049c0fa85ed08760eac0bc85eb03d2338a2f5c18b02f205cc2528457088a10ec21c8927080513f66568f0f19dd100e6768f0f19550eae22b812703ea07f417483ef0bda0f442528435088a10ec21c83ab0bde13f42fc88f911ea10ac20185eb11ed17e621a843b087213646d186b31362268c21584030bd626b22f7c3d1094a0ba41f784351dc617e447c842b1dd617bc2d8850b015a014c249862f08c61b1427245f987a2368c3598ef68bdb10ec68b41fd88ae049c221843b0a4e366a0fac50d088e10ec17481fd0a4e0fbc0fa8bb718ae30b40638c5b031e0f4442186b309b221fa0fac50d03fa149c21d82e908722b441e885ed1802063c0fa87de8bdb10ec222850d03fa149c56883d1088e0ba421c84130bda06f40f48b070d6617043fb87fd10361f943bb87470fbe27ac0bc8bd08bdb0fbc79385ed02e6063c0bc818b17a23c3c5e245ed85c20eae6e0861f0d6623e426c89b083fb111c221843b05d210e45fe8c531a36063c1e88e8d03eb1d1c3a087e510361e5c3bb82ef04160aec0de8f26824f115c2228447088610ec21c8127075607d46298c59094a249a0fac3ab086a0ba41f78443087610e420981f51b6a36c468d86b307a617043fa87f70ff6206440d88050ed21e4c3d48f07037a07f40b9817903163bfc6738ca50956036c26f816f0cba1d2a0fec443088a10ec6d98439082a10441d1831d124e12ac6738e8f02ba3294066803b035e042c26588fa83eb))) (q (q (ReplayFast.packedGroup 6 0x10120adc07302b50586039816082bf01cc0af415d80e6057204cc0710131024e0388092813701c404d409580e2025203dc06f00f501f6037807c8f671ecc44a47d188a62d223e6c4510fed1ece21d8d8c8f5f113c78e478f8f661e3a3cec8150f391eb63d787ac8f171ebc3c547718f5e1dc23aac7af0ea91ee640d87b8802f206c00b478390361e0a251c7eb09451efe3f587d08f6f1fac3db41f5903a07d23d5c7e50f551cce40787328f3f20643cf472f90321cba3dec81910011eee40c87e28c4f203431344a38faa128a230c7cd08c110763de841c8f731eec20e47a18f7e10723cfc7b908390cce3d083328f3b1e7c19947318f3a0cca00bc731002d1cce39980168e5f1cbc00b4c6b888e01c46fe4c5b80720fea5e7c6731d052e5e2348ea2972b0dd473f4b8f8ce639b25c2c66f1c651a46337869096e319bc71c4b698ce638d214dc67305351ba633886e88de319c437846eb8ce21baa347c66f0d1d1a2e337868a8d1319bc34446ef8ce21bba071c31b01c51a36337868c8adb19cc2b645718ce615c22b4c6730ad115ae339856a8adf19cc2b7448f8cea123a248c6750921125633a849485c7114c1714b678b263982586c06f02fa0344745807c9617008c151816e91eb12a447a42f38172050c3b4828b050a3aa41798232960f107c21284de85a30b441a848078fca201a581c54d0aaa191a57fc451094a14a47584afd88a63b7a179cea901720f6c179835100a6029257dc5470b892bae05f843515d52b460a18ad095ef0f845744af18d420ab2574c04f15d12bbe1ed82d506152bae158808a952302ec5484ae980a20d42568cad102092b6635685430b892b5e21680bf1ca12b4e22784a50a52140a568c01f00c52a4621a81ad151b00d40434a23885a3942366c1a10d9901b6147806b80d6006403649ef8cb61b124d6c5b3059e0aa24d1c6b70981249e19986271c021e72171c05505c602a2489c65b0d9524461b3810291ef07941a848f5894e191a44fcde9169122567aa8443088a36ca412c29106a1208619280f48f470ccc3d987a28ed7206c3b5481f903e061c0c98cc2903f34640bc8ce4901316d47a547d990121f62409c59d0b3614f42b8480b8d061cb23fbc4b103d21fda3a0c81b0e81201618b8de88ffb0ae44c047f782d61fa600f80a68fbf1a9437647dd8d6e17023d4c2b910bd0a0e014828300f21e6671782f08f2f0a84215478d9c5e0bba3c2c2dd06a11da6026803700c51d6e37082e50c050e1e18b83bf070d1c961708de68e131ad46e346d98d6e21fa2f6c63b0b6215b430345eb8f260bc227ec51f0981124e18b838688af0b842d982a8882b1acc35b8c6a880719d4249436187a20bba093c5b70c8d045622b84470876313c0938457088a110c21d8439022a100c1b081e103ae36cc6738ad7030e3692201c127022a02c422b8445088610ec21c8415082610441b081bd03c2075c6d98db119ce2b5c6d286b70b822dc43fa4361824e04540588457088a10ec21c80ab05c23682163c6870e5504560938457088610ec1638115037a07840eb8ce717fa060c1748415082201ec78d873e83fb16cc155411588ae049c1638443087610e4784811502e60d840fe8b4b030606545b48f0f16bd0d861b08da503362ff21b0c17306c22fec0c3819917a23bf45e2436182e6060c0ca819b0bd907f60fe817306c22ff40c1819519ce3c3c652436189fa10e478e840306c113f60b98c01030606546758f0f1951100e20986b31e550f2e3d7879886c305cc6028183032a13f20fec4391e120f4c0fe8b4b17222e640cd8f1d171d07f61cc83d308720d840fe83cb1e16066c6d443cb97f630140c38f5b09622f421b0cbfd1e1636c20fec4391e3a30147858dbe822b10e40938f0908ae10ec1638443082a104c08a8b4b17222e540fe8ecf171d07f621c8f09082a104c78e8b990d663b3208ac11508ae10ec093844303fa0d846d28bfd1b621adc785436188ae049c08a81fd08760b1c21c841506c22be457e8da9180201ec3a387e50f2e1eac17782bb015a008402a80531e0a1ad46df8ec908050d8622b8127022a07f4163843908260d8421d84390d661adc2018ae51b5a0f7c7ad84b1095e0e1c29241fd88760b1c2218439082a07f45fe8aed15e236c4785807b0d5a1acc3a38db50fca14b43cb82ef05e20aec14180ad1b5e0154029860f1d921ca43708f5683fb10ec1638439082a14a42528f1d1dc607f4600807b112a1d1a0fec439082607f41b0c5c10fee1fec40d88050f261ea417782bb113e02b20fec43b08721ab43598b0919b1045621c81271e12115c21d82c7082a104c1b0811516962e3c7678b94822b115c09382c7087610e478483610886105420981fd08ae049c163843b08723c241b083cb079a0f4c1e481fb088e110c20a841108061b6457b8afb180236fc36f8f5b00f610a425887470e7e33ac3f288190bd61e5c3b4811504ee0bb420582bb1ea236da36cc12708ae10ec21c8f0b180a14ac36f8f5b095e1c2436586530db21caa384c7290db3183c33bc40b17fd100e21d86ad08061adc6df852b0dbe1ca4307840b1b6d100e21d8dad0a561b7c394860f0816369a1b0c3d3088610ec21c836117223c745cc436187960f341e983c9088610ec20a840317fa36c46da8f0b005214b403d86ad071a1cfc3a087431032) (ReplayFast.packedGroup 6 0x394a830c02920bf064403e505d811a0ffc26d85d88a03113c2804e55833a395282dc5531a4141662a98f5aa0af1b0429684e30852173a82ac4dd20a716ac2d4847f20a311e4323504f9d4a16fa3aac7550f9541360df8094a0971e2c3ff50498d821372823ce9d00f941162288502a08700a4820c5bf1be201e281fc49f0f7140f60f08cc2a07700bc03c503985da026481bcdf90f2140d629384e2a067112c0e38098a06337e480e502f803e01a2816c4b103ed40ae2d386029dd300f477450298cc60cb27c8c5b31f213dee21b8f7aa04f0b44812c1eb014d408e29e8646a04312bc803501f895e12b480547a19d4a1e8280ec04b088e0252774c0db1dd2192280dc2c101313fe601a8ff89c2b113470a5019886a069c043467b86b619ea80bc4e309be197434e86469fbb03447ee50158d4e0f043755013877e05ba442c8850802222a78cc45103d23c62808c0bd201f0adc0444fcb838e144c7e5500d896a12cc8054ff7807a10c47fb500b8a9e155c3234cdf8166337a7aacf551f8e40263aa87e0a00f16dc215500585620322801c0431d1d3b7676e8064a00306fc6704fff834e3ff27fbc0b31fed3ff6158808c9ff700f42188ff9817a3fde15880889fdf013405b82d1102a3fba7fac03709023484082810b0cc6051c1964ff38a8637ba7f8c0a503ca079c40a83511fdf051c3b44fed8b4216fa7f1c04d1fc5209614488249fd7196c2ac4fe9894a38827f3c4490f3d0b4605382d101510cbe1b4832e8f0b0b643c24fe583d607b41a842d187860b42234c46908053d562898f549fc702dc7054fe1834a036c0b74fdf825a08227eec1c11fb712840ae4fd980a601541a848f783ce23da7ebc7bf0c4d1d963b282089fab14dc4474fd3893e06fc793815c9fa3090c1a84e139846384a7e7c6030b0e181a7e6c6df0a6d3f2e7e382091f931dec3a84fc788963f1a747c1bf1d1e02527e3c1c701293f160258447037e05dc7b3cf670129120e21986c3090613927e1c5a71c253f0608686469f7f16cc7094fbd8a2212f27dbc4371f6d3eee2a9828c9f7300d405d80869f6f0ad40464fb58eba1d127d9c2450a81092612480f49f63072c3f24faf885e154c62d406d818201b2164c2c905513eb622581cb01313eae350838688cf119c2434fa983c211447844fa7816a114c1718ea91e113e9605a804d1d6b114c75a4fa38a5a138a7d0c36706593b862298ee09f3f1d0403c4f9d82060414332832c9f37198c1984f99856626b27cbc0d102fa1d9a7cac6c10ba93e4e35684bc9f230b841574f8f885e10aa7c6c4b5070a05ba7c5c2b30ba51ce6766873900b93dfe2258f7e821b03742354107821a006c0834f898b5a0acc1544f878966191a0eec0b919860b5c17181df03ba3aa414383e106153e1621985cf0d8623d42154f8382fa3c827c0c6150d8d3dfe0e580949e8f16b41598f469efb10dc01a80bb1ef70ad40444f799bf631aa7bbc74100f93dd605a804d0422077c0ee8f73902a018a7b8c4331edf1b042e74f6d8e9a1d0403d4f6b87fe0d9c332832e9ed302fc15b8e3e9ecf37ec03e4f658e5a1cac34d86f09ec702a410980ac9ec30f0435386f09d03154474047f1883e109c2e943338fe20cca7afc5a70c1a174a766c44d1d9910763b7841c9eb7169c30485d29eaf127c0b04f55893212fa6fbc1491bed3d463a4807c812301bc15d82ab05520de411f809102b71cfc03e40919bea1cbc048815a877b0ef42494f4d885e155c2eb865d07fd3d2e23680f09e8f10bc30b85530ba53d0e2eb84db07fd3d0601d810a8a031b7c2804f3d81a206040ae4f3b8d520e1a79cc121024a0092795cdf901293c9e3b7875101293c86068815c9e3b1ab42e14f1b8d621712785c01f00c93c1e15889ac9e0b08fc7814e13889e384a77fc2bb012d3bf61fc8ef78cc2156277ac03304aa03d4779c54308da0ffa776c4290fc53bae35885c08edb034424f80710eda0aec04b874d0ed6005c6e0823f1e991db615482ab047e0de4399876d02c13ba608286631dc70da41964edf883e021a76cc0bf1dad393e2188e4e9daf0ac471f4ecd8086385211dc3e7018208ea758c19d1ca53a9e58183fa9d470304147830a9d27181c2828e8d8ab63a2e24484049d07109473fc2cd015539b624f815e9cc311f43234e5787ce184c1854e51832e00bc03e4e43807e0ffa71cc5c11693106c260448b833a2d22237c4b10fc51186237848b01a6118271ac13300b938ce32a85890a7a1562700c141102937a66fa849f1bd205726fec79d104537a6009879e9b83127c6d3c0d102c1365e2ad86cf0bc52bde1ed8af69b1b00a403e4d21885a00fc24083fe9a2b0a1c1854ceb89421f92670c0430129337e16b80aa828b04f40a28350998702e416b845301550926124872e98fb010c04b4b4981b60412586c0790002025a44ac2c118d520760e587671037002404a48198b420b042f34815850a0a2c1a8480f80861cfc6fc8096901b10b462d480186f21fde22985248bdb18cc2f647ef80e63b623f5c06f1d4d1f960178b0c8eb7114c3ad45b18b621fba3f1c44f1dad1f562278f468ecf01cc749466d82fa1d9a2b0c66b0ac1158e33585628abf19ac2af437f861e0dfa22ec66d08b919f6333867c8d03199c340467b8cce19ea33fc6670cfd1b5e33486d68dab19a436a440587e6)) (q (ReplayFast.packedGroup 6 0x3cec15682ab0632091416f81f9069e23d4557c6bf08fe1382461c4ab012610a400e88c31e760ab2461c01d012612ac46182cf20e5230e01e8aaf0842230c82b82b8955f129404984ab003a236c0fc834f068629bc47a853d084a129c2548429167e1804167900b155d2cfe3058613155f2abc01e803901892abe11e83e714460ae2537c6bf0cc21382495cbd7125603445e548db87860efc78148c38c1e184c30588db118601ac6ce90b91aed236e25284ab01263a84214857311b6138436086bf1e7629440fc834306960d3c092812111ea429c12282cf004a0ab414a8a6e8fcf3a543f34a6f8ae610a421288c30d1e08f4388871d0bfa14f48544a5186920f0c85348db812615cc46d8a5114dd095e175825707b12a0e2208098950300dc01d80c494df132c25284ab1d42129c2148a6f15021a3c39386710dc217c485381f91cce049409082451f660fd40124a818e5a1ca434786e1067607e2537c2df03f20cec3478eb694a3024c25284ab14a1295602584470135236e265809309561294330865711b6294610e83e507be0f9c0fc834b0ae60a5403590b691b712ac79d82370e4e1cb42fb86131db62a4485b4093a146138423f8092919f236c12588f2846f10a4210860b0b9d024e8518237095612a439a80930c1608d485382bb119d19ee327867a946f2f345d98bc101a22f92495cbcb17ae2eec4958c12919f182c11a84210852173c27088cf141b129c25484ab094a154c2408a692015233e21484210b9e129c254900b118b2adc2038adc846b10a421281298ce619c42fe4093a146138411b83e70852109404981290c1e1c5430382bb090208dc25584a90e6a0f2411a88c5119e283485b4a2f81a2208250cc4290842023400e82ac941b10847dc84a5092e10a44f288f5048a42aa4f2c9e505de1e4c3c887411bf228545068fad145d28560c1807a93cb2abc52a8a371f622862467c4a5092e10844f28fb9119e0bbc61d8d61191e3ec45f348cf8f261e443a08df9142a31ac4674a15977640ec60f49e5894a42cc6a982ef0f2242e46fc8c47119f3eb46c448c5895610a44628a8319a233a461488f50882091417782ad0f220ae46fc8a91012e010c5b648c589562312134ca6f14a209a47dc82ef142a1e4c3a0903a84d327942068a76846b08dc25584a90e6a08d421484210632190c15682b900fe15641fd4129846e024c38990a3095612a439a83df07ca08d421484250e46180433882bb05b604a413488cf055929a65408a49167e42c45344be597ca24ac5e048cf8e4619c411b83e707be0f9411a82b9152201fc46789258686015c76348cf85260cb411b84ab09521cd41a889251f3a233a492c0d9119f166c25288cf216e42cc85c8925188d42e62048b9ea16f42dc85c840b171942e66b290b7880e42d62068b80919f12ac4628b6d19b6102467448c599c6101c66a41298e261c8c33884ab09521cd41f384a7094a10a45cb8491068604a447a8245055a0094461c07f05711c4e21484250e261c7c2fe4093894e12942478673046a08dc1e483e507ce12ac2548735214610a41ef90a704d20ab446288f50576024c4618a7881270c5418d84ab094a040c049807f144d230e252867311ea2904530817f062a230c0e58b16918b19cc85385fb0aca1a3a461c8cf11860e4446250b398aa329c6d790b181a224ae0bf90ae924b36240e5892b12460e4449250af9f5a42b66f98766a14f3c0c404831911e917ee2fd85f30e4529666358a59158a3e5c53850a3846e0f941ef871d0852109438885fd0ce6180c36090a700ea0f9c25584a90e6a428c13490ab85720ab2134c02300420074095826881272a9458b8a791482072c04950a7846e1c64265823507ce1afc38e8429084a1c442fe860305b60f9421090a7052a162c1fb50a7a14e15cc5c790a9a152255c2c189d0a15316142bf8952a14f19cc21090a71f72302c513856511e9429e84680c4a14b2ba403450a3894e12942474ef1895212ac210842505c241d42928f3b1db63c0c00e8ef08a4b08dc39a8524a143168421f879e9e57010c795873ea13f16fc84ec54307f9074e36f81d2a1371bcc29b50999036057284bc1971ca2425671484be89cf126421e87b889c3138421084e681270bbc3c987910e8237e403c80010125424e21182ae84c7019403382631c051a7e01a869e9d8b3b1403e50918962076c281508f8d6e130a846c03d07f13cf624f8f3ca1170ad47b9c5ad05590f860a1803707b60f847ce8ae901b23dca808ce9d08b13dce0608f72a00704c40ba80d101e21d5c6fc8df520053b7e01a8edf19b91a7e21b90108cf3114c66e45d98c9619e22e8c5d108461762134c0251d8e09a41a8469d8d3a1a7c21546d587621b52844c2e503be02aa843c42d0855396e5b38e5b07f9421639587290ca62dc2820c0310a8e410233fc64f0cfd1cd61da84928c9b193409b87350cf9420e0768136a103058c1c3507f8b4e175234dc69b0dd93cce24c8f32a0fb1294227842aa0f700c403c50798c1a114c30050778a8e37ba83ac2cd0b66114c7708cc3085600840eb90739e763c0a838c4df09ce125c35690138f3e1fd42e04e53a026394a0eec61103b941be0d084ab09bd41b6300906b857631aa834c0531c91419e01d81af011941962428e60a0bb185c01e82b70aa64172831c4b10346) (ReplayFast.packedGroup 6 0x10a40a8834f11ea3ecc2fd810e846b024c240847f0996052403f8091046a3adc1f28151069e29bc08c4235812611fc03f84cb095212ac17d810f821e429a10cc78f0fe5024e04984e1035a0862049c421211a024a08cc11d02320092049c2390d7e08d436084a9095610a42108425012609a41ff42358852183c11b823511e9024e35f86c1095212ac2148425003a024c3398327214e0aa44028e40864f0b3c16f82b909260ab2134c559048a14f4049c2690bfa1804402809284d3184c38782b90c0e0ab416f84928293108401c814907f1086603f8091095212ac270864d021e08843968eb70c163b6a0a4c4ab094e02440a1814101c600e40a4823900fe12a421284cd099611fc1ab87270e460f2410c87350c1e3c24048823911860c9c15d807f0c9a12ac0a184211522129424b826886af19c43708a6f15d20092134cb1f13ca09a211cc42908420c5c18c863111860ab415d82cf05c208e4548803907f2316c15c8639118a283211cc31b062a07e419a834302a202420fcc1ab090200fc085413d8882025a06bc31506363d0203fc09109561294337837701ae29bc03f81ab028604f4347860f03f2138407f80f9004a08e402b842905c21d6c853831706a108e621484250ace0b6c30041f98c1e19bc21484250e321c343e8860305b60b3c16f835703f22494540823886af0b6c16f8350846f15341ab407f81ae02441bb868f0cde29bc25484ab046e06b454881511cca0d0c1a3811b023a23d424980250aca2864389807f047108de1bb868f0c1e19bc53784ab0852109411b85890c0217f41678805055a154c15c423794de10a41ab88f5062e230c15682cf05721b0411b43578aca3eca06bc6570caa035a193c2db05be37da06bc42107ed024e15682cf0571024606b862d084a10a425584a9012606b4267854b01220ba41ab8093095612a416f8493057605cc193809100f61d1c75982e90a96035c0d684cf099a10a421082b9055a00741ff86551df23ada1abcedb100a124c0878607068a1a0c2b6432781220ba42a580d7084a108421484ab0952024c0d581ad0a4a133c26684a5064e0ae41ab8edb0552043c00e865507fd0d5e15d82db05be24ac24982ad003a0ffc32a8eb70bf608941f2885d10c20a542bd8850864f0ba40fd86f30c1e1a0c3968327044a0f94195837c8123109421084290956024c0d581ad0a4a133c26684a5092e02441ab83e7059e184c39488051e0600741ff45f79bea37e4225881c86af30dc5f18d5119163ec466740918a96035c2128421085212ac2548093035606b429284cf02e6129432a864d021e3b6c15d8a37012230d46a48b3f1999024625284ab084a108421484a9012606ac0d68525099e035c32a864d0a96043c76d82bb146e3adc11283270cc6150c2668173092e07ec379809106ae17dc1be4357805e01f43a087c50e7e37d46fc87471d4a0d5c6108c39187a03447c18161087a17141c8845909e221ca1abcc6b1a81043e40287350e4d024625584a50852305c6468c711782195433181cb05722cfc01888ab105a0d5c08780908c9b0f9c309872c8a97035c04984cf099a07ec379860b046e198c32a872d044a08541be453984fa0c9412a437d90de20f4441884f112e0d6407681110c990dee305907e86af2464490891d11560d8c076864c864f08548408eb71db5035e2128421085212ac04981ab035a1494252889f11860b3c5318aaf099e06ac0d68173046e12942558a630576129c254854b01ae282c80540d78956129c25480d71426402a06bc4a5095628dc2a184a70952035c516900a81af125c7d681cb215e1d3400880030626034406b80d50ed61e0c5078a1102be23d4129825106f60df429c8357064e09d4493454b846e152c52884a7095212ac25284972016294c5568fb114d9294625384a9146a402a2a5c2370576294452c854b148223d252cc4a7095212ac252807b20161d1c5348eb31765294611b8a67057601ec3a3873f1d6637e46fa8bbb0956129452c8a511797152c47a4bbb85762eca533c23705762cfc533802f046e0aec59f8a670a86129403e87470e7e1e246fc8bbb15da0c9447a82550a9609f48594bbb8576110404b800b16d92ece13e82ec96db0c941294a67894e12a42528a6720152cfe7d690af0e9a000c7bb4a63892e29ec5218a2914c63ec458d4aaf8126227c46182cf085206b48558a6f8632091447a4a51985231ac66d48c385f6429a44fc4ab0952024c267880509261cd43948727066e183c347452585c23d8c83a802105523c0c18b889f0c160ae2049c4a90956109404982e105f63bc429286c1046e3cec53790a68edf1dbc3a2807c85f710a421286730ce2181a049c4ab01263cec17d88c3094a12ac0498ea108520ab415583190486091416782df052a07e4307834f11ea1afc3418eb7043a217a17dc8c3094a12ac0498ea11e762abc52886bf09c22db432b823d1d6e1cb417d8f030c1e3842557c4a50956024c4618f3b1d42108400e88db1e0607e416d82cf06860d3c14a82931f720ae436082370a9629bc47a48c3812612ac25288c3167e2abc1df82a31e7207e2557cb3f1186024c5578a518956129452881f9069e049409090a7053a00925b6c4ab094a108410e83df07ce021c0fc834f024a0484012829d0572429c5378236967f024c25584a50852)))) (q (q (q (ReplayFast.packedGroup 6 0x404e2d09012a1671eb43ff4f0586f23c12687c73d1a1d42c680b85c4a15f004407a50ab82f612fa046c4350119429e17281ed1bcd29b6039849f14a242843e1480394a237a43e145e78b421f14401880b14da179a041c4b103d2114417080ad0156007c0b580831e5929b63678a6ca147069c84ac4ab09c9107603984a1083a3582007c48d001e094280bc2f11d2e1e4a0b6c4ab02d9400e0399002860f12c418343bfa02e10aa0b2c3bf02ca07ca846c3d705e142260c985130eb61f644f55083831e082a7f0c4ab1fc1420628f8cc787aa082a637c18f032a31fa336c66d18de06240cb8cc698df19b46378c789c0301347005079831e066c68c502580a6409283ac49f030a1302839c42108521752168c05505a1320e0cd81951905419e05c82d303be029282ec1430ed1049605c82d71bd63c3c2d384530c1a180c09283090c7e0f9c3764f8b8b5a3e2a69dc50f0a3634ea82bc1951901412621985cf08521372778c41f1de1409e21e900389421e7a7f3c49f0932339a7eec451009a02dc8134fd5894207040af4fd38b5a0b341554fb386360c5c0b74fb18a2e14846f14fad837a1b3c27d4bb3976603d27c3c4b51f0d395602680b51ca90ef615683bd0551208e28b88229f071d047b14f77804605a27b1c7c510593d4628b843d20213d06808807c9bd711440f080aa8cff1144056430781b605c2092c2d708a6169c33f8afd0c060c1c18480ab024a0f1c1b68dea9e7739241824e01816e02a20ecc0c103b1249e0608e008a7302d4493435d806614e212bc35d04ad3a3e0ba8e8e9e6305ec7e94de980e637a2586c44116191f4e0c287d29e5712847d8414982fa0522774cee907e911861f984609d9f01bc767430d80560c3278fc40721713c56015900280ff14b403f489f886e417233fc2d720f115de01b889e810f02c4043453b8aee14ea11bc5b5046d0d6e1ad867e9e1f114c8444cdf88a6337a237c1db08dd37060c08dc09e1310d4833454b807a152a1fac43107e93be608f8c2a972f19d45cb4b958caa2e52778c4270ba93b8e25581a109c53b7e1db82e69d6f16b42ea45df8bbe13ea57bc7410f8a29420ecc0371caa050c0ce8e0115ee0762754c0370286122a73dce7b0bf9137e29484de9d43146c22c4509807a1422186c313061a3a2609880ee9ccf06947874e6586220c34018824c9c0339940328e0100cd3996028804f1bee20540354e55806e3c52725c55b1d16140a720c2c11c6138f65288e9d1501381e01c8e069c2315744494e0d82d6109405340ff81620ad407f44c9899210aa6f6c0431f8d192621a81af0076036c2558649020a13946b4c65f1dc535860ba8fdc9a9302cc57e46578cae1a22687c05d00160942263c479098e35a2668c5b30c2238b2647c3f30932110c3cf4c8d8a860fda638c03f07f530f62588e549877154c1fd4c398b5a0aa20b3c1671e7530d622580949853118c2474c2189323f9a60fc04d016e2bf23b3c5ed0925181616087668bff181421385fe8cb310bc2ac43ad875a19622cac5951c790d961b2865f0659305e38c83711c19304e3298688878b0f143774be788822f967958d8c910737b412947d3893e220c744807a88bb1f4c22e4bd7838e33ca34cce9d00f5196634c84f10dad0dae32c836a979b011c024879c97830ee41f6436b86d61a3a5ddcbbb198a06146924bbb82ee06446784bb39f6a01f25b4cb69185e070462f4b69839606fc6934b3f8a1a1162043c1d7033e3c7c043801f083e029a574c2f11c5e01ea52ac6571c6d1d9e0e587671be629521b9c37306a12abe04c8aada06e0bba540c19100f519e6170867894db14342834a6985da0d74177408d834e0232533c19b00f5035606a811102b9298e0d18e4a94b33b341608a528473112c11c4a53a06e0bb2528c51d08b128de35c8646945b1144516423d8e3a08f2516c1e11a1d28661b4832a942316cc3034a0d809a3b7c10880a493cb1ad47ea496d88460ab24b4c047038602524aec53d0ad124ae1928870924f013414582851d520292490c49f0fc907660ec8232923b10d40d38a8c91c300240ae41d581be07540b548c386ce0caa455c19313d5227e06c813f0211220e0c2815c90e738a403d4851a0223942416c50f104710f422c481d80720ff22b0c6b70b423b1229dc2590a761582405c43f08b11e6e41186d68f1f0f44178476f893e05ec0ae475b8326144c24c89a28e27153c2ab88f509b91c362c38b688d7f0644326c4c11ea21f8231cc0e108d518962528527209111de84a807a88e711dc312847286b30d6484145fb8cb20dac196454b88620fe2292c5f70e7d133e19288de86030c0479844cb830617da1fac03d07fd0df6011801d02110dbe0988357864a228a13bc58104ee1e6a193c42d07fd0bee216826980720ffa11cc1cb19c108d621683f681ff10d40d6808a81f303fc07c802482a3054411a88df0712238a11ac15107160e3c4af414981a200bc3b78160821f0c54087814912ce0e4c46f415191c225741ca89688293043c1c8838f11d1043e18b831512da25741cd88e081271afc4054091812225cc4b3838912d9024604889690722257a048c38d072e257203fc23900fe02442148093099611fc11a83f5021e0cf41b788f50e5a1c9c2f88fb2821f024c11a83f500fe132c240847f029208e404884a90956) (ReplayFast.packedGroup 6 0x1b7432345978662198c2cb4865a1b22194650447b88f6222a545c5ad1f1d11ee23d80b71e8e3c7a238cfd708e117ee05b8b4c8b2f17ec198832b06ce165c31683390ae11a662288fe888f702dc23d8b4d016e11145ba8b630d3229ee5288b9a88f702dc5a680b7174211ec018806f088a0fcc2d08ec500fa1d1c39f8ea5100e42847f691070d2a150c2a2854916c22dd4018807d0e821f143a18abf096e208c11a89f108da0c9406980f492070de40b8488b816e2e32432c0770e862afc0c48031064a453c07b801108da220c2a18234907f10dc807481b896207a40b5463583d20c1a27ec49f02f613f22bbc6b310350fc670090b30b890f3e0cc83878d6e1312138c65f0661058e1e78dfc816f09c405b8c1f165102de1388ff7145209c455d827102c63ea458d80b704e201340b186330aee0b3405281d714f612841f88b23070e14e22bbc0b704e201347038b1e82c73fdc1388a2910ca09c40b18a8b0692451c5634349806215dc411416382c6219420380b7009a381c13891471681058e2748865016e01341388349069e0b3405281f3080e013405b82cd014a3f8c20f8e0704e22a7431a85390566058c0c7883e8c6b18d4314855918b52196570827087e301bc1f9854721ae1fd47f6427187e209c460f8d7a9007412c2df45779f3e1f121f8c271016e01347038c1f07e2101c6eb43f1983e3682138c27105e70134145c0391d8d09c67fb827081fb393c01b806501fa152a138c27105160fc44018d7504e20a2c1f882f317d514e61598fd285e709c414583f11fe20bcc6858cd5006214e2179c27105160fc46b2428b900600dc02680b720ce4174179881505163dd42bb43f184e2200c05b804d1c0e0fc46e6840704e2200c6cd83f187e221942038bf890cb02dc0268e071815200e05b8451204a3f7419b8fee87e33fc405b804d1c0e09c41f88d29080e345a1f8c4e9009a02dc1668e07183e00dc0b283f1100615747568531111636645dd8513036e240a401c04d014a06f427484451d5a14c46ce8517111621942ee8cf51b8a2eec4014ff1809a09c401b80db004a013405b82cd04863fc2445c517111514e6823882284e345448a682cd0a7209c28abc325124545562908458a2a7101c6055151816e013416680a500723b72485c42d09c5233e467890aa29f00cc0c5832501dd047e08f8494a29b02dc0268e0691070654192888300f9452e7428feca2931144812514788a23f8a8a2c2cd1f111d763ae8786943328640354e7d8c5e39f263cc183033631e28a1c5ab0dd53ec628e8fb0a283147c6d2513f831240460c88ca291d30e5c4744f13a02201e25adc425083e2c1c78984e288f7063c0ca8b5a81bb11ec06e810490370f541cf476f837e206c3b7513d847e1cba578caf1077944ee2908d7c9f83036c0ce816e890710cc24184e50d763f0289cc2b30ba9137e25281ab09bd3cce35a8f32a26f10a42724c6d887e31b2568c03701822b423b1c763026d44d606d9133833a040a898c1bf0edd44be13983049fa3071c80e4147828e3f42084c31b021144b6339866f0b3544ae22881e9014d38b62d98e2c96c706440c48b629c9339241855129859e3c0a872c6df1c570b3c7154e018d660f541d142718172013405281d71c02109c8338c1f00ce007415783870c6618ec872856904e143967b290e49d470f9c30d8ea2a24f075c0b8512585ae3c0c3e886a7070d3d9618b8319055d2dc60cd818319c91bc67b2908516e218ac37851238d664332890c0b9059a37aa543ca85150e0d4288fc44b0f3d413e35890cc827f04fc3a34a038e8e1684827432f8cc60cba4ffca0313fe0d420b0c0d102c1447633885fea237106c25e51198d66226288bc5a122292b460d58ad080db050c03651158d66065476251138d661712888cfed1bad443e33786710e5544367c38170a217107c281456183361582610cc2118a544260c884fd8d6213f2883c6690cd6178a84ac6e30e5520260d29094824f0abc4048126a08f05dc8235105900a1fda2bbc0d9091e18bc231832d0aed440e2d09101832a1faa87fd0bb1af943f60d0816ca1f706ac27050038886400a87cc5b30fcf0ae41544109862a0422291c4ab02e1128e36b87e70a45034e06980d10945383618b83191e05021e7068086a1ef1f5c26150f58892400a3eac529094a1f52879c1a9020543c622881e101593b2e76585c49c1b006400d80b103ae067c70650ef80e6127c80950ed8cea19c428250eb8d6e1712874c0b105c237aa873c82521cb37dc03550e38d6e061c2604ebd88a23af2870c1d70d99437e1db83ea9e9f05e409883251e9d43761e98d22a1b7062c07850d9826232820b0c37902c1435e2d084450f3d43562d084450f7120060de8800a0271adc80950d387761bba251c4a30c4d434628e8d4e96bb1f247598b5c9f5b114c17087d11f5a02b271dcb97021604141b48e3a9d733ae486550c580e6431281ac4a52069433e35b90cd8b42170271cc6b7032638e2865c435035e1392864c073204d431e22986710ce628461708a10a18b127c850413f9d4a171206fc0df004904ae026872481b304fc06c812a82cb02a42138451004a0abc052812182420592861c1c1217d430628b8ec2a17f05e44f550bd8dbe1f423f4c45103d21fa40b84f2182ea3c82855c49f215542ee36f860f0fa1)) (q (ReplayFast.packedGroup 6 0x1724524907b0e7e37e45048ac88b93009c7ee842f18b63ebc04f8341066a0a545258a1704fa289c05d80890b92215a50bcfb3142d28265048c6a94972c345524a49804e233c5368a4b146a2a5c4ef8faf14923ecc5058b0d94123b4a54bc42f081a0fec2a98a4894db009c1798b21085e29b44f4842f06820cfc19a8343080e0fec2a989fe94db10341fd855310fd233e7ee8b20804f00f451388cf004e29024eec1db02e1009e4ee8b21004e110403c873f1bf231f4504c2bb140b16b47b249e7857638324eec8cf007200f401389dd140a01e439f8df913ce277c18c83171e060aec63589e893cf0d0419f8fdd0b5a0b9c7b248cf807e00e401e863106820cfc19a864506860c5470389dd140a27842178f510526279c83d87471d6616b47b282bb032a0bbc76983d313fe28242a9861507ee173c46784db090d027e04f8ab7140f10244f9409f85e6027a101c27b13e507be18c83171f21027e520809f057607bc18c831705823c0c59342018f8a1f0c3a08df91619027e54b809f03de29042208203161a02643a387411d661f14177820108b1080e3a687531bf21d0475987c300f60bbc1018458813f027c513488188a6379c79180aa90ff0d0419f833506862b2420482f313fd21ee21785530b9d1e363c6807a90eb3acc177486986320c5c7b94863872a24e2429c317062a17864348875072221fa04fcfb303de2a5c174833f066a0fa453e804117ce16cc04f804d164e40941608a40813f07bc1e885b308520ba41a08335013e0a8414988530e1e178413d8a048e1f09ec50345e183de0f4419a834105d20a4c42985e10192218c160827b13bd17861e882e90c860d0418b83150ae229b4431886910ea21f443d83910c3e178443f870f110129b61e8833506820ba4149885314fa40b41f98317063602740408171087e0f4418a827b13c605e453688ed13f20c945ec89e0a05b09ec4f4409f94fa0c6418b8e3f054e027c0644be79f6607bc54b82e9067e0cd41f48319062e0abc53e82e906820cd41e8902d0526214c1e88319062e0abc15d804104f628141b087930f223a5c6fc8be7027a277a5f3c31706320abc18a82e1013e281c5f38feca05b0aec8165031a06e0d82816ca7d009a0104812c361022a1e446fc809714813ece18c83172115214e18b83151266398c040885297cf214c125886893170e5c1c6898a97b3120406b44458836130a0f7caa5088a07bc54b4a7d807a3b1a0f7ca4114fa07bc0bb81bf00f61cfc6fc901d156d29f60f78bd9009629e42208fb302e601ec39f87411bf21f1453e809497b329e45ec81ef1f6605cc812873f0e8237e43e289f30882010c5f38a7d9f8e06f47008a5114f92f660f78bd90e7e41ea812c17300f5380618b831b0a452f666fc8441062e0c6c14580951f8e06f45ec428b80820a2a5ecca7117b22b12660ccc102e107be7008a2703de40947d98a78a04b29e431886450346121c2a54b6d80662db2700ca2703de380453c500f888206fc670884b9bf21f0c52841ef867e0d0c0ab81ef144e06fc4258319062e0ac415382f7123d212e158884a9fe31f0c4054fef86320c5c8944109807e12040844fb3867e0d0c18b831b02d240b47d94fe9a0621cfa7f1c1bd060d29f618b831b14fa2f64599492b8d6e24aa7eec319062e0acc7b94fd785763c0a222c445152d3f4e2068b1c9f3f12045884f7596423d4618c91449e9705dc7a88d8c888b11145524f1d85ae114c2d3860d0c0111162228e0788122ada222c0b706320c5c4f48445140e0b5c7814e01834e2e0a06bc1af01ad1fa625887e8979706f45ec415382a6040a5c1c4ab1f652bde04088b686d304141b4810a861b11ec1868bcb17d6168405b8af71d5a3b3c5c14af7887e2bdc7568d729bfb280c83d4db5881a302a1f6c339068a0fb260fc40d1b89001e003800d214120ae2a18f1d09b919462a1846d07f90e1e0c9838686a31cb439486870dc60d421a4c6ad1da10c3623d80b717022f2c23d8beb016e0d240a68c93087e2bdc274802900de1684098807703121d1c39f87430e82201c55f87c5220e0c344059155081a14346be8d771ae6186c21684a51056428476287eb0d5a1a54328854509ba034c7a54af795ee41821a4c34900ee1d043e288231ae90d261a48c96917b22f46cd4bcb88f635925ddcadd0c8d29ee6d685131b6922f62898d9891171b4445e447b816e11145ba84091a2e11167fb844488eb3a14891444588ea11ec4458ead088a17ec05b907b0e821f1453d4b4f885e30ea3dfc7c50c4f1d0483d45519e8e2d3a24ec551179511d67fb840908ea3d1c24dc40b1b3911d65fc847b1776367c0c7802900de011407283f30b4201f43a3873f0e861d1475287ab21ae1cf47138d9915be2b6c35b849f191e126c24e85c319c6366c2a4854503d2189c18387bf06f211d41d0839f098a092c102805c97771204690842d0a86367c0c7802900de0fcc2d0807d0e8e1cfc75290d72246170c24b8da30d5a202426e8ce30a4e43d46cd4b63884a13925a0c46d0a9511ee7fb847a958f07a405648a3896207a482248658d5a13122cbc6c1209111ee23d84090b2e345a1f8c18b064a1acc1f8459788f621945fc840b016e05342ed913f21b206ec41a88a105fe32846ce83250b2e228a432c47b10ca2fe254ec8f5085a149c26e872908f2) (ReplayFast.packedGroup 6 0x19ec46e8811042a3a541d6891692770c5c18a893b0722250a434c317062a3cdc18b8315071a0e5c49c43eb8d8a187c2dc802716122a8419f8335062e0c5443483eb0b960f4c49d89430722252251ac0411d8d21e631886451522121a362c6c51189214e20689f28d8b18443628add03de2a944f98a410882010c18c831704f63f5c52946c58c1e18243088a3905e6199c3628d59146a2a7c5508441013e2a4455486b10a3611643e287c31d2e37e42e08c6b0b3e0aec7b246c58cce18fc318833506320c5c78182bb21be1b144298ab1161228f463583d31559214e18b8315013e2a4405d8a4d1676214c35b887190e20e2443c4a4d87a6214a523ce8508b128e6307803906320c5c2d98f0303de0aec8088a2720f61cfc6fc83190636291c51c813d00820092523c43b0e7e1d046fc87c518d61164526851b0a2a29147068a46a02328845588f7914793ed61d781110e6d393602880669c87419c15546598cb20fe247ec3bb0dd912ee47e89050976243270cc6a51c2d34ce31b848698f300bc63c498587720edc5ea434d8e021bdc4c242d1869a0b4267fd01118fd332621783fe98f3065c7288fb501ed128e34984f10766128a5eac04d01492ef62178e4296c7008c15749d3886e173a4e8c41f16c5255e69d8d2492ab34c40c58cba8a0f107c21085069213393470c4901884644da47fc66f0ce21c8a468c8d11992061c69948d1832605e467f458591a215e42c2895491a3274c2be89568a4706ec29181b09197232c4688bbd030e2f22468c17f17a9232e0ca8c788aff15b42bac575139e15e44e845758aea15fc4e94165848601540b245838b0615d44aa48c99192232c47f84f71211232e27884ef1201232646588c909da234239ac6a10e6909962d08ece84c309941304f0b81622c82488c06b1e16244486b5171834e3eda8b7cdfb1f8d45b673d869aa2d71a245c286530b9d3c1e00e8f0686e700d40578088823b114c02682e300ca019c1e1811d06e545a673585fea27b44f415741fd859e07f2130c26100491a8e35186e89c3f114c70f5167940601ea5b4cb69198a2f5c61342558b5a0aaa127c02d00b9001612a8005049d1aa635483bca2cb12141fa4e5d8c5639724c9c993071226a28b1d085061545861a283370525457e2d3844f1f1d45762d98e0c9f1b3e34581514b807e402c1fd4df39f2e37cc11c51338162406a895c6c9111d436e8a5880a9bcf308c70642e585ca379a4b9c4b509662c0a292cbe7030a14924b3c96712e60e6c4af496787320e544b347098d661c22860c13121b53a4e1c28126884f109421386aa93ab3a4c4ea912b1365400e01e82b51f6e38fc0d680c88eab3f1c3aa88229dd310c4546c0af1519137e21684de8ecb07043b24e938d9e44ca40bc6fd102d1f1e21987c6941b02bc5064e5387e6400a69dc1fb21812be628e8d3a951f068c77444618932118240cc44d1031172605d85c88fab036c729446983c61f5206cc04f01b1048e09184688edb027c5474667804e2be20c0c1810ed909de3338276849300cc12444d1889e3a4a263c4d1098d456e351842a8c4f189c3a6484b8876212c44a448b895600fc2408e671cb2086c2455159889601c46fc879f001a3f1a86bcf0b1f391d966b0851702ea04c43b2509f87e6435a6f4c185089a06fc6f4873f20be00040018f3083a7113c0e94fa788ee1d1c2368ea5213d3b060268fa7016a3b02859c7c521661f0a80dc453203541a657e82e320d11e862d087a11fd93a667f68e991129170e62d80390a860fe42e1915188da11128a7c2c11da54536320862d090d406e75a85b305c2008421580ab02ce3c0a386c44d203517ce2f9870c9e17006c78551478036007c033513f804200740334f799ef241ea899c9d5226644ae37e912aa2671bd44d8512b8e06276240bc6f50df626a2248c3430c8a12423dbc7b7102d294e52980969f9706347e546498902192279ec1cb1e7a37cc80e448391ea120a511c0b114453fd606d81a51fe944a622990868f8f1b047d144bf8a1e126425f8e270f8e20b2891c54307e93e4e2368f928b6b00e462d83f90cc216d287ac03b1f6d43ce01d90e583523eda859c76b1bf21dba845c04d2255137e24084dea0cf16b42dac5b50ab1417614f80aaa08f076c366504583d2141a811c44f21c90dee25684af0852113c36f860b06f6174c2fe86bd2045334e6698e0ca04b409462d4e398a3a29443e28f2f1d2e38e281bca810e8e1d147528e271dd6106c8844df19be22a02816c4ff0c05409680f8f8e8c4b10cc312467f809a19fa29fc26b0a7e15b27b9c1bf20392d2603d87470e8a3a947138b490b852b462408ad09ea306a4791c0bb1c9d3bfe28a8e18823b046c08e80a69c9b39346e5850f1b45393628885151b3138666e98d9b0a36370a2d4c5a90a812b366fc8efe8a0312942808acd0f5d3836216907c878702a41e180a69c0f10cc360837a986b06a40644be7830a01f25ecc18300f92e0e0218c34918b231458e415d8ed60572586c03716192c862188e4c961b0c5418d814322652b262208c7c952f00dc70c49dd89620c5c18d89dc94db113c79f4a4b862a0c6c01d90f2949310dc0588e4c946309ec7184a1783422e0a504c5a7086641f22e4c431033e2a32013cb211492009c2e4808f124b0d0449245c99f5e17247d98a311f5e))) (q (q (ReplayFast.packedGroup 6 0x2c343b68ab120be1cfc6fc8169203a3f8c576413d919e04f40be8af30c620cd43478643068216e42b6810f0c8618c42ac857482fb015c09e8a5d005e00e4147817d00d604b4192819500fa1d0c55f80ef01ee0044236909d110505f602b813d051e297405b8a3d00720cd41a183170636030483d876d029e1cfc03481691bf237d4558804115da4074747817c827b015c05b8fef027a2c9a0becbcb14e905a66fc828b1f8d052e55280570062052c0b4809f01720c6418b82ff02fa01e439f82cd055e37ac2cf82a71ca610244fd42a780de043c5628829204d05f64f1840914e105a602b807513da00a47ee8fef0cce2c0403c867b0d2e1cfc1538a7506320c5c16682af1bd62ac42cf816882b7427c0ad41699ca62bb20a5caa50296015c0be816913da28f44ee8aed089600a418b831b00f21cfc6fc8c7d0f362e0a0b4c9dd142e015c18b831b006205a403e873f1bf218fc38a8a450976110463e879b837a0aec0b884291ec91c56013807d0e8e3a944ee86b7219a1bac7f78b428dd71264287864c8c7f009c4ee8a1713f227ec24c850f067f1adc3264169862e0c6c0b98169037a0cfc4ef89f9088241ec0cb873f13c237e401f8a3501290cfe520833f162d12ee5228b33067f41ec6fd8b8282fb2a940a5805715ba0cfc25d8173062a0c6c53c818502fa299401f8f9f021512ee18a831b03f229e40be8a60867f2a9402b8031062a0c6c19f8b1103f227cc03e8743157e1d1c3c48a7914c2034419280f501de11b402d82350a86001219fc0570062015c013807d0e8e3a941a0833f066a0d0c25d86b7219a3fbc54344bb893e18fc25b8631004e16e4365807d0e8a389c0878317062a1adc32684c30a1a11b425d8899132a26841c482251361052e02b809f13da28f40a5876d013e29d40148fc51561052e04f8a3d13da1db403a80c30dd606f40a58ae520c21cfc6fc901d1561052e04f89ed0eda0cd41a18317062a3f840a58a5d02621c3e19288388dd7010c18b831b1c0205c457284b120c245bc57642ff81720a9e0eb8e83062e0c6c8934057944e3fdc53e843106820d0c7fc8056842b2d0478a410f821e08547ba82a6842b043c15380b7042a0bfc30d8ff70dd627a450e802d0b423b443598b2c8dd7043c15386eb016e281a375c10f054e0854375847b15611bae08782a705fe186c5848215016e27b401685a1062a0c6c7fb8a21222a158452e81f915c91b16228852903c23c0234bc0b3017219ee186876c85ff0a9c17f887f0cf60bfa346c5431fd919ee08782a7016e214a17fcaf31562043c15380b7081627b2153c2ff021e19ec51082b1021e0a9c17f867b144202f401a8319062e25b4044467b85fe043c7ee8667006208542d0867b021d0a9e17f8215021e0a9c4f68a2100523f7433385a10cf73b448208af30d66186c584434d901e3b9a153c10f0562043c18c83171c7e0bdc15342ff8cf6085401385a106820cfc19a83430d2e410417f8fd313fd0bfe10a80270d2e41ec3a087c5101600c42d08ed1021e1b1431f8631067e0cd430d86eb0d1a2cb438086f7069a0bfc44e4697813e043c76c8a268cf7085433d8a27027b29040188039004e0c6418b80790e8e1cfc7528df91fda150c62d84231d8e010409e82bb055d1a4e25c909e8cf700d404f84311ea221e41fc43eb9ca61cfa173ca031dcd08563628b2684070b042268a52821f2b7408786c506820cd401385b90c3a16441498341067e0bcc62d82e708463d92087c6c5154a043c56e8203042a0bcc01380e506820cfc18c831705ce0fac519802f00f21d1c75282af0b3e108c2df85c18a86316a1f5c3eb013d0856179809f06820cfc17382150fea1ffc6fc87490b81001e21f85a10fea1ef488387ff079637e416088191c2a02641778a690752001c27a8bcd0d2e1e6a2e0c0e507d640ec505828b1c29128e21f85a1220e37e416088191c2a02641778a690d260ea400384f5179a1e6a10ac0271fda150c18c83172126316a101caa5040608521f5c8790a95043e0878adc8717150c74c410f954a0854362809f004e0e2c0878173035606b45358a0f22ce150c13d880d13c1043e04f86c5042a2a941c58315063607e404f80270b7229ac2d084a30b821ab408783eb0571128e04f8a17149e1ffc3a48a15141e0fae548827b13c10e2e1c58a60875b0c5418d8a968717027c1c583ad1496050c38743ad804e2ce42dc809f0c7e0c6451983eb1d9e06742cf82b907790e2e31f8631004e16e4365809f062e0c541c583ad14560fac0b991670572092c048822510b50fae31f86310d960ae408743ad9496050c13d89f88717009c2d0863f0c6216e4365809f0d6e1f743fa8df91d9e0e2c08782b914fa3c2c0208e1514810e2e01385b9013e06a40ce8a13218a0ae4417421587d61bcc362863f0c620c5456e809f004e07ec2dc861d0ae60e2c40882b9035a06a43658869075a24ec35b87150e4208545328325128224f42518914875b21a433d83ad1291204618b8315126224bc1c48391126619ec1d6471fa13e1cfa1c5c573062e0c541c58e630e3e0eb440883910726234a408c317062a24e41cd88d487170c5c18a88110716218a408c317062a234c1c488d48e2f012c22382c114a519ee38f871712910eb6379833f066a0c5c18a87150e3a1c841f4895b128a24fc4ac894f071e) (ReplayFast.packedGroup 6 0xcc44b24cdd82ca03245bb8d25190b33140c3849f1a5630c635b8a328c6318c48674a9b953630c469b8d3518b62f7e2a18ae896ef342c599cfaf0d53101c69442ad8d520ab257ecf271cd905967fb816508622bf480d47978a8e09f45ef429d8862387c25384a920160a320b2c8fd15fa38fc01e81651c8a046602680651d563b7408c829d17a905960b28afd11fa34b4026879716663492260c4990a1e1302599d08b1c9e05cc2188c5b0a861adc5198b3309323b0a3cbce4f01fa06d2197c43506e61144252879719b9059657e8d69007a3dec0b28b771a2234fc026832f1a7a18742b78e10865f00f42188c5b00ca019c07e8591065e3214192886e9c8f0bac1ce4e2b8c2a3dc257ec0af11fb35a45ba430b85ae114c0558afd0042236c2d982af00a618441438e2b224a0c2c35381e920d223f270cc7db157e03ca4e9c5ad0e2925b62d384371c3e18242298a09128212742b289d31ee245b44b64e018ce644725e5cbcb1a5905fe0d78ffc82bb05fc0ae4a87856e2a1a6fdc4a708f218e26b4c4091a1521961e982f089670ad41fa846d086e14242eb817310c907ce2178f5f11aa0b5c2298f1d1c3e233c34e8b8f20160d2c19c8345096607ca4d1c19b134525062d38453086625047c24cc1a142186c4144c8d886208dc79684a9094e23d4581847f07e9320e15a8a8697bf17145e6c005072e0bc25e5c47b1a152f262278e2a977f16b41574313816a2f52188c31106261cba5cac2670b162e3a26ec50d0b72009c30c86c10a9e155c47f843311ea1374829913896c72afc8574b439dfa316a59dc1cb089606147b345ef8cc217ba59cc1af1e1212ac0fb4b339fda1fec7138b4109892cb6298888c961b0c948578b6c8fab11b440e44bd9d3e12f20fbc0db007605ac3ea81f716163ce207bcce31942313c6cd8f9717f103ce07b800301e52c2602584471e62000c7e2426f9e4a031a135c26b04de00923efc7df22b61bb21d3c35f074e39ba580c42d08a21f3a0f9c1f313c52bce0bb8f6d1ee517c62f8872c95df3ddc1574aed831e01ea574c5a10c6216fa572c191149d2b166958dcf038e318a556c33d20510c0e1818e9082770d7c088813b1cca0e9c3b04aa99e6a3a6c1f447b99a52145c6ce44b989721ee2550c3672051220e01590c08ce300cc44143e1875a0f8216cc6711c31059616c8164953f1bcc77f4a97805e445a543c42f20b11c66329871886a300747bd4281a21e0d4213bc28104ed034e18980d286f710841bd4813a25a204a280c5270a0129f60158e8894f310fc8aa430d83f60c3253ac02d1e9d29c61f990d494d7064c84041d9961a0762532c1cb1989298e018893c94c335a40824a5d8672391a527c1c71ecd2936199855e9497199419849cb8a3a272a522d0b314a123a6008824c8cfb205479d411382260d8c73a867c917b34ec45e43ab889e0eaa46fc8df11d2238a2dac4230b691f3e252847f08f21f3a3b3c2cf0ecd27ae221804b038e02547e489ea941f283c0c7819303162f22136c26d171e17f24e7c19709851c6638c82a692a725fc4c186fb12f1160e467842f07f515f62c189530afa273a51cc26f0ad928d65b1816e90c70b344314a338a960a3423685431d96130a515c45305c2278a03bd16f00ed097674b8f2f0a361ac488d8eea84b7097412d87329427001c8664a0f99062efc0cc8bde94171a8436540df809e037a503c4b108a241124ffcc61016e2e7a4fdcd5518c61cde05b8ba087730ee41db80aa874f04441d3873693f3453477b49138b9a244a4f6c4db0f61244601b891093d3088479a42f986da0be41f448f1972a1742464c225043a2322477c8f1080223ba4f1cfd90159242e485815493c3008c78149df8cd6097c7da426d8bfa09b430147cfa0421f3a4eec42f2295273621783f893971104859845893571ac428d893a92db169c30485fc92b320047ab494587a2063c574460581a218124a1c51b148e3c6a3b3cf03100a1d9a4a0c49d1c3d24fe25484e4927b1104789493b9dca3c4a49cc9c3138a1c0c4d245f18be21c9a193cb850cae0c9a499c7bf08b124c66fc85a10f3e003470a43bf91ea0efa48bc2c1146124564e589cd0e0626aa46ac60d20fd234e47a84791846421a467d01f22bd23162c88066913b0aec2d845bd883616f243fc4990d623ef243cc24305b230e233dc2b50b5a114c1708c390556008405681670cf521a621b803b0346298c42980c890c702e487081d7003e0292429c2b71d5d20e6308828f01822bbc0a5482f88da3232408cfed0fea1ffc6fc87491c2a000403c480f8b4241023cdc27b14b11c5657885d48daf068c87a469787020b2c660467b8b5a10dc215415d8472072c25080d102ba1d32333c4530991190e30a8f948c7f10dc15a83728c630b043fa87ff1d4a001c3de83cb0f92206417786ff10150d5613c800506aa0bc20a7c119029d132626a84cd09b63362263c47f098d12ee227860b1e7d0ea6038911e85ff135c26442a786e21a2a145c03904c23b5209bc20507521bfc09b86d71d2a1d820bec6a31cee17520b4c43f1d41056e23691228297052c028804f21cd052e0328067051237da09ec5a1089a1f0202bcaa5029604f402b809f00da231202bc057027a02dc7568ae500de00c40b48a75030a127c7ee8fef0cce2c040ad8ab082d328f47568ae5062e)) (q (ReplayFast.packedGroup 6 0x29fe1e883d51ab129be7d78c6093c32e8c23d8b5292ab10d425284510855233601e85531e86142217cc98505f104e60b288cd14de04e223ac47514f107de80e8c6b037a0aec4f08170827304e40fb8c06919b04e40fb8c0c910b04b476a484b86e631820fbc84b152a07da425c1f7161a0594442884b08623fe46aa484b9baa152c236884b032612fa425c09f0862316c466854b08da150c425895514fe2cd4047901d08623efc5624b358e9a2aae3ac878316ed29fe4258dda92ab10c462d85550a96255465a847d1646384c6e74955968e32fc23e81a301b63e32466c51d0a9611b467b8f73201242aa442c1f7161a059428e8c630a9610c462d8035015e01343bf806501fa2e5477c88850a624524755446598b62da42a541f7961a05945ba8dc50096027c6e3843118b6152c2a1854d0aaa3fe40fb8aab08ca2f743aa8d5a88cb357c86890da83ef10c462d85550a9a150c2a5804b011e027c3aa8e991b9211943338b35119a25cc4aa81a303ee14224aac33112aa32ec192891f90de259404088f2919b023c0f88cfd037e213c48f808102f22332333c5b3089e4084333446580961d542a184310876183c2328de31f6211643e28e97222511962c3860f0b6615542a6844f1f7e4084215846505b22c0c3038b3d14fe0aec1eb8bdf837e2aba5eec44f1e5a40847124ba78c1e29b25bbc03312812dd6586803502ca2dd463480af016e01346ae8e3f1d6a18741e8887d130a3cd417c806296eb10c462d854b16d231725b6c01116d92da601a80af009a1dfc0328b950b223be44498401110d2d963e28b339d2e433a586c8ab152a286254dc2d71c012a6635b8f16952b0594537c43b1c7128662048ba09403068c7fe49fd88da21fa4a0c18b16192106581884091fb22541609030915710245cd484187ea45947304139827221047d7869f1815222600d902e908321046058f47027121067dd90b88beb113c34e8666827304e42fa86a902ca027c4208faf1aa62c7c01a851d032604742c18c6113d63732420cfbb1e3d17d609c8c071906371209cc5f502721aa635487179f5e302a354c409169904e60b281391f5e375c6a9884b0c7e318209cc1651f7604e46a944b38b5a12ca2facc070bea3ebc6e245f5886e17d401e8c3a8b5310dc2d68e1a8acb15942d44667889e04a470b842a841f00ec10741398a3a00f42048bad10161f243e58eb30ef216b415a8fb71e9a05cc09c8b6506620f44192896512be25843908620827328044fe851d01ca04e22fac409174d148e19286b5074509d6759878e823b00d4057811c841f19ec0648f7a82730f443c783611156083c13c82751f6a04443b08138898f01cc81f4289889e4082137c80d07f215542a684790cce131c1df416582ca342a053c451009a027c139829105120bb47f282bb04de029a264cfcd0a15059635484c90bea184447e828f225a02dc01c871702ca027c2d98237108210b4756880d1c1a0fe42aa847911ea2c0c83d873f1bf230bc80e81bd16d20b3c2d98e93070a008c2918a3490830b3c2d9803120f61d0469287c5033610ec278882d1a4e074c6974271864a1adc4238271108117d647e871714de2862278c51b1e81132626486a889a306f415d84d089931c5c2648165018e250421d8d69013e2a5454d842d16ea00e440683f9006215542a68f1300f21cfc54c8c2f1bf223d480e8f2d089e349c61484ef09e222242fa8886953710ec0188f131a4a143c69385b308763c4c03c850d0e7e34946178df90f6a26ac0258c6b203a34bc15d81bd0dbe134254acd6914322dd2264c6a911fa3ebc01c87171282114c21d809f1a5600c47898a950a1a2a64216880d07f215542a6847909920efa54ac43b1e2634944d5850f1a5e42ec693494192821c5c6b48b7514df34b4537880d1513150c6fe4a6f9a4a1a4e01885a100de10ec78980791da21a4c39f49419ad225045ba4a199f5e34aa4a0cb331a551c968278e8502d1179e2f382bb0cfd059e2d3804d08a6387c170872502ce3c0c29f86010c0e182c1e384ff0fbd248e57c8d388a83230c50c449d8c12169c2198e1f12821274316856514de150238bc16517b918c615d81d282cb1c5c76b8d0b0e2e38fc15a863111fa248c31888fd02ca2a246178d03101a34b454a8bde95131c5c71f82b51a55263e8568f7e8c631c5c76b8631131e2a6c6928a8919092a6e4c786311a6a2a6c64246319a062ddc2dc863111f92dde47e80350e2e3dec47e86311a09291e3099022931f23f401a87171ef5246623f855507e91c5e38b80bd11f91c5e6818d0b02ca03245bb87171232248e21d8d2b0d5216cc7068d27153210d40b2809f191a3ab462d84251902152c2a18555064a11e4614880306622c0c69786db0d72183c355898f132e0e1427b81f11245246601a85a714120ad4784808d1e9a0cc40f88c8116d20c9448c471782ca03245bb84351a7a1c5c62d85431a5a22543a68e971fda34aa38bcfaf1a5a1c5c13e8d2890071acc28a8a470b89005600a84191006094266ec03303012dde6818cdd02ca03245bb8631153734946958a8988620a342a186b70b8a3a943e4882d1f7e349a318cd3d15362a2468986311a192a6e69e843102ca2a6c2188c5b0a8634443a688951a59344674b90eb1a5518c63188d109a7b05946174b7782ca2ddc0644d37864a) (ReplayFast.packedGroup 6 0x37c76c807283030664138407383020c6403a840701be01cc05d8e3f098a01d420380df051a02fc2a9863718c5060618c80730b7201d420380df0a960a3405f89f9051a02fc2a584311f7205cc2e48b6903022b1c61341818302305218cc31900ea101c06f8073017638fc23184c5856a3752231c40700ea037c0398319098a009c05d80bf0a960a3433084310662172401e85530a9a33dc79e8b23090e373c192814b17ba118c1a2857110d6100443644c5817638fc14680bf098a0ad465e44c58aa632d218cc075080e037c039831908623ee435b81730b92333c24f8a32863301d420380df00e616e42c3854b051a02fc4fc828d0a8610ec74c804b158e0a342a6854308623ee40b985c90a9611b433086b7158a171424c87f50ff637e47138095012e13140de82bb0a1a177418b83191e062a122eeccf321da2f7467c458788623ee40b985c9017e31dc0c0c49f186101ce2a5846d051a1984218803d00ea101c06f8409017e10ec1f9818115322d845868aad01620cc47278173010e02c48998f7b17622eac5b78033064a01cc24f80d110de03d42c3875f0eae2afc4368eb31bea1e7c3ed8dc10bba130c1c682ee955b2d5c2a98b54953302fc556808716a5060603a840701be102405f843b15322d84585804b07e62e840c08b6a9617067c5854b0d96fe154c5be4b0b8a120ad45d04a999532102405f8aad955a2dac563c49f158b06646184aad96b2127c38a4a99817e10245b08b7b051a150c74c8ba308623efc5ce81990d6e12645194a71870a07da497c331125d16a601e82b50b5a3d34218855307fe16a42eb81551f0129361bc81fc941b0de412a498f8a3a05924b6c03303320c944748785864a3bd20c0c0330b5a0ad40c0477f88122daa31bc04d05e602ec01e843118b615542a5877f00ca121c1488141141a18dc3c2491f8cc60fd2488c5a31499210621891328e2b1adc0c38a32843308642af45f38096263a2dec0bb1ef502fe75680be897b2ab40834351856a16b41a88714817f01d405f840701be3d4478f427584fa09d43e4438b9e5e3a5c2de40bf80ea15cc06f81a9071602fc20485f2817f01d42b980df03520e2c05f843108120a342a589f313ee2e6c2a6846d08fa21041448b9d0a1e126441686b7097923be74b8f1b1de609723eec6b722361f72425c4af085502fe05f840900ea15cc06f81a91e4617ce2f98ba0817f01d42b980df081202fc0d48f23174502fe20480be8f9f225438bcb330e990e2e0a180bb122102fe03a857301be06a45908f231e1602fc1468b5307162dea2f9c03b00ea15cc87280de8bcf114456345bd8b7a056c1c345bd8d6e16f454c449d8d9e17fa137c4a50273114c79640df81be302c0b2813901be04741378bb9009645743aa8c0884df027c2298a29085a10245a6803904dd109e22983f1885a17ca0d8c4530b4e1824094849c823b037c09c816507e2303c08e84091816012c3aa809f145230245a6842d00723ab462d83f90a8611e43e78b0321b6148460886b90dba40d4213838503610476607809f085a179c28b8a2917723024204811d1699179e216840921b617045a6447588a2179a1f8c0df181a037c354429d8e2e2d3208ecb0100720fe206fc13902ca037c23a811d053a012c4258755086a373448c8ead18b6150c658833103160c941f88dd30c1e247a425c04b0eaa10245ce429d82ca11d421a843b053a212c62f85171d5a316c2a58c1d0a8611b422c8aab0f890a7604f8409173e2d4c4fb829c913f04c460e484b886a212a3a8c4ab1e590a762298c8c823b11d408e843502ca0a746e78fd10e9a1d643c1840917423ab462d854b196a150c2368b76853b023c0b2829d1b9a145c7e887510ef610245cf869f1aa627ac861818b19ea2ce4659484b815e406a14ec09f0b4e100c3048a870aa63ebc43d80c907ea136c727411d813e04746308dd5163e0a7208ec09f0812212c6318b23023a2e82425c4031f5e2d4a410c5a71edd17ce2528f2c88eb10d420ec5b320f9100e2d3860912da114c09440df8272059442580df080601c447e8409083a10d423a8ff9086a17cc645447596f62e7c5b082b112320cc4192847512ca186c5d2441d8902227a201c0df08063ab421a8165083a10d42f9cc5b0a86152c7f6846d0ff22afc2468b7688cb00f421a8a70883b32cc2328c1c8807059406f84090806168421d83f3013e2d4c4f089f7173e2d845bd89190be62dac20e8b9d0e3b2c042a545f3886a069c2558b6106620c941e88475031623cc4768ba50e3a1c8427144038c92120444f807316d5037e0b2809f158a10245d18ead01be3dcc3a68759196e00cc06881750a9611b441040df9d5a33e401a808d0956069c21a8dd7165232dc48c8c5b1616152c19880df08f20c940c58403160623cc74985f311dd2b162048ba31d5a00d421a8c6514e302bc08c8372913f06bc2d0843508760fcc838850d08b21f1474b8a71092e3ae2425c139086a0594425889f1bb62b147fc8a18958b23f46aa489f8272212c0b28ac508122c3434f889f173d2c3654a8faf11fa354a562cac5161a1a7c44f8bac961b2a547d78dd6958b2b1444f8dd6958b016454ac08f2005212e425840918c62a54562803d174202bc08c4ac594762e8254ac43506e62e82425c409056a16b421a88cd10962e7a466c4351199))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc7e28df9163633cc25a8b02857f10ec2168c5b0a9a150c01c83f91d5a3ebc025807320f600c43a3873f1e263a946fc8df50a1a16fc2e28097203a106c2cf86ad057606f415f84a5089e0c8416d90ed0a06043c37285ee857f11e42a6855519622c5c58d8b0311ea242c25a817319e63bbc6d342bd857a2a945538c8b160641ec795873f079a333a15ec543009601c42ed843b07e641ec01887470e7e3c4c75987891bf21ed41888097203a0af415f84ef080a19ac1aa83a8879b37e425a432b83ee04ec7d7832b00e63032195c32b085a10740398c08865710b462d85550a863ab47d7807308760cac401860f18210cae5e382b91a6d0c86227804b1bf21ed404b901d057606f43008e8d15a507de0fb827188122dea0fbc11d00e6023c062813b03ee009c216840920f61cfc6fc8ba10b4e182443d86bb0d8608dc3338b9d203a06f40258fd11efe27dc0b28b6b0c8e038436641f7881210ec02580710bb60fcc83d80310e7e3c4c6fc831113ea3ab404b901d0b662d8415e82bf1c1a2e7428a83a9174a0d4c190860f065621ba09dc13b1b8a04ec13884631a9e3ebc6e380731f5e012c038843b07e60f3483d80310e8e1cfc78987ab1bf21ed42868b11162a370c04b901d0b6608dc22782bb037a0b6c2af86e70dca372c2b285210a0605942448123080a156c30081f719e243e411f802104861cbc6fb80d11daa32bc2c89065103907de80e81bd187a3bec0fb8caf0e1205cc1bc85dc879b10ec02585db16262c3c83d80310e8e1cfc7898eb31bf2025c80e82bd057e0ea413c83cd05e104ee09d8d53027609c4231849d154a012c21d907b0e7e1d046fc87b50f8a025c80e82bb037a2a9c6a884f90abf113c30786df0b6217fc2b2855b1d16142a27ccea11ab112ee0cd8f328393143c21d8850827709c4231849d027610ec025907b0e7e37e404b82bb064607246ea8dcd1bb2116e2d384ba839310ec83d873f064600c42dc8f130a1a16d46e68dd90dbe0b6a09dc49d04e2118c7d7813b03920c8c6e783ab1bb90c8e01882df8a3624f209dc13b03930aec7bc413b887638f40b2825d02760b7c286890920f61cfc6fc901d037a012c04b82bf057a1ed43a387ab0f1200c42278b2f16622cac03885db07e616cc7b2823705b61b942b285030912048c20285f119f6127c0e484f90f3e32e42d185a520ca157c40e87ed0fe62c0c22d83228be340740de8c3d1df607dc65c817306f21adc2eec325074104ee21d804b05be41ec3a3873f0e861d1475287890f5637e455f8e27012e0af415f813a8b173bb4536413b9bf2012c03883f300620c44286860f087638f40b280730b663d945368b1b0276061424f84f91962050c2c5846d211d162e30780391f5e20741fc8543083e171430186010d5a1b84719858b0be20f94852413b8c1e16cc5368b1916363d9480e80311f5e016467984b5027604b40a1811f1962065c2b8846d18f203c419080cf1cf115c640e89730c722c0a09dc2b91db622ec0cd86b706f217141d0839f049604ea27cc49f029203441bc913c896b12d4538449d893a09c2268c379047e2efa24ec50f14c510061c2906485bf10ec499427180e62f8c0398c0708c601cc1388c0b00e63ebc606427181be118c039827118150b6e0258df90f6a025c268901c858f0b6c2e2427184e210ec163825d8a3611643e2894304ba0b6e2a187d4858f0b1c0398c10858f012c039843b0de6127428685b308020aec04b8a530ea609cc75982ef07920b6c16f860f225a00e45138c091bee429436f82c68803183c200449d809601cc21d84590f8637e404b8c110b66183c15d840194da3022138c43b105a1f14797827110fe11b44a18543103909c60398c110876012c41687c31bf2025c15d8f7f203a0fcc03887c509ce167c3dd87b50a1e12643078271080a127427c42718c1e06f428785b900e610042b886730b0e2f4c13882270f5109c651385b915de0e1413882b90f621adc4c0427180720fe440e842104e22c0a2c3c2b912f115c615c897c893b156c24e4565884212b45818c5a864707d43d183230a9209e400244638812118c5cd44c5885e154c43d8f9307ed118e2318409023a1efc025843b105a116428d84c5175e2ea45d5907b0c161b7c227873f159a40aa262c027174218242d3842f0aa621ec1fb83fb0cba00742b285f517390476204811c88c710240398b4d009610ec83d80310e7e3c4c6fc809705762e7c5cd85b31356143c5d28ba717390ea63da804b07e613ac27781cd07522444202411d969a01ce039811c86333c1c7fe407380e601d40d68318823b01d418c811d15d601ca18cc40701bd047608e8407081201cc03a846316f5047618c840700e601d4231828d0a8601cc203840900ea2e8c78f89f11f762e8408e8a2315d22d4a18cc40700e601d418c84639522037a18cc407081201cc21a807508760a342a5854308f211fc4f98f1f13ee379c7dd8b03173a2e8406f84a9035a200c5d286b91f4509c6070816a817f138c23c8a3680e701d420380df081201cc05f8b9b017600f41388f7b1bc909c62048073017e2e6c7d78dc6817f01d420380df1db201cc2038dc5017e101c03a80df00e60a341388caf1e4605cc2e4854b0cc2150c218854d0c6e31746788b111a9e2c5474c80d11b9217cc5ee8dc284e322ac039c075080e) (ReplayFast.packedGroup 6 0x3824174805702962c0c1c18126827706f401880790e7e37d4756842d05d2015c1f3861b0a5a3a8c88789f517422d840698ba30f5e2e747cb8b6b0956068436690fd09c6006c07086a11d4d034e01880790e821f143a18abf00de1cfc18887471d4a1d2425b813d219a202c24b86ad09d6138c0b980d281e3029c20480f1027602e405b861720b6154c5b08235064a11fc198886e827729bc5a940f18812029c174805700de04ec05b89fb13ee41ec0ee87470e7e1d045d18ea50f8a202c28680f082770ba402b89fb16a6290c83d8039101a1d1c41c85431d4a3fb463240f9a20a1f42053c073014e03e45f1411d89ce3d8a07cc0a70276355c07c80a704e103e605380f9023a1a4c6a740f9814e09c4053803101f1047608e8d5281f301e43a38ea51aa610b407c411d9f5e355207ccfaf18b61a346aa40d3a1423fb486686950a8a152407c80d3049103e622f8470814f047483d87410f8a1cfc6fc87471d4a102416e88951016143405380f9085a3ab45cf8039101a0fe458e8c61163e150c3308479160201347f68dcd1baa1ee42a7900b016a23d435d890b04c60194108831281f310ec83d873f1bf222543a087c508122e7c07c814702ca3714630882d1f5237320a3c027104638f46f08b3718d23794228842f0b5a409207cc6931b89029e83d87410f8a1cfc6fc88950e8e3a9403980a7085a03e401c8faf101a0fe42a18fed004e2c8c6318b01009a373c4118165016a019c15c859110bd03e6053907b0e821f14405850d0e7e37e444a87471d4a102403780f116a628642d686990aa62e747158515174903c621683f30b4242847f690cd092e150c356823509c627dc4f98b5316022e7441190c902ca06845b540a7a0f61d043e2843b0e7e37e444a83cd1f5e029c6e38faf1c7a20b40b28c631f52373a053c039087641ec3a087c510161cfc6fc88950e8e1d0c55f88071d663a94037807307e6168434990a11fda433488384970d2a150c2a2854918b6207420f846d162a2c4462e804d078605944ab8823014e11d40788ed503da07ac657814701f10f0e02680b5078503c6018806f0312034c12480f100823aea1e6d07b0e7e37e444a87410f8a1d147138409079a2e6c5a98a1902d220b42d6842f0aa62e945ce83fb07ee1854228803f08da21ec7c78b610d5a125c4e743cd88121a4c5cd42dd823a04ec6eb840905ba2e8c7d78ddb085a00c4204907b0e8e3a945d1803907f211b462d854d0aaa150c7568743157e1e2421d8f130b8a14343568b27165232dc47a84e3079a2ddc0b243cd82e606845178cf885bb0f3416e8165087638f46e442dd9f5e376c6e4803108763c4c2868faf20f61d043e287451c4e1cfc6fc87470f563a943a4806f00e60fcc4168dd11f5231940258097203a0aec0de82dd196e30f467c8185093e1f042cf82b905561adc40285070b850b760cb82b905b9111635b91511d9d0f362048ba285bb1adc76783250742167c7a442bf8a3a0caa15ec6b7088a3b3a08ec2bd01be04ec0398463023a0afa14ec059053904762168073023a00e46058a271452316c2a18e9905ba2ee21e1c3c302950af60398c0b079a0af214ec29d1819118e0398c0e879b102406f8073144e28a45a6803905bb02d40a582dd03be0c4a15ec13b057a01cc15fc6a918190af6039811d180e01cc21d83f304ba303c5dc8a250b4222540388a130e9a37e425c8ff082770af415f813b154a354c55383cd08120c845bd43cd806210ec6a7840916f63e940b290d1065706447a0432180720d5209dc2bf027630da15fc2bd064210ec19582bf05e610b401883cd163e118c70f84a9094e402c4064463963e0bcc01c8f130b6a3b0470687b91b990f3617983498072431c1aa42bf885a1024018845308762e7c4fb89f3057e2e84789850d1d5a2d841aa801b079a2e74252907d19b2167c1a443cda0f61d043e2882302ca43843bf83a9894205244008cea86ab10b422983f907f611fc2a688d2865741ec3a087c5081210ec19582f300720d546e28b1f1c7a3b040b243559f4a05940188f131c7a22f429090bb1b950cae21d8b9f17363a845d2860f1d422e9441690bd17390c8615e813b00e610ec190832b20f61d043e287471d4a00c401c842d14de290c5208c6118c6316c78983f90a8615542a6850d08f2171447a8b0318461ab427181731c1a317c61488230a2a0594633860f0db61ca415c88c910bd0cae2048b52864300c4204907b0e8e1d143a08ea51d66389c3e2832116a631847d7843b18ba317c6318ea1089e3c4c6338e3d0a1a183c36f816508de16cc6138d8f030a127c35682c7858e130a190c82d18b90af609d82bc857f16e401381b0857b037c15e8fa502390af60398bb883ef1cfc3dd8fac827704ec0fb82bd057e354c2168321083a3732190d07b0e7e37e480e81bd0876012c04b82bb0e862afc3a387ab0f1210242168fd11efe2e7c6ea816519ea00e42d384ab0342122c51a86cd19660de40668195064a391c3c242bf8876012c83d873f1bf2025c15d85b9085a01cc78f85b500722d0c12287e6857b07dc0398c0a83ef04ec0fb832b085a3ebc01c8ead18b60fe415e8479057e10b420e8dce857f009c5918cb520f62c0c795873f079a33da15ec42d00720fe423c8c5b1d5a0af4216803907f211e462d82bf02ca027c20e907b0062)) (q (ReplayFast.packedGroup 6 0x11d401e8fb31f6e05cc1f281a9051a2b8468b88cf1b3622f44f543e588ea11c485b85a7007a0ad47a68f7b085e01cc05d849d1f860cc42418531064a0f944b0449d8b4e0ad4025844700e60fcc2418cdd19c5120e0398ca088eb42dc2388383085e012c039847504fa41ec3a3873f1d6637e4635901d0576279c0de88651b46116c62d8ae11b36120c7bf900d19c5122e15485d3047e3fca241cd9b1f8e3dfc68b8eb119c511d601c8383085e01cc0cd807b0e8e1d0c3c48abf04fa25b4650447180e6367403990b7189e11a6217816688c7147c68b43db87b61d1a22fc0db004910760398c4e87b73acc846438187020f6c5c943e5917a345a1f1ca7f21ba34021edc38104fa2de21e6c69d0d8d0e0e0398bf8870309ec13f8d4a83e7102c5a841259e3a049433981f285cb0d145c78e7a85bb10a416d42d3a0d6180a165c4330c162082162c49f21c50aae2d5884a81b30acc2d68f890556008c121838102d619f406c81ba83bb10cc2d3860d059e0acc7c58c3911aa381c32d853f048a0772152c635054a19fa14ec42f0d8214b483988ff20aa1752147caff1856189210cc47920161b6c391872907ca1a3a039c40700e507b62ab854f0905076606081d883bb0b3c0fe85f522d1060605c818083b3183416782b3135a07f4184853f07b60f9c71685ff089e1a9c37641c9878e0b920c0ccc31dc23c3c171845303ae00843b3413b84320b1208ec4a5017240f46f584510d8a3e3c169914281e314b421681a1095641bc27184790d72037e11b864680e7102403940d38a5e2232053c2b301e101ce06980731816029c06980df00e60a742a840df814e034c03985fb01a601cc605813b014e0ba406980df00ae01cc1f98bb9180e2d345148071051e00e4060821100da249c8a3913f181e2f1c2d0811d1812078c0c08697037104ee06980731816029c17480d301be015c0398b4d145210b414780390182249c406913f07f215542a684790c8e0e0c2db82cb055d034e06981dd027610ec71e80d303ba371209dc165014e0ba402b8031027610246e28b1f173e00e44938337039237340ec8dd5085e316c2ab868f03da0b7c6ec41ed8a5618640f641d9806201e439f8df918d60aec05385b90d260b7c2da8dd703a637620e4cb1f00962cec67a81d9039232ca0eec0d30062029c21d81dd05ba0afc018840905d2015c025843b00f22e6c3a3873f0e822c547d7828f1d4a201c6fc87b50f8a371c635901d1fa2455415d81bd1b86372c30d855f1b923fb440585a10a86143462d85991b2e141a16ec0a705ba0594204803100f21cfc6fc8c6b05761d043e283cd1e8e2e841088ea31bb605a46ee43cd806201e439f8df918d60aec3a28e270d260b7c1e68ba3174a16cc0e98b9d0a1e12644d143cd84223a8c6ef42dd82ca22ac7d78dc7006201e439f8df918d60aec3a38ea5014e3a8c1088dc91b961c2486642718a1e1264262426f9c9618020eec0d3014e1024174805704de09c40ee8f470e6d077605b843b20f61a4c3a087c5174627dc30881dd02ca45544168ba520462e72138c0b7173509be1378f4718c509be62e843b20f609bc3a086110f8a2d4c108816522aa20b4633902318bd09be3498c6483db0f7484a4147a18e0772078c0b90a72451416680210152029477881d71f55034e05380f102ca027c069814703da10b40188fc5081201e439f8b1f173e33d46fc8039101a0fe463584790576402c159838504a907b60188409085a01e43a3873f1baa2c7c5cf8ea51bf200e44068fd107f2150c6e68cd32221051e06980a7027710244ff40d381e2029c7a3803102ca01e43a087c50e7e37e404f843b027610247e8901d037a034c0a38b9d0f5e45545d241478c2231ac15d842d051e00e440683f9225a155423c8b031846051c22786e50c05051e7e880311f8a12d467940d3806201e439f8df9203a06f47e88fc50812012c21687410f8a1d1c752843b07e6051c5d189f517422dac4058e670a1a034c5b04147901a150c0f6814704de09c46ed8a791bb909c68aa8fed1bbd09be4068039085a0fe423c8b030a9a1554147861b0a4e1ae436e8a9d0a0a0f8c1ee8ef92149051e6e78fed1ba104ee216803102ca01e43a087c50e7e37d404f843b0276051c138840916a609bc5ce4271887600c403c873f1bea1d043e28147085a10247568b5316c2114c6b0875116d5051e21680b700723ab44068a4307f230742aa854d22aa11e447a8c671606308c28086b90db61aac62f8d61070a309a09dc03100f21d1c752813b0812278209dc2e900b202dc40689fb0d1a3192078c409027610cc07880a705d2015c01880790e7e37e44ff8c6b05762e7c58f803918b62734493855708f2402c15983831c8504ee07880a708123ab421682e900ae00c403c87470e7e1d0c7528df9157e27fc80e81bd163e2e7c6ea8cb30182316c01c854307f2249c7f6846d07b6375c2348dcd1e5633d40d08233025a03ca078c0f11e8e029a078c0f10276029a079c325032a03ca09dc409085a012c018843b07e601e439f8df918d6407415d813b028e08445d2893d0a2a10745ce42118c220ba402b828f007244b441c4147806201e43a087c5167e00c403c87471d4a3ab4216814713ea2e845b080d31745051e2168c5b0072150c1fc8479028e07b65918fed1651051e2aa80390182) (ReplayFast.packedGroup 6 0x13467c1907a89531ddc3ba876b1bf24262245c47f11a5117e01b845e86f700c47a042199f5e0f940928c41043204946bb430387a2420a10cc219091612a421b8035056a02247db82b5086e059409283031412381c1f7913b14fe14d44b7430382ca16e4013812506063f0c268837b07de44ec53f853712dd134656189cb14e50c0e2988d3b12f2182c1818a7f12dd12a610c8165091604946a0827d128a2faa245c2190b72009c092860d0d3e077416782b303fa38047c4801d0a7e091471685ff089e3bc43f886a71cd61ab435e900b0cb211f45f58a0f1ae635d401886ea890711046a18a4519950fa619c83e884333df410c4471857628321eec2bb037a2a0a107c325032a083a10cc3dd024a359455d80391f5e16e4013821917d6282401883831afa01e43a087c508b20b2e28a8d7484330b2c305852d0d82155c10c89cc87bb0f741f2c1251ac90f760928d73024a0f7455d80390b72009c2c143dd875a049483d87410f8a20b46ba43ad824a2faa1c1c43d0882311216ac2d50dc20f748b1437b8b4e113c1bd842a86a3050c690848103562b445508106868710bc19886650aae09a219ac325207619c45b1874281eb00cc192835d0eba03d218dc49f18490c5626f80dc841f23a407a41f38f161f82045c437056a07cc0cf808a83e710dc1a84125824a0ba402b820f03ba07ca107cf47024906c628c8cc682cf061c5e8412582ce120c09290f302ce120c0d8820f024906c60b383e4825318242d3844f025210dc7d982b503610496092838283630a247408f5a82cf10cc1d681670956387c20e415386360c541a1833502a5059e09283ad02ce06c4039867b189d06c60398bb7169628840d8867682cf0eb4092807302ce169c219907d152218fc15a8c2d184a07c46298e07038211c20b3c073176e28840d8843302cd0eb609283ad0952122c1c143ad824a0eb4254ca9507050eb60478433024a01cc2d38383152241f40f883ad03da12a21d6c073024a0e0c2d3843320fa023c54881f119ce346c0df83ac8973020442644a995220eb2245c03522e10eb601a83ad1f6d11c61f183ef109a246c15a80c6875b0ad401a8f7b1c0e3a441f1891a83db071c5324125897201cc627812507ca11c425481ed1f5e01cc1d6807309a2068425587c71b3a32846d1803104fa065424544d180e613441d6c1ab075a2b8406e44d180e6366c0398ce31e56328225cc1251f4a12a60398d1703da12a40398c4f009614143138fc689530494234cfaf08d107b60928a0907c9037601c8143035603742408d21091e07b2092c073024a2e32245c07d03b338bc432412580e6126c09281d900e6169c304855310f61b0c35d8237046a11e4175cae11775049625b82eb024a00fc5a7419d81b606747ce448380e63664175c0731a8e12a4047848b00ea0f9406281f30906394439f8df918d6065c3a387ab0c12169c192887b0d5a0e8c1758857118621ba254c48300e6313c2458e510e8a389c0cb81f30c12169c229842f0aa621ec7c786ad092e130c24ec46d07ed122e1c18c8303e50f9e1eb851f04150f967d781f3824a07660398d98824b0f9403981250096015c1f381f303b212a4245860d093a00c485b84e6895310bc63880570096111c03984a9216e2bd480680311d6206f40cd8f66895310bc7e1804b088e01cc01890b71b5e2b9468e448ba16e352a23acd9b1676338a0ecc3e5024a07cc238805708ea0764039803109161cfc2548d1689172f9c82f8cc488eb10bc7e183e5024a07cc23881d90096111c039850500622b9468b41f387ce0f9402b81250096111c03981f308ea1834245849d216e2ffc6748daf056e3da40e588d1097112762178c710a9e00fc2d3844f025209b437290651399122e047807309162ffc7b48868891701cc24e8f690915127604788690917102c5a5447583e60f940398d4b08162de20f9c07303e611d21f3c125009601c403983f3093a141c1f38527005e394439f87431bf237d463582bb09161344674448b893a01cc09283e508e2141c2938e510e7e10bc271844f091613e2271cdf918d60aec30685a709c50f9e28383e5024a1274238860d085e169c0398fc309f215140cb8e510e7e1d146fc8e2718d60aec2458daf1e660f9c6dd448b9ca21cfc6fc8c6b05761d1471381970c1a169c039855108163ccc5cc83e787ce0acc897848a8aa301cc2058b908a8b01cc293cca708162d7a27cc04b088e01cc27c85270816347403b8dae8a4f2e4403b8b728a0f0f9423881d907ca049424e8057009601c41f985070cda00c403e873f0e8637e46fa8c6b0576149c254803109a23312254cdf9007201cc58484a914ee160a293c07318fe2c2463a4507824a1274217804b088e01cc7e184f90a0e01dc68b4507885e3f0c282c0731b3513e667f8c7f194a00c452744d181a237042688732893b0f9402b842f024a012c039849d1a962bd46538bff0d3e0adc7b48b931ebe347409888cf1f9636ba24ec475093a42da273cce9167636ba271c6010a7e3e6225cca4d15f912a602580731f8e3dcc673449d80e607ce34f8bf8824b0f94039805703e6352c0928c5483e71274254807303e512a623a83e500ae04961598124893b11d403980b7189d0f3621785a71e9a174c2eb860b079911d61f2847180e6351a1f2c0731b3201cc6ce847100e6))) (q (q (ReplayFast.packedGroup 6 0x1bcc1538e77046204d405a817d0d86134c34482fb0b8e115417f417d8de614bc074413580e604942af40e9824a145423986d10de605f407485f507de116c68340e9824a145423986d10da619a444680730de60a9c73b817d026a1b0c13b80b50d1208646328225043a08ac1b2890509ee24a445f8991172e072c07486cd03f231ea13bc6f318260c144e182190a9e08741158299137e24a445f894d0b0204446b18b4504ee2eb209ac1250a2a05f415386f31cee01cc44684730da207ec36986690b320c1402c80b5164a304c4e18219044a08741158a5d1dbe0d944828929117e15ac4c3899101d204441b189c113be1d8409a43058de6304c4e18219043a08ac52e8299125222fc2b5894d02220d8c4e0857b04b2158c5a28332854f0a9c28a86f3024a0c1429a81250a2a0c1421786f30b8615143778f610d46434c19b85cf0a4e40a41c9455f9b2210345c4454593aa08c42af43058de6271423985d10dea1a444e142a78b5a21ea0becf4702fa1bcc09282a71cee14d428a888d060a151436186f30d110c1628a888d0b72009c37983050a8b086417e8978860b166473e866f1ce2194c38c864713222694350838913390a9e092817d0a2a1bcc29a86f308e61744367854506e217bc153417d9e8e05f436885150609170e21786f30cae2e141fb44738de6271c8698e770ba50c160fd86f3024a0c142e18e771136089c116821f0462243c460892d13660d7c08884e701d712dc26989bb01d61d8c23945c3824a0c1421786f30bc2170c2ee85d48b87170c32b916b1136089c48045e1824a139c18245d5913608c44ea43058de60c142ea85ee8ba31bcc2f0417d82fa15cc2e8417d856605f22f7c6f3111a0bf42f0c5510ba7170c49c417d8a2a10bc379812502fa17842f786c312f2136426986890ba617fe422853f045e0d9441e810710de03a465b45d38462174a2f7c5150de614bc4bc45e1885e3ada2e8cf47024a375a153c2a71cd2155c2e845d38de6174c2f743c5889a40020d8c1c71bda3f240d843058de617844e383c91cee0f1449c88f1060917ee35186e90d4a10aa2fac3ef14fe26922d3d10d0046169a2f9c0731ae917c67f384a119c9077e05a81de8bdf05f44c141df8dde0f140ef8bd48bc3271c86989a48bbb0acc0be45d7824a36822eace77138d12ee83d8e2909750e4e113839289ef271c49484f713790e3e4738965071e25aa165c0730595174e4bf86fd12e10bfe17f821889e324144ce838f1321086610c84f10e0e1bfc4eb44f1843226cc37d89ae87cb193420884f087270f941c9439190ee22641c8886e8b871bbc37483370c561a2a2d5c88d112e1bec44d456587761a6a257c4af0ac90c2e863830a8b4f18f42d544638a36118a24dc4e9117910ee204849a885310cc32142ad88520ab21a0c1ef0b4d0b461a082d0870710ec1c145b780e224c209bc35f026d09de32582768b5718cc74945a7a18e28aa145c051051504f6038813c85a30d2c1684223844e088c03545998c5a18ec363458389b214ca290c1651a1114660c1819518e50e4e4d888f90726266a094c1290a4214648a08d1a8a8b270c2a289c4825304a453d8d228a3314642888d188a43148457c85151a61157e44b889b0dea22622a8c9c7138a1be44d2438d90fa21dc1c688988a8b1bd44e3453f90fa225c37e889a8a4f226444b870310f9141e1e387de8983245440b89c90df2269a0b7c0db1f0e05ba089c8bb12ca25fc4bb864f0225116e1e989a48807100c4c9899e8807100c1cb83911331100e4c4838d13190f964c58995071226821e6c5e110e20e341cb886684e309c45fd8199178909c60cd81951945059e5b8816717f508664e389c30dfa2692094cfb1124504961388c830252049410c90b71ad507767a6892e825309c40ee8a87025209c40ee85b9004e100c10c900283bb09c409483e504320774801419f9b12336c3b28c988253116c138819f086e169c227842b095a04a413885b9004e067c21b85a7089e10ac2568289024a00f42068acb20160ad41e6419f87ca09c410c81250982320c7ae8297086e00f40cf82b50a4e38fc2848507044e1514287853f081a351229fc27b126913060928271098210345438d80898309c421b82b71ebe23543068125150e1ab42a1802d03fa0b3c4d683190d4208fc29f81731ce617fc3888305098209cc12844c18f0e389c2608545881a36220cfc2b5033d149e01d84371d5e30d404444c5898a251a283c0c91d0d067e71f8509033e0322282c03b03463aba1f2c67b04e10e9e0ff83a684e309c41f244e78de614ba271c8dd0e0a2362262c94f0df2254224ec6b514d60f540de8903073d116e0928219170109c610c8125170209c421985b9004e04942d3845b0c1221ec2a986c30d760fdc55d823720a1116e09283ad881a35da0eec5b9004e0772191c1870bed09c613881251ae509c619183ad024a09c4271849d0a360b8422d449d88a6169c24e860920f61d147138f8f092e131224ec5b9004e04942d38acb1b1210bc7c788cf092e31c464c849d212d138e10c84e684e30eb410c84e3024a169c2068d770c1241ec3a28e2704e113e67ac90f0864704945f58d73024a08645c084d1188241ec39f8df908820c8c63e82bb08b7116c6ba44e7881a138e0928b8088d33d1c6c4445b88b635f210cc4690431) (ReplayFast.packedGroup 6 0x2fe4240816f189e359468b8ca1009601da0b7c4811a2e328481d81890e8e1cfc7528df51ac2338c255816f030f150c406416f8fd63fb42cf91291b4104ce063810d807210b41fc40d7a052042a063c2fb0a62035c06380e786be223206bc2fb1b322fe40268d65006201bc1af849901ae01e438f8da081af110c24c803103ee01e2027c4990322144c23b4015971e2e54726400f81ce013c17d800f171a0054511827b01ae35c45588ab3187e296405f8d6e81af09ec511841d14b2368c5708add017e368200ac0151aca3c2c13d841d14b206a45708add1b32368424c82370d6e152c236848520ca02046718323030e43da040c38502dd00566cc849904f6328435b8199064a0a342a5854308da07ca007c0e7009e0bec0078919171a00f400a8d21090206bc2a68e3b01ae368c57088f52196043435c82ea808b062c1ab40159a2e0a342a5854308da436413d8d65194201141278aab0e75003e68b8b8d1b3214c400a854b08fa121424c8431051a150c2a6800f044e313c6d18ae115ba3684175845318461b6c34e85fd0b121c8a00acd99029a345c1af90d9107622e404088a7031a3282007c44904f600b400a800e820b1cfc6fc8747100e3acc08f40e784d6013c17d80e7171a368c7568d6517f2011401f806f00523b9c3a3873f0e861e246fa873d15c22b746cc827b0932093c84f812d1b4208dc082854307f60ff4718841f113a4192082c00504a20c74008913519c611d40c28fdb12b2313a073c26b009e0bec5c680e717f23b9c3a18abf0e7e37d43a387891d4a00a4650827b020a08d4236820e820b2b74570842d0a8615342aa8fed11ea041409c8da081cf36646b28bf9008a0fcc24c806f00523b9c3a3873f0e861d143a48eb3191e0c4439e8e270b4a168c56f8ca104f6065c230824f025e04cc19485490b7607d42618e311e1a039c12d83a50e610ca6099812f04f6168c2d28ee70e8e1e247598029000a0944194824103ea1cc471883a51e19003e7f687a1001e1fe20f9c4c303e6001217fc0290d7d09ae17d804f1a2e032c1358513096e2cb2135c26b1d5a3662135c04f0196053468b883d023343645c6404f809e152c236828d05f604647918f510b9202ec54881730be238fc2a082ff02aa244c6cc86b709861f5c62785f7125631da08cc04f0a9611b417d826b1b3203f462781190a42089e0e390888233012c1138d1681fb10c401c80af009a0dcc07e811884d7013c2a582fb08da0a342aa854d0a863ab4153847904d6313c1488d7115622acc2908c91184623d458181c70db61ae43558385066207c48ab42919a2e012c7e38b35194109ae22a8431052215542a68543066a2ac4559826a866b10c419a8a930eda23d43be842a866b012c7e388fd0e9a2aac65542918aaa153451e8a3f04d72c0c47a9006844f064c7aa419d832a0cd2032c04d016a01920a7c0111bdd047e56d8adf189e011c6d0404f97f20bec0a7835b009e047c0ce8143006219bc6d18add189e3594650868300f23cac39f874519c637e46fa8e27112a368408284b51b3215c40cb8444833b0bec0a7804f023e0d6c33780391b462b746278d650d0e1a0c83d804b0e7e1d146fc8e27112a3dfc6d08ce301e212d46cc8571033a11b413882bc823f124408f404f97f215cc027805906a5013e56e835b029e013c756880d0062150c2aa80790e8e1cfc7528df51fda04166d18ae101ee03c46d0404f829e013c116822b00c200c42ce80790a861d1c75285c50d5a1cb46d1404f829e0d6c082804f1b4504166cc81050b3a150c83d87471d4a43aa082c46d1b3200e41398291020a313c6b280310096067423a4105806201e43a387430f122afc018820f1941013e0a7811f00720fe41fe842106c644b42cd8069111209ac027846b10263b2458186db0e56089c15c810504e2239a1b1c11f06b609cc01c83f9083e36645708c4f1aca00c4718804b1c8211d415d8da10b6215c208fc0390cea047c6148495172e0ff419d8347009e150c852802504e608fc6f7435b829e00e402c857305f602d4026806706b620342c9835286b739547d283559b322fe46b28da119421264037909f0e7e39420a7c03900b215cc1b18ead101a0d54063835316ce44fc0358377029d0d561b182f3101a150c756803915c2345c5fc8ca106aa06243f585a11b410d4e44b840f0f6e1764340835b11220d4c814886e86c70bec1af85310b0d0d7e24d8d16866709f483b4305a1d6412c00242ff9e1618da12cc7c904b21f0a17dc5f31b350a9e756846484b3284c75988070945011e2d082c1089a20447208e15103222543868a690bca096429d804707660cca05fc1ad0a5a24642168237191a01fc05f8b06853304c441e427780fe3cb210cc13f00f107e63d883f482fb16146ce40eb885e1c4c82440e98de60a9c0fc80e90a6a049473b80eb0da2226c1138231121e26cc273905b0d860cc41ca899681d701cc37982a703f203ac21e8515024a05f20fcc515024a1bcc1538e77138e1b440e5c073024a35ea0bec93317e904d61928c9c81d703ac2e68e3f0a12089c2c140eb807a3324269852e81d303a4379853501d2049437982a71cee04d4368889b0462089c116821f1366243c460892d06be044429781fb01d504d609a80e9024a1bcc1538e7709ce1b0c26c84d30d1217fa09ac0e9024a)) (q (ReplayFast.packedGroup 6 0x59c61e8270820b04146d14183830606546778c3d195904166cf80dd1f52313c06e82db020a060c0ca82ef0b420b04226816f012e000403c8ed10e8e0e6443a42ef99da30f465542eb894a076c8238ee30246442a082cfa9020a01ea16ecfa9020f066c03d81071b410b6e06e8fa908de35946718c4f03061b7c295844704c601ec0de873f05ba1f8a0b7c2c10e9a1d4c74b8eb3219a0e64177410980f6041e39f8df90e8e3a948678c57112a35b207ac44705b5037600780dd01d702ec04540dd81ba024c5fc80dd8072003c7d781250b72041c013810901ba356429686c111fe03ac240847908fe414c7b8854f201623d44858e2102de115206ecfaf053616e4013807301ba10bc55d8d7d192614b436080eb1dc611b4829819501ea335214dc0731aed03766908143090206ac25e80dc82130bac083c00f085e0a6c0838109191235645528aa3005e14b436080eb1dc611b4666819501a20c945d9410985360424007416f816a0194110816e8213041c2178faf15c2368c56e8d9d194214b436080eb1dc611b4829819519c603d67b880d10a8603d2083cd210286120408481ab0aae0c54083833d06590a6e6a3829b001e10bc01c8faf024a36846ce828b189e02d46b2855d112625742b4914d07fd0a6e0a1800f1f5e04946d08d9d0516313c05a87691aca0a6c708428b9f5e0a2a175c07305d635d2069c90901a50bb62208c6c85d701cc2688d7285cb01cc6bd42918a860672145c2c11da63672101c04b04fa080a131cfe900f5058e225851309321d6c0b187d70b4245620b1c1c709321d6c0c987d70fc237e43dd91590ef23f1c4b4809909f6169410580490daa0ec40b1421b887a38f20b7c04d00ca05bc03382631c0a114c189834504361bc20a7c14f0fa509ae1368d46801f003c135826d80e63502135c00f1a8d099e24c850f00a1096e75988071bf2011a116c073188108ae2658cd482f3112c2508179095242fa10cca9117f108363648898835f06bc2db401597e605f464d400f802a003c0fac0731af105f6018819c826b11b425f401585f6003c00a813502fa2a440b28517104601cc3e487cb1d661de41538c41038e1d54020878f07a209cc442820c83e718a46994135802a003c17d817d043204d40398b81044e059209ac43d035a01cc11584590f8a3a5c0f98b8b0a5a07d4240813483e711643e48eb30f8a3a5c14685430b8a06b448c8ead066207ca09ac919066201cc0d68509120a2644278839b062e0a7c86689c5026a1d2c70080be845701cc0d689190a1a35f455d8ab7051a152c756854d08f2191c47a86b91215089e5ae8822843301cc85a8d7682fb0bec007801501ee05f407641f78a1e35ca0fac3f515b213820f9cf0d07320e5c47941af903213d4386417d905a1f140adcf2f1d2e43ac0ad87dc823f09f42a38250802b0bec0078015012610f449980730072143c6b98031085a203475683f90a86324c089c46d0339040e0398c92802b005406587a8802b003c00a80f180e635f200ac00f05f60054049c07317d500560398b81002a01cc21e8ee700521d1c7898eb30a1a040c7568abb156e324c78683c90126047c078811319aa37cc620411f9dce1d1c759827b05da0aec78683c9156e2aec2168ea51af643347f686ad0a861ca411a83fb1ec211e400e8126822710b42298276820710f40148f1301ef143c076c0731ae500560398b81052e09ec00a400f801e367a048c0e304c1005615c8936801f003c00a80c680ef0c9465140518336014200ac077001e00547a88a9100c336742a38d9d1b323284875904b06b9017e21880390a9645345a1405190e6268a00ac03900ee003c00a881d101a017c0288a5501d90146034888900a201842b6862d0c764534076836b0d1e0dc489a8103066e0242076d0a91b3901862be8d9c80bf003c03b8039002a316c20f880d0b6a0bec076814300be0184701826304ce06ba076c00f0072396c00a881d1852203402c8d9d0aea2f3c133914d052a03941b38112802b003c00a862d0a7a03b407b8e3702f903de00780ed17f2005429e862d0a8600e403b8065111205f41b58b850d1e0dc419b811f1d5a14b4216803100f21d1c39f8ea51bea17143568ee301ed047e29e8e5d0072047c8a69135020602464f682b90926024208fc03900ca313c2da83f9083e35945fc803100f21d1c39f8eb3100e37e4836811e81db00e4076842d07f211b4756854301f72fe4018819d194103b600a853d001e16d401c807705f603b40a1914d07f2107c0f940ed801e00e472d80150c8203b48a681f501f60d9c145829483eb0394247805902270ae408940ed807201dc0078e5b002a190424785b507f22a8407641338062086200ac00f1cba16d401c807716863bdc2ac8feb083e10b431786630caa123c076813302fa257400a82e504da08ac116872d0dd904ce099817c81db107c02c82fb172a07cc15c897511762594076811283e7050c02f806104c606be300835482df013405a8263015104ce51c8bcf1da901de0078077018d039e4c289e880ef01dc01e82fb0a9630a40998e4f01ce221c26d84d52032223427784ed109e226c40283c707222f0c1c641339a2e02bc2a58133090211b4057828d0a86313c1488d64826736641138c4e81cf14c40734077801e01dc063d0b71b3901de17d80c70266) (ReplayFast.packedGroup 6 0x10b4756880d07f2150c236801501ba01cc5fa8a1b000e3fb206ec81102fa3272000cfaf0072043c00080bb1e463d44146854b0a8216442aa858f03e60554035822302961b2c110872707820f32000c1f500e62fac03982c703be36140ec800100f605bc70a407f8072037403f8c51152210b4756880d176e0fe40188277183501fe0308faf01ba315c35b80fb1e4617240b9807e81f701847d780dd18ae017c62c90cf0fea30fc1f985a1176e01bc16e8c2081bb042406e8039085a0fe4236880d0a862a4407d40dd8212011c0308faf00be187c01c810f0502037405d8f230b920a342a585910aaa163c0f9815500d6088c0a586cb04421c9c37181070246359a083c1071b3d048e6d58ca319ca18146d241078d6e3f9c51940dd80be01847d7810701ba0182084c05f00c23ebc7a88ead0212041e6b3810717d104260308ead1ea2037602f8faf01ba300c5fd87cf1801037606e8da91b7a066c08440dd820e2b9c5718dab112a034c0b7807a80bf011c030860f00be03740918a91101a150c023860f1f5e01cc6248bb502663132091cfaf0d923ebc0b380bb1e460a34631859101e21054035822302460f4c11089a882cf3ebc5dc807318920b1c62140dd80be011c030860f1f5e0454087816701ba00e421683f908da20342a18a91012601cc0ed8d7902671acc09941db82fa327a06ec0470c1e3ebc364810f022a059c03982bd01ba36545678bf31b06048c05d8431051a152c35a888f0aaa15345ee852e81bb01cc7d780dd08620a342a580f10a8615542a681f317ba09744018d7e82cf3ab47d78f5100e603740b38d951b063a8474e8a6682cf3ab47d78f5100e603741638d871586048c11b84590f8a08043a082bb142a3b6c0b38cd680ff0c6c519405f80c23ebc01c804700fe0864548842d101a0fe42a1855508da2fe419882b90c1e0a2c02f8ca9064a076c42d428b806201e43a38ea50b8a1acc0ce8cac843301fc0308219008e183c7d786c91f5e36645fc8d9f194202ec2a0892a843301fc14080611f5e00e410c423d9d9e106c028407f9ea201fc5fc416788023aa203fc0611f5e3ab47a880470c1e00e403f8167043301ec3a28e270e8e3a946cc825b1b3d01fe61e89091b32367c6cd849900a1018602380610c3a01fc10c8c4100e601fa10cc0390b7a024c0398d77229e35ea075c48121f501fe627804700c2187401c807f0b7a2fe203fc28b1b41018603f8061047a049403f806100e6024c7a88d7900e635cc6bb80eb1925018603f8219024a01846cf428182e63c8c138406180c201fc7a88bf880ff011c09280e905020af403f81f500e60b6c0ca8c9285b714b42168073007201ec3a3873f18823a9440683f90a8614042e286ad1dc608ac6ba42bd80e635e403982c71ae50a060928d9f006201e43a38ea51d661e24140407f8a5a01fc72c42818f2e367212dc19b21d6194415e40dd80e62fdc06e8bf2847b2a44049422f887a0bb2077c325032a03ba0fcc1f51b3d077e03c81d98e7e37e43a388071d662af41408d8283071c6c11e40eb864a09f42a3830481d3188c092862081a71d1c12d873e80bf04943078dbe808f011c1368d47008f017c06980eb1f52011c0748fa90be503ae075822d01a503ae02f8125008e034c03980eb17d63ebc22080731af60b04100845905b60b2a069c05f1f5e034c01c80470de60c9c0ec8125189e02d40268fa903be16ac29f8a5d045e2e1c03140d383b2017c02386f301a6060c0758bb683073ebc092818281a702d47d480d283071bcc1e98183016a3ea40ef887d0a5e1a442d54183830631520ecc05f008e03ac5fc8faf051604946018db9030709f40ec907a80bf060c02f81f483b70ae419883d3032a0c94267822512bd060e02f8d9e8117454c5f5405f808e022c02f41238a3603b202fc12300be09b20b6c0311275048e02f8d4681bb00e40398bed143a287c39280dd1d822fd206ec07304ba11045da408b952202ec06e405f808e1acc02f86b307a61bcc15c87a9024626044b8808b182e1594118895282470ae43d4898112e20d9439a8e91071d037637986c92231022e0d081db02da411c255852905d6048c3508b5b0a05017e02386f30d921ff2023c05f01e2011c05d808b03f2011c02f80dd1f52060c620840718c107e606e805f008e02ec0458073088201c405d85c91522060c6b98073105210c466a8d79093e1adc80988991af6397c14481f885df0fcc877404785de017c023812501ba01cc7d78beb05b701cc7d48d7b052331048a78d7684ef11b4148404785de017c0fa805f0126037402f82db008e01cc7d48c40808f03c403982c704ee40ec3a3873f1d66201c6fc804685032b04140404780e62ae455a8d73008e0c4213bcc95085a09dc64e8187102109de2278276862335ec22786df0f5e16cc1ee860285df09b402f42db81ba017c03982db09be35ca16dc05f03ea017c04982c78d6e299c0cd8ecf0e8e1d1420d8ea51c4e0b1a140c0471b0904160398cd480bf041405d808b1b46041406e805f030702ec2188f510a562a4401a8c5b0a9619840f98155090e1ec4322814b068e0d141ef828080bf2a447a8805e820b351c5fc810501ba0bbc0b982db094a1f1c0c142db85de0b6c06e42ef81ba04147d48faf0bae313c03d873f1bf222548a78d6a820b351c0828bf885b7)))) (q (q (q (ReplayFast.packedGroup 6 0x35d47f690cd1462145c0fb85430d5a0aec0b28ead085a08d47718c9307f611e423f819519aa007409384a102c1048e0398ebf08b1018605282e9002a16e454f80611211010603a8040815300544d58d7c808301042288015014a3b9c3a38eb300e60ba4054809f019605946bd8abb05c628c478682bb07920f5c09180ab1afa263c7f286df02da1ab410340a9802a0294172842703c200a40398a31057635cc4d58d7d0c1e162a020c0a5002a3b9c3a087c510161434173854308a21d0c39e87471d660ba413d8a311e1a0aec05480cb00820592054c45103c243c40c1801900a610841fe8c2b0a05010605482050082093a00ac073170207d40c6801503560294174803d00e616b415a900312aa3c240468a2302ca10340cf41ab831a0054081c5ad020506360e58073075a029400a80270aa610fc039818d17d608d46ba8abb1266414c28a8e2b1af9063634c807317d6245c6204015839600547dd80731eba029413d818d014a01cc2068a59188d063601e843f1ef602c40b28b5d14a100560c68093024a1ecc00a418d839602940c689170125063603981ab031a1034623418d88a22a2c052843f004e024c014818d085e01cc0c1901f081a2b2a0d5c073188202942a9843f085e024c0148183031b059415f80ec830728c415d84f882ff19a433585e882d7184468a416791b61d9a0a5cf8905ee274a0a0c0b91bd5030e21980c282070ad446640a584da029409940bb87d62852052c0a51fee02ea06ec33108fe247a05dc0a5017603b40398c41007a10c47ff8ad702ca037407bc10300e6085466a40dd807a10c40bf40a5814a03dc04980bb00ae0374091814101d603b20a0c16500e635d47a58cd48247109c07640f7812601cc05280bb01ee05940768c4115da01cc220873f0e8237e43e28ded19c245546ba81bd0f5e35f207bc0f700e6310405280bb012603b402b8073157611042168ee70e7e37e45648ce1057606f48ae8d750472335408ec4ab034205ac00d80e102460fea083c4411592050467040eb885a12ac09c40c38d82186408340a58176015c06180ed012602940a5816500e60b941868d78814b029407587b30b7201cc01485f303063ab403988630a323d02052c0731af63ab421691210be602e403982cd10c635e466a8c9309421f9417381bd0a863d6405240eb81724524147811c818702ec0b380ed045a030c075414b9e8e03da061c09305ca03dc7568073029614340c681650186053489d861b0532324a0c6cead0b4200a40398c931dce1d0c1738ed1157e150c356823505d611b40ca8a2f19a90606295901482cf02ec02b80ed0126059c11680731aea01cc117818d018606046bd418d80e635ec21685a100e600a4773893d1da21cfc28686ad1dc608aa0b3c16700e6362c206846882cf01cc0768167030714546bc816f1af9059e0768ead012601cc014822f1e82059c28c418180861d54014806f081a3ab46948c8120ae2a5c7a08d8d1ece34bc39f84eb198105be28686c10c3213747b888ff20a6165a011c5ad085e120401140d78c320a72011c0d700460ef4578893e82cf059c7a385ad183e12ac8438439126636d20b3cc0d18c6052e014893c817702ec1364141857606f42c540bb817604ce0398b80820f16b489c40d7807e2ef41b480d68177041c05d41238aaa2c0c4b9877d070a28d2084c2450551041e0758107087e04240b28b6514a104260398ed917d5041e07580290ac103ae07580f780e60eb2075cf4703e902ee17280bb01d63fdc04940eb817603dc0b280fb04360594014819101d601cc082cd75148e35f207dc12503e903de172805701bb051c0c040bb845a0b9409281f5017601cc021844101ba03ec773873f1bf231f404a82bb037a03dc1338d7481f700a403982df1af902ee03980bb17d503de309858a81d7146c35883e481bb08b422080bb02ca263c0498029065502ee76c80bb045a403c0b240bb80ae02ec06e8cf9024a33da06ec4b701ba0394204840d01ce364c2d48d9081bb01cc0b280dd008603ac6c98869193903ae2188125159e326c0c98a8f08da121423e8f551c26362a073c1251af103766258125189102ee082803d086202ec039816501ba3ff40d18a5714b6039c64e8fbf192d039e0c981b102c503765008c188177059428e81310a9611b4192818d1c320e1a048c49922b101fe159825480d70fbc36485f880c7013417c80e700c5019e86782c10ffe0f2c1b040658de60186307800e80bf01340f482a508bd011e13e854721610056039893301ee35d2000c039008e000405a804d00be10b400a88c518b5005602f804701d214b421680150c3a1b047718001016a018402680b50072019403389cd1c0a050423c809080c314b40a181ab030603aa02fc001009a02d401c8047021e017c72a80670b22316c1fe841f03e60f0a02fc001008e005430e805f085e013405a803900ca019c62d83f91c06155c233826080bf395400040159f4a0006000826d0002351a003c19b00f61d1c3a28ea51c4e096a000c04700c23ebc02f861f00fe00040038a911d5a20342a180731892306462591031769001e023806100be3ebc30f807f000200e4087816701763c8c7a8828d0a9615042c885550b1e07cc0aa822300d6052c36582210e4e1b8c1e0840301ee317a000c6f31f5e00e403980011522) (ReplayFast.packedGroup 6 0x5403b4119802a046212cc01504e1095600a8380848b00541f1423d802a3f9a117c015103d08b600a8cfe845700546374227802a4362111c01520f1088600a8dbc843700546dc4219802a300a10ac0151801082e00a8ce2840f005456e4201802a2f6a0fbc01517a107d600a8c0483e7005465341df802a2c120edc01515c1076600a8db6839700546b641af802a36c20d5c0151b7d067e00a8d1e833b00546a6418d802a2a8a0c1c01517f505e600a8da882df00546d6416d802a36920b4c01517f9059600a8d1a82c300546554135802a328a099c0151789049e00a8a5e8247005463f411f802a3282089c0151b41043e00a8db2820f00546914105802a346207dc0151b4503de00a8ada81e3005456f40ed802a3392073c0151999038e00a8d9c81bb00546b740d7802a3592054c0151565029600a8b8c813f00545ff4093802a313a045c0151b3101ce00a8d1680d700545fc40618d6a01aa013c783023d008e0008d02802b029400a80270002027c0118165012601cc030808b01520d246b940a9802a024c013800102ca02a4030807301ae360413e894481af0054045804d012602a40398023007210b46bb8333025604e411f8ead094e12ac0128f3901c5024e00a8023012619e4045c0730116310205fc45303d21324451408b8116029607d80228117022c2208e39014902a603980271a81029603980271a8202946b9808b00e6110400a80a91aea0f4422c81c70f9605e43bc8cd504163fd40c58c92814b008c03985b31c1a35ca045c015004e00040b2402780e6008c073802700e6008c045823d04ce146c082408b804e01cc00a80b70072022c621842d1d5a00c462d83f904ee3062045c08b02ca01cc6b9802700e6008c2d98e0d0152298a045c015004608440398d77004e01cc00a803901da10b41a8803107f2324c2a38112804f00547fd809280470b94039802301ba029400a800102ca3ebc21f8039004e18fc15a808d1a8235dc6208cd504fa0b040df9038804f00540008165087e009c34c808b015224ca013c02717d502a628b8d74804f0a446a0402381ba005421f80a50d3e009c7fa835102ca03c4159802302e60dec5f54027802a0374052843f01523ebc05f81650aae16e401382b301ae1a24060895d0a861a7c01c8beb139a00c4236819d10ba21842bc8c98817f03c449980be81e316e4013816f227503760fa80dd014a03c40838ead168203da083c0f10a860a3207bc5a1002a00040b285bf0ff22afc2468b77192503c60528015085a316c2a18d791bfa2faa06ecd79014a005421680dd1ff22faa06eca890153203400a40a580e635cc0398d7b00e610fc00a80a5016e00040b280a901e238f406e40f1802a02a431f80a481bb00547d78001131e05945f880f117c102a600a80a5016e10fc000816501ba38f405440dd814a005405b800101f902a600a800102ca38e45f940a581da0b940528015000202a406e8073002a030415981691afa186442f40dd80e61f143a0907b002a00047b48bea814b00540548faf014a0374039898f02ca30cc62380f184ea202a06ec165087e38f40b2843f14a21f2475980f100e603dc15a80dd00e6321c282848281ef03745f040f18126059421f807314a21f2475987c50f063cbc4c780151f5e03c4259854306ba3502078cd4501bb0b041b040a5815205940528073017f005434f8bea81530b940fa80a902ca005400080c11dae01cc1328bea815301cc0548c4b1b26110471c40a980e635e405f843f00e602a471e8bb4815302a428e880b0f8a1d0483d807317c2286c392825881530b940548ffb002902fe21f851d08b20e2c3e240a9887e38f4049406195021d043e2851d08b210442098060814b10fc71e4061802a00e454081911f4d005600a8132808337e40d74015881a0a6c0208093015203dc2f9806101ba0e0c01e892500e60a342a1801508b2208c1658abb02ca02fc0784015814a041c00a406180c2037609180f701ba06b448c80a908aa0e0c01e8925086201cc146854b0a86153423c810f0a1a2aec1df412381ee0582087c0a5002a1164083c7c50f923a5c3c18eb30b8a09ec5e640f781ee114c420809f00c2431c6464061814a01cc218803d01520ba400a85b900c2048c3e28d7311de003c3078d7c81ef03dc05480a500e6288c29082271ae903de0548073021e02c472781730a9635d409a8d72815301040398beb02da10d409380a9014a01cc00a82e501ba06b456a86ad020e433206ec0a51d5a00f403982e90a4203240a6901901ee037444f870f183105b609380a902c30b940398d73014a01cc00a90cf020f1fd46fc8106824f01040398beb024e28b404f807315761c72093c43108a201cc09380b11bd638fc150842b092e35cc0588e4f02e630c400a41278152043e0398d7300e6148400a8d7b087e38e2054d15d0082024c2188289015200f4492844f00e63cb42568abb16060a32054c10f00e602a46b980730a4201cc87f8431007a029400a83d711de3ca2087d0e90153024c020c10f01520102083cecd1881010602080a5005201e439f8df900e608b47668d7a8153113c1f88041005201e439f8df900e608b449e8d730152263c307810680830104087c0a5002a00a403c87410f8a1cfc6fa87471d4a01cc17485b902461434165800f021e03c43078d7b1576)) (q (ReplayFast.packedGroup 6 0x1d0c55f87890e7e0bec028842d1a42047c046820b09560684272846d02e9023672980d680a30bec00080a51dce1cfc2d0804780de022c64780d6804f09ac02381f9004e3ebc071827d128a01ca023c001004f0294135827b03f210bc83d87470e861e2455f8027023e00161928175105e0012013c0a503f200fc5a7801181c6102c06b4003800601d42d9808f006200442748e0d0116009c023826b0002031403c80a50e8e1cfc3a1804304f63a947598df91bea1cf402e805101f60a44295846f0dbe038c14b820b0a8e16fc42c8855093e061406a82f102b2169409b4051800600c4023826b00f2009c0008f530149011e01385b3002238340458003148e03ec3588047014a3b9c3a38ea500a22bec0714051800616cc0088e0d004e291c07d8047014a3b9c3a28e270e7e1ed46fc87470f56010c04586b1059e113c018820703b601c466886110ab6159c06b8bc907e6111c80e8c6b0dce10141d7819b00a2082c24f8149058a130c08f850d08da051407a40518912045c0fd84e902ae30f484881d1023e14343b9845d079d011e04586b1042209c409f80e2804f16cc0088e0d0116000c039907b0e8e1cfc7528eb30f1237e4013826b206e0a443cb80e2804f000c039907b0e7e16cc0088e0d0116064452380fb08c60a3c358820b16923efc2a3819d01c50046001803101ee03c42dc82fb0896004405280431dce0d343a3873f0e861d143c487ab1bf21cf455f8e271f8e08e45c1820b037a07340e780270116126425d819b0d6e03ec261805101c6011c03240518a8e09fc128800500ba090418f8dff06b1011e17482fb000600440528ee70e7e37e45c1844b069a010c7e38239041606f43a387890f561d0c55f81cd004e022c24c805109de073c3da85db00e215cc06b8c8f080a168c12f813a804f01cc07b80f1085a399c36690fd023e006c0668379032a0c9477a839d07421acc12b401185f6000c018820703b600e400880730002030410882cf01c6151c013808b04e212643a387890976014407d850d0c26395c16a8273050a20541288df7047e3ce411d402785f60044039821101c6151c00082cf000616cc2dc842d06a2047c795867102fa082c11f846d034a0684781906f04d227441c2852d13dd0046001907b038e1cfc6fc901d01ad000e2d980031c1a113c035808b08623efc796820b092e1c52001c0030b7201ac17d80a5002209ac13d80270116126435b808d00ca038c2a38047060a0e54519408d811603ec484815a804f0bec008826b08960294021827b14a60aec013808d04160574756811e811b06b410381db0b6612ac51a838503aa12546fd80151232037a013c2fb002200f42dc808f00e6032407781c7203201940f88254802310c401e80a501ee03c41588ed9063207f4039817306f237b43a681b10ed6058c7ea808b011a082a001c1db034e0a6417485b31c1a113c103806b0002022c21880731f7e3cb406b820b095e111c025904d1e62038c3a680110006009a0d3c29905d201ac00082fb00e6071c06b901d0e9a3cbc0d3875b0115069e174800100e616e406b82fb038e40743a98eb30e9a1e0c74b879701c63ab40d3811e853309ac7fd806a8523113c07d86df01f616cc30782d301ad09c6533808a833b108c210844f1bf2184406b8c6b04e206720acc04300e20564148904282b3410c209834c81eb16cc03883f304c603d44028f03047e0df4397831d02b20e82148c2bb0832052209fc547027d0a3e24f81910a3e1ac4884864d0fae000c6fa9130851b04940fc426f831e15da12ac29704aa2122077c08f0192023c80c80ef03e20fbc122884c84db0fbc36488fa833b012c2238df90f6a407463581bd057609ba030c19d033e0f440bc80610355096e36483ef051217e20d3c00100ca0fbc53f81a703160004047826d03e2246c25c88c6834f062c0d3825b064a23b2077c26d01dd0a2e32b8b8507e9056e0ad83d30bd50a2635986b702dd0846108800085031adc03e8ec50e8a106c71389a284ef285c216906f034a16bc2454149805e03440a48f050e5d0696255842a82f705ec27e87d907cd042e216803f0902069406d880914c2042a13ac97b05fa26a20a7c547029d09c6318853680831ef4020426d837e2f5a133c189045908ae115807c83bb3e6c198866507e9026e6fa88e10135040e263874d209903ce01e85ad056a040c12a829703b9036624f80f28187030c06c4041889a01020a5c2b3029502063198080822304441d3425d92ce237a127c12500c9091e179832082bf0f4c0af4103820616a2121c1ef0615083e12182c883db0ce416840d9940a03620ccc193093905d6017820e82bf066429140f3889a16da04dcdf91bea026c238815e81df07b40b240c7a0761d1c3a18789157e03cc4178b6d017b00c40774017818e01ac05e81fb002e082c12e81fb029a046408f8045834e096c0224017814a010c03881fb037e0f143a6874f0e7a09743b58759014a00b408c811f049e03440ba8a7d1e42091c20b8016817b09b4324891d017a09ac16085db023e069c0fd825b03160c941e888ed04ce23aa136c435041606fc2268ff904d60b041e88aae84cf3b7c1db83e884c300b4021827b0e71097672290051e11096e21a83310cbe199485140c7811601cc035809315222b5c052879b04d5005600a80c680ef) (ReplayFast.packedGroup 6 0x294105802d00860324226849f037e026c57e878106f201fc17b82f51f16150c129838912e1002e064826b0582002c2268047009200dc83181bd0e2e026201bc04904d60324867803700ce1fd402081648093002c02386d703f1011e13580c9008e433c01b80670fea03646624047819209ac160800b089a07e410590f5035201cc1e88bde8067127c2d0844d020604f400487712261002e135804700e6047c19283d103260324160844d00161e043c3848d1bf237d45f787951c2a1c344b4876f07460e745348049038a1abc187837f0f4a03c43ce400b80660c941e8819301920b042268361155e1e4c3c881bf038a070c3d38df90f7a0e8c1ce8e1502fe1abc187837f001601243d2824d04f21e72023c04b03f20004023404b84d600de00080c9219e1fd46fc8ecd0149004e0098f30802b1df40848646800b032401b80bb000a047c0528029002a09ac766874d0e82012c5f39061041630f4039404b806e0294002811f0096022c06b840b20b6038a036cead0115005601b80150097029c0258037014a00a405d810b09be031c105404b8192113401b80bb000a03c407b81f90116029408f85a1008600a40378073032241846f48be50e8e1cfc3a1820b037a1eac6fc873d060e31f41bc82c300961adc036406f819200dc0528029000a047c05d8071187a082c24f8be70e7e427c06b406d873e0e84088824b00b9012e6f88096806f03240628005023e01ec06b806d01c615740258143018200dc0ed844d05d2015c038809103f21684037854702e63fb41f082330fea1ed43de909f080a178c279892703c60bea048c0c50bb6001408f807b0182035c03680e30aba0acc2d6820f0ade217203dc0d7012207e40398005023e2bcc105818f00f6098c3a381bd1d4a399c05e409180e6076c002811f089a031403a8faf01c600c4756808b03222a0404887470e7e1d1417d87ab1bf237d43da877b0ede082c06d84b101ae012c2ae8c6b04c6066420282bb037a03ec24486190185031e0398fc501ad0316064826b0002001408f80f101ee01cc06281f91022034c2a18a811a42022a062cfaf01ae080c07140bb814a029c75680bb019207e477387471d4a02f6867808a81770324053842f007e00a4021844d05f6081c0ed8ead139a0fec04580bb08fa403457289dd00e60e147e040bb8052022c292820a814f001408f4091a0be1cfc3dd8df9089a024204bc5a11c1d025630e800e800b035c05380bb014a001403980390006044c22681db040e10bc017804b1f8a082c063873f1bf2025404b81bd057603144e68c5b201611e405e40c7805e039411540918a2612640e380910bbe40ca05ec0a70b5a0624226842f000a00bc0728075037608ac19280c70e8e1cfc3d58df91bea3a3c70a8095012e06f40ff82bb073a0de403f8aef01cd02ee05d805900060014072807302260464130826a8177029c02c8014814f07e40018113014e00bc2b040a7800a0394039808b085a029c08c80c6814f07e400280730006044c045842d0b42062462d85430fd50016064844d000a029c02181fb01ee03c405d808b1ca21d1c39f8ea51bf23b3463e826b05863d1c0fc904f1ca21d0c55f873d0e8e1eac0cb802f0d6e0c941d180cd019e04bc05e40cd87b2095c71a40bb8192029c02180cd04d638543a68741017503360ed82070192113400280a7008601c47a381f9019a1d1c39f8743069a3a946fc82bb19c206f406a8195041637cc06882fb0a52035c55f85a1085a0fcc84f849701be20ac1fb40df88da09240be40d5885a0472002c0c901c6001440781f8800b00bc0ca807d085e029c3a18abf0e8e1e2413f8004819b3b9c05340c98226000e001828c818b18ac31d83850b4d02ee0ca8d8c814f029405381250226029c7d780e30002049406b855d01ca0d0c19282b30b5a258c107856e814f029c0fc80a50b4200bc2b09101030e022a053c1f90006044a037c03100dd02360cd833e80df151c501807c808b088423d81ca804f024c089802700de01140fc80a7011a01ca053c0a715ae01aa053c0d70b420b344318141041602ec17d40159e8e0052046cff7061901be0138ff7004e022c089806b008a07e418680730b4201bc166814101ae0bec647873f14cd01160138113008a11ec06b4045804e02dc05386170029009e135802700d6023451182a700e60f44052827b05e21e4c3ac8ead023e053408c8a75008a082a046c08b0226009c0358051011a03f4039826b03f2044c052827b219e0f4480b408d83f209ac04380d7022a0bbc1054051804e01ac02880ff00e618fc2d682b50d323c240a6811904d6029413d82fb022622b414b916108521bbc44580fa80a3009c035863f004e01ac01e8051086e081c0ed85ad056a21e47a6808d08a22a2c15584ad09623874156408d84d6029413d80730a6222f449a829306da0f444b7405180022924023c11f064a03ca013c0270b72044c2d0820703b6014483d87471d4a3fb42a1804704ca022c5808234808f01cc83d873f00ea011c2168d2118b6053408c80cb057220da023c04705f50146013826b022601bc00080a51dce09ec3a3873f1c623a9415d8fed0a86014422881e121e2035c00c802100a6427c24b83fb07fa108c61582af0a160604281405184d600040528ee70e8e3a947f6854304f616840188ed10d5a))) (q (q (ReplayFast.packedGroup 6 0x1fe0058292809b0134023407d80160a5a038c0b5008d01b6058804680d302ac023405783d2011a02ac1d7008d014e04e80468093028402340458146011a01dc0af008d00b601687930f2a1e0c68740379422011a014c047205a02b2013c457008d005626080150e021bec38389b8802b005437f870513b500564da86f7136d002e0028047002a01cc0058047014e010405b80a5005205dc03e87451c4e009c17d80050b66291c70680fb09fa022a013c047014e010405b80a50052002c250802700e607040bb87ef00fa047c3a2803700d9009e01380048017002c1054027808e005605c8014803b08f40b684a101d900668638046802b009c005c0470132011c00584ab085a04e403f8055016e02945e580150076102c0494015808e002c255842d0272022416682e900ae451429c82b30b5a00741c28f4d002a11e44e6400b8026011400580190251002e023807f008a02dc0528041001601240b7806903e9012602380b7014a011403f80490082002c14486c907aa14dc13a4049808a1b240248053035627940bc4049808e0114286812908a20122029c047008a014c038853280a70114144912a8017002c10080530209002e111800b0401015602382e900ae01540a3800480cf135c0334055800a011c02a84ab027210b402ac01900aa0012044c089008d015602380550c221f440228e6b011a0bf40fe408d8486011a02ac0550c22001202ac2fb008e023c022812905d2015c05b80a5000a01cc045845305ae013c24c809705fe01ac0598cdf03ce05aa022c047008a027c00281250136006405b80a503f20bec03580730116126c24c80290119011602382e900ae027c002861305ae38042298097024a026c00c85310166352466f82e320d20c2402a81e701220a1c84283750db61cb44898f450afe038a01dc04700760112053c07f00d5027e02380eb0009026e023809983ae330c0024093808e024c0ec4055808e015404e8e48812f011c19d834703ca278a049c30d0435024602388f713c5023e02380a908f62a6c0ef4089815211ec0ef4045808a011a03fcff7008d01260f480ab05ae0122034c19300a700a4140401f808e017c0dd87cc8033011c03f806900a6017c2588005017e07a416b8c2b19be049400f817106f2206c0b98019016e02941fc842303a601ac014807d0e8e1eac03980fb04de07e203fc4b1085a01ee00280798272011a038c1e908a239fa034c0470bce0b5c00240678d3a388a02fc05f008d018e205809e80bf001487481251d7a008422b903d05710146035802900f21d14713808b20ea082a027c0fb0d620a3201ac0350e0a1bfc4ad404b8fa212c427f80f880931fa480a8a068073011c2298004800300e4000404388a2011a01cc0b7008d00d64a586f7129100c6525811f0062062c0394031808e02bc0a68073064a000c1138af706dd0096245842d0b5e0692011c1f702f607d2001c025014a008c0238005000611b433c80428047011c0028679000a07ec01885370dbe011c01a80230e361f42011c125008e02dc15c804d03f600e40018023090a017c0db825d02023e8403440358dbe1c843e84031800a011c02690a703f600e405b8aa903f6011c0028125016e000c01a86c90cba1ec436d8a0b02aa281c33c822f057206dc47288e30062054201ac1fb008e049405b80030046017c33c81fb045e0ae40db825d11c62394018c101040a2282011c047016e000c525802303760ae412e4023808e3c64011402583f602940238003016e00c451d8049006a02bc21a84db0112018c19780031496011c0fd83cd009a009414f8bd4804b048415180248063000c2408003008e02dc236806b031e00c402581f900fa10b43a387431d4a3acc3c48abf009e17043cb89411fda07cc093824702c1013e02380b704d5012e0928050804f114c16681ed1c16090c055802102cd008e02381b51dd1002e0c781930305001e0cb822c8007000c023800b0006009c0358047024a013c01c80b70002008c003819e8047008c0278047025606f408680b7009622f4135828d01c607a413e814f0415012e02380b704d6011c018905f0e8a1dec09581bd0605008e027804b00720fe41fe841f084601ac7d7804705e600e405b8001009a00c4033818d0046064482f87450ef60014170812b1f9e06f40e4806f104a356403484631fbd019e001907b0e8e1d14752877b004e150c02380b700020134170812b218e3f3c0de83c7104a01a4096806f00e206441f3806680e3041c78d819e80df1b7c03240678322082428980fb0dbe0bea027c10d0115012e0018047004e012c001810d004e049402380b7000201cc045828d009e03f4032806b206e03ea027c003008e02dc19d834b052a009c1a7834706760bcc01c90a5023604aa025c1eb0255012621a8a8c808f000c0494043811601ac02782fa80830a34002403b861a037201bce270eb500ce22881e920ba18d200bc0211f21004e0018125004d002e057804d1d6a009a002c0270007002c04580030226002c002808f002d00362dc82e903f612dc36483ef14fe1b62005c00500d6002c76c800d001607747fd82b100e6047c0a68119064a22da006c073001a002c01d84311ff900360d1820b006e03240fc8033001a11340098032806f002c01d84370d3e20fc15b850510a605cc0a5823f00e6) (ReplayFast.packedGroup 6 0x4c00d800b001e024c00a806700fa09ec0158072802b0074005800f002a02dc071400b8006002c03880728017002c00780230129003e005800f000a183c07d401d80220f4404940178036007a00ac00b00be0254035806d010e028400b80a7011e201405c84928023002c039805f0022001405f80fa8023001403980110179002e00d800b0de6004c364400b80361bcc010800b00da004c00a82250462007418080ab076a0eec051802680431bcc00a83ed003a0db403f8020802b006c00a801d04e6000404983d3004a02ac0dc88fb0d6a015c0c180ed005e1e645ec40258036024c1e9800100161bcc0368013045e06d406180390d6605e200ac02500de0052012c0150036017c84d4015802a0094005802100b2020c00240158036009400e86f3002a39ac00080370252100c01e843115423daa00ac01d0de60052012c01d0de6017c0128e6b002b00542ca8032804b006c005806d01560094014800b00e2024c1e9801d04e61e646c640298036002c036805f02d214440c14025800200744618402803b006c00586f3003a009402f807100da0014297890900520054735803100aa0272018c01b000a022c379804f00a100a600d800b004a0894045801b0016009402f86f3121214bc03680ab0d6a241a012c0210002031c012801d00ce029445a88b30e0622ba012c6f301190086005803b006d007600586f30062007410e8020803b006c0058031003a01c410b806d043e084c02a8081004a016c27188d6804b22a44528705114d007600d800b0062011404986f3004a00dc299803b0862007413d8034804b002c018804900a61bcc002802500b210c403c85b3051613fc014858d00c5009600d81bd000600ec082803f004a248402140318de600c40238e6b013a001201bc00b00b200da023c03100be1bcc00280470dce0a2c2188079015a02ec11b868505b1011e04780ae8073006c37981b50d6a030a01bc00b00e20172018c6f3000a027c01b858d012d009e3798091120a243437b890e80430dc45e0401d806217ea005c00b000a009c01080a88017002c7278089003602ac00e800b0d6a211c2e58844803b004c00d805700161bcc0bc8e4f0306006c0ca82890d92211a005c01b001605cc00e8039030636343a38eb31e22024a01cc065024a000400e804d02e6024c1e9803905761e3435a809307a6011c0b482190a221b440af870b0f5a209a01cc01b003a00040dd81b900aa00e40344065803600740008065013206e40dd8055011e01a200bc0170151019635a801b0de60244106401d803605cc04986f30026021405886c901220f4c03d805f010e007403b86b5106620c44d88229138a144403281af2026043a03bc01b00261b24000817900ee0774144899480f7006c00986f3001901be00d84e6809b006c02f81ba806700cc2a887050dfe2762019c55113661bdc4d8400982620022018c5071cd6027200dc04d0062006c02c80670002029441b803100260222018c01b0066393c00080310a95019e0338072806710b42a584cd00f5006e02f80b3000a00cc17d81db00d6006c037820a817b01c4011404d80ba01c4005c04d0015017600180728057000c0fd8001014a14c445e88b0801300ac1e882f10f261e543ac873d00ba00242a5846d1105026e02c80438006080200cc05f008620d400c884280b3016404d40a580b2053203fc05900fd01f602c807c80e301c4052403b80760292026c04d0149003605e800c8053109401440b9813217b205bc2830125006e50b801a800f12dc00340b583f6099a03bc00100ed028e04780a28157000412c40818002232a033c001044d019608a809280c702643034037813200da030c00103e5015e0008134808f0004099403f8002048a019c001023d009602f80571989006e2168099015606842558277004a069400d80e107fe13942d780668047029402680a8803302e405a400b81520012000c0d701260004039800b0022000a005c013000a023c00583ab00c9002e0058013000201cc75683d1003205cc0064019800201cc00583d11d5a001400c8237015a004c0018059004618ac040822f0019008e01f815320ca152a006c0c100c1002e005800100e6000c031800500163ab4009821503060004039800300b2026c01180650019008e0058ead002608540c1800100e6000c02c809b0152023c2d98021055202bc1d58033037a008a005c093000201cc001827b002602dc0028047001502de00080730876000a005c00b01f5000675680b700d60004062843b0149031602080050b7200fc02f8065018a150c045805f20f61d1471380fb05f627f41fe40c784f6024a062d07b0e8e3a9414485c48017002c307809e806b00d4262404787b63b9a00bc017008d01be1d480468097012c023400b801601ba04ac00b012900ce01980468187002c136406580160192030c00b00c10306005825a817f002c127400f8016003a05ec00b048902ee1a0804681730ee402340b79e16011a05ac00b1e6902ce51180468163406c02340af808e002c44040ad83de011a055d0e1008d020e041804681533ad40234087810e011a053cf0f008d028e0058eda81430b8c023409f8fa2011a04ec7f7008d026e00580ca8133114c0234097801603a2049c00b04d50246005861e811f0b84023408d80160fba044c00b0571)) (q (ReplayFast.packedGroup 2 0x6c00e80930082002c02f80130862003c00880031f7e01e4117804b001a183c13d800905e201842a3802c801f0044001800b00be019a003c00b00be017400d80750016017c00080590032041400380170366019c00740198016017c033801b000202d4005805f00ea016400ac0170366003e00e80190017) (ReplayFast.packedGroup 0 0x1b0002002c02f80070022003c00181830136064c00a4003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29791 : (runProg 6 (evenMask 217) (s29791,get4 s29791 0) p29791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h8 h18 h22 h30 h36 h38 h44 h56 h82 h85 h94 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s29791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z787,Z6015,Z787,Z787⟩,⟨(R u36 Z1773 36),(R Z7013 u104 104),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2855⟩,⟨⟨Z287,(R Z4858 u8 8),Z287,Z287⟩,⟨Z1006,Z6278,Z1006,Z1006⟩,⟨(R u98 Z2161 98),(R (R Z7195 u44 44) u108 108),(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R Z3077 u44 44)⟩,⟨⟨Z501,Z5171,Z501,Z501⟩,⟨Z1244,(R Z6622 u104 104),Z1244,Z1244⟩,⟨Z2429,(R Z7426 u104 104),Z2429,Z2429⟩,Z3276⟩,⟨⟨Z678,(R (R Z5504 u22 22) u56 56),Z678,Z678⟩,⟨(R u85 Z1487 85),(R (R (R Z6849 u44 44) u99 99) u108 108),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2662,(R Z7783 u99 99),Z2662,Z2662⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z815,(R Z6070 u104 104),Z815,Z815⟩,⟨(R u101 Z1891 101),Z7056,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2910 u104 104)⟩,⟨⟨Z334,(R Z4906 u22 22),Z334,Z334⟩,⟨(R u85 Z1072 85),(R Z6462 u104 104),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z2291 37),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z550 91),(R Z5219 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u18 Z1321 18),(R (R Z6642 u44 44) u108 108),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2455,(R Z7466 u104 104),Z2455,Z2455⟩,Z3310⟩,⟨⟨Z701,(R Z5703 u56 56),Z701,Z701⟩,⟨(R u30 (R Z1525 u22 22) 30),(R (R Z6866 u44 44) u108 108),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R u37 Z2703 37),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3577⟩⟩,⟨⟨⟨Z88,(R Z4755 u8 8),Z88,Z88⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z6142 u44 44) u108 108),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u37 Z1962 37),(R (R (R Z7138 u44 44) u99 99) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2942 121)⟩,⟨⟨Z396,(R Z5053 u56 56),Z396,Z396⟩,⟨Z1158,(R Z6579 u99 99),Z1158,Z1158⟩,⟨(R Z2353 u38 38),(R Z7298 u99 99),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3198⟩,⟨⟨Z596,Z5351,Z596,Z596⟩,⟨(R u91 Z1384 91),Z6676,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2537 u97 97),(R (R (R Z7653 u44 44) u99 99) u108 108),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3373⟩,⟨⟨Z728,(R Z5843 u56 56),Z728,Z728⟩,⟨(R u91 Z1592 91),Z6905,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7817 u104 104),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3670⟩⟩,⟨⟨⟨Z184,(R (R Z4810 u8 8) u22 22),Z184,Z184⟩,⟨(R u91 Z964 91),(R (R Z6206 u44 44) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2086,(R (R Z7154 u44 44) u108 108),Z2086,Z2086⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z450 65),(R Z5090 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1190 85),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2378,(R Z7369 u99 99),Z2378,Z2378⟩,Z3246⟩,⟨⟨Z643,(R Z5436 u22 22),Z643,Z643⟩,⟨(R u27 Z1402 27),(R (R Z6757 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2618,Z7678,Z2618,Z2618⟩,Z3432⟩,⟨⟨Z759,Z5962,Z759,Z759⟩,⟨Z1649,(R Z6973 u99 99),Z1649,Z1649⟩,⟨Z2824,Z7833,Z2824,Z2824⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z799 u8 8),Z6026,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u36 Z1825 36),(R (R Z7017 u44 44) u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2886⟩,⟨⟨(R Z296 u69 69),(R Z4882 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1025,(R Z6313 u99 99),Z1025,Z1025⟩,⟨Z2170,(R Z7230 u104 104),Z2170,Z2170⟩,(R Z3099 u108 108)⟩,⟨⟨Z509,Z5177,Z509,Z509⟩,⟨Z1251,(R Z6626 u104 104),Z1251,Z1251⟩,⟨Z2433,(R (R Z7453 u99 99) u104 104),Z2433,Z2433⟩,(R Z3286 u56 56)⟩,⟨⟨Z682,Z5591,Z682,Z682⟩,⟨(R u30 Z1501 30),(R Z6854 u99 99),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2675,(R Z7787 u99 99),Z2675,Z2675⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4035 u8 8) u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z819,(R (R Z6076 u44 44) u108 108),Z819,Z819⟩,⟨(R u101 Z1901 101),Z7064,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z349 u69 69),Z4919,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6470,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z2310 101),(R Z7269 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z558 91),(R Z5294 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u18 Z1327 18),(R (R Z6648 u44 44) u108 108),(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨Z2465,(R (R Z7470 u44 44) u108 108),Z2465,Z2465⟩,Z3314⟩,⟨⟨Z708,Z5736,Z708,Z708⟩,⟨(R u27 Z1560 27),Z6874,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2732 101),(R Z7805 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4768 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z892 18),Z6154,(R u18 Z892 18),(R u18 Z892 18)⟩,⟨(R u37 Z1972 37),(R Z7142 u99 99),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2946⟩,⟨⟨(R Z404 u104 104),Z5065,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1175 85),(R Z6586 u99 99),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2358,Z7303,Z2358,Z2358⟩,(R Z3208 u94 94)⟩,⟨⟨Z608,Z5371,Z608,Z608⟩,⟨(R u91 Z1389 91),(R Z6722 u99 99),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u18 Z2559 18),(R Z7662 u104 104),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3380⟩,⟨⟨Z735,Z5850,Z735,Z735⟩,⟨Z1606,Z6911,Z1606,Z1606⟩,⟨Z2792,(R (R Z7821 u44 44) u108 108),Z2792,Z2792⟩,Z3694⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4827 u8 8),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z973 91),Z6218,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2106 121),Z7159,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z471,(R Z5100 u22 22),Z471,Z471⟩,⟨Z1201,(R Z6608 u104 104),Z1201,Z1201⟩,⟨Z2382,(R Z7373 u104 104),Z2382,Z2382⟩,Z3258⟩,⟨⟨(R Z665 u69 69),(R Z5443 u22 22),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1423 91),(R Z6771 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2641 u99 99),(R (R Z7771 u99 99) u104 104),(R Z2641 u99 99),(R Z2641 u99 99)⟩,Z3441⟩,⟨⟨Z765,(R Z5994 u99 99),Z765,Z765⟩,⟨(R Z1653 u94 94),(R (R Z7001 u99 99) u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R Z2831 u56 56),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z804,Z6035,Z804,Z804⟩,⟨(R u37 Z1879 37),(R (R Z7021 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2892⟩,⟨⟨Z317,(R (R Z4890 u8 8) u56 56),Z317,Z317⟩,⟨Z1035,(R Z6319 u104 104),Z1035,Z1035⟩,⟨(R Z2219 u108 108),(R (R Z7257 u99 99) u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u27 Z518 27),Z5191,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6630 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2438,(R Z7458 u99 99),Z2438,Z2438⟩,Z3294⟩,⟨⟨Z686,(R Z5634 u56 56),Z686,Z686⟩,⟨(R u30 Z1507 30),(R Z6858 u104 104),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2686,(R Z7792 u99 99),Z2686,Z2686⟩,Z3545⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4713 u56 56),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z823,Z6086,Z823,Z823⟩,⟨(R u101 (R u98 Z1938 98) 101),Z7076,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R u121 Z2934 121)⟩,⟨⟨Z381,Z4945,Z381,Z381⟩,⟨(R u85 Z1124 85),(R (R Z6570 u99 99) u104 104),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z2317 101),(R (R Z7273 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3172⟩,⟨⟨Z576,(R Z5315 u22 22),Z576,Z576⟩,⟨(R (R Z1358 u82 82) u94 94),(R (R Z6652 u44 44) u108 108),(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7474,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3319⟩,⟨⟨(R Z718 u94 94),(R Z5748 u56 56),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1571 27),Z6881,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2740 101),(R Z7809 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4784 u8 8) u22 22),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u18 Z906 18) u22 22),Z6172,(R (R u18 Z906 18) u22 22),(R (R u18 Z906 18) u22 22)⟩,⟨(R u101 Z1999 101),(R Z7146 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u1 Z411 1),Z5072,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1180,(R Z6594 u99 99),Z1180,Z1180⟩,⟨Z2366,Z7339,Z2366,Z2366⟩,Z3219⟩,⟨⟨(R Z615 u108 108),Z5402,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1393 91),(R Z6740 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2578,(R (R Z7668 u44 44) u108 108),Z2578,Z2578⟩,Z3386⟩,⟨⟨Z747,(R Z5857 u56 56),Z747,Z747⟩,⟨(R u30 Z1620 30),(R Z6924 u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2801,(R (R Z7825 u44 44) u108 108),Z2801,Z2801⟩,Z3713⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4836 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z985,(R Z6258 u99 99),Z985,Z985⟩,⟨(R (R Z2138 u34 34) u44 44),Z7176,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z481,Z5122,Z481,Z481⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R Z6612 u104 104),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨Z2392,(R (R Z7377 u44 44) u108 108),Z2392,Z2392⟩,Z3263⟩,⟨⟨(R Z670 u69 69),(R (R Z5460 u22 22) u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1427 91),(R Z6784 u99 99),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2646 u99 99),(R (R Z7775 u99 99) u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3449⟩,⟨⟨Z772,(R (R Z6001 u44 44) u108 108),Z772,Z772⟩,⟨(R Z1658 u94 94),(R Z7005 u99 99),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2837,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z809,Z6056,Z809,Z809⟩,⟨(R u37 Z1883 37),(R Z7044 u99 99),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2900⟩,⟨⟨(R Z324 u8 8),(R (R Z4899 u8 8) u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1040,(R (R Z6324 u44 44) u108 108),Z1040,Z1040⟩,⟨(R u37 Z2278 37),(R Z7261 u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z541 91),(R Z5209 u22 22),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6635 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2445,(R Z7462 u104 104),Z2445,Z2445⟩,Z3303⟩,⟨⟨(R u30 Z690 30),Z5656,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1516 30),(R Z6862 u104 104),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2696 u100 100),(R (R (R Z7797 u44 44) u104 104) u108 108),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3551⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4738 u8 8),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z827,(R Z6134 u99 99),Z827,Z827⟩,⟨Z1958,Z7113,Z1958,Z1958⟩,(R u121 Z2938 121)⟩,⟨⟨Z387,(R Z4959 u22 22),Z387,Z387⟩,⟨(R (R Z1147 u82 82) u94 94),(R (R (R Z6575 u44 44) u99 99) u108 108),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨Z2332,(R (R Z7277 u44 44) u108 108),Z2332,Z2332⟩,Z3187⟩,⟨⟨(R Z589 u44 44),Z5340,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1380 91),Z6666,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2488,Z7478,Z2488,Z2488⟩,Z3351⟩,⟨⟨(R Z722 u94 94),Z5752,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1585 91),(R (R Z6894 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2753,(R Z7813 u104 104),Z2753,Z2753⟩,Z3661⟩⟩,⟨⟨⟨Z141,(R Z4798 u8 8),Z141,Z141⟩,⟨(R u27 Z945 27),(R Z6198 u99 99),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z7150 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u65 Z434 65),Z5081,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1186 85),(R Z6600 u99 99),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2371,(R Z7365 u99 99),Z2371,Z2371⟩,Z3236⟩,⟨⟨Z630,Z5415,Z630,Z630⟩,⟨(R u27 Z1397 27),Z6748,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2589 u82 82),(R (R Z7672 u44 44) u108 108),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3413⟩,⟨⟨Z753,(R Z5871 u56 56),Z753,Z753⟩,⟨Z1631,(R Z6937 u99 99),Z1631,Z1631⟩,⟨Z2805,(R (R Z7829 u44 44) u108 108),Z2805,Z2805⟩,Z3743⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z4847 u8 8),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u18 Z1000 18),(R (R Z6266 u44 44) u108 108),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u98 Z2148 98),Z7182,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R Z3073 u44 44)⟩,⟨⟨Z489,(R Z5144 u56 56),Z489,Z489⟩,⟨Z1238,(R Z6618 u104 104),Z1238,Z1238⟩,⟨Z2403,(R (R Z7381 u44 44) u108 108),Z2403,Z2403⟩,Z3268⟩,⟨⟨(R u30 Z674 30),(R (R Z5490 u22 22) u56 56),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨Z1447,(R Z6821 u104 104),Z1447,Z1447⟩,⟨(R u36 Z2655 36),(R (R (R Z7779 u44 44) u99 99) u108 108),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3471⟩,⟨⟨Z776,Z6006,Z776,Z776⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R (R Z7009 u44 44) u104 104) u108 108),(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100)⟩,Z2843,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3820,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z793,Z6016,Z793,Z793⟩,⟨Z1782,(R Z7014 u104 104),Z1782,Z1782⟩,Z2856⟩,⟨⟨Z288,(R (R Z4872 u8 8) u56 56),Z288,Z288⟩,⟨Z1008,Z6280,Z1008,Z1008⟩,⟨Z2162,Z7196,Z2162,Z2162⟩,Z3089⟩,⟨⟨Z506,Z5173,Z506,Z506⟩,⟨Z1247,(R Z6623 u104 104),Z1247,Z1247⟩,⟨Z2430,(R (R Z7427 u44 44) u108 108),Z2430,Z2430⟩,Z3277⟩,⟨⟨(R u30 Z679 30),(R (R Z5505 u22 22) u56 56),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u85 Z1488 85),(R Z6850 u99 99),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u36 Z2663 36),(R Z7784 u99 99),(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z816,(R Z6071 u104 104),Z816,Z816⟩,⟨(R u101 Z1892 101),(R Z7059 u99 99),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2911 u104 104)⟩,⟨⟨Z335,Z4908,Z335,Z335⟩,⟨(R u85 Z1073 85),(R Z6464 u104 104),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2299,(R Z7266 u104 104),Z2299,Z2299⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z554 91),(R Z5243 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u18 Z1322 18),(R (R Z6644 u44 44) u108 108),(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨(R Z2458 u44 44),(R Z7467 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3311⟩,⟨⟨Z702,Z5730,Z702,Z702⟩,⟨(R u30 (R Z1526 u22 22) 30),(R (R Z6867 u44 44) u108 108),(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨(R u37 Z2706 37),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4757 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z6144 u44 44) u108 108),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 Z1969 37),(R Z7139 u99 99),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z401 u104 104),Z5060,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1167,(R Z6580 u99 99),Z1167,Z1167⟩,⟨(R Z2354 u38 38),(R Z7299 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3201⟩,⟨⟨Z602,Z5352,Z602,Z602⟩,⟨(R u91 Z1385 91),Z6682,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2541,(R Z7654 u99 99),Z2541,Z2541⟩,Z3375⟩,⟨⟨Z729,(R Z5847 u56 56),Z729,Z729⟩,⟨(R u91 Z1596 91),(R Z6908 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7818 u44 44) u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3689⟩⟩,⟨⟨⟨Z188,(R Z4815 u8 8),Z188,Z188⟩,⟨(R u91 Z967 91),(R (R Z6208 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2093 121),(R (R Z7155 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2981 121)⟩,⟨⟨Z455,(R Z5091 u22 22),Z455,Z455⟩,⟨Z1193,(R Z6605 u104 104),Z1193,Z1193⟩,⟨Z2379,(R (R (R Z7370 u44 44) u104 104) u108 108),Z2379,Z2379⟩,Z3247⟩,⟨⟨Z647,(R Z5438 u22 22),Z647,Z647⟩,⟨(R u27 Z1404 27),Z6758,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2619,Z7683,Z2619,Z2619⟩,Z3433⟩,⟨⟨Z760,Z5966,Z760,Z760⟩,⟨Z1650,(R (R Z6975 u44 44) u108 108),Z1650,Z1650⟩,⟨(R Z2827 u56 56),Z7836,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3835,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z801 u8 8),Z6030,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u36 Z1828 36),(R (R Z7018 u44 44) u108 108),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2887⟩,⟨⟨(R Z297 u69 69),(R Z4884 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1032,(R Z6316 u99 99),Z1032,Z1032⟩,⟨Z2181,(R (R Z7231 u44 44) u108 108),Z2181,Z2181⟩,Z3100⟩,⟨⟨Z510,(R Z5179 u56 56),Z510,Z510⟩,⟨Z1252,(R Z6627 u104 104),Z1252,Z1252⟩,⟨Z2434,(R (R (R Z7454 u44 44) u99 99) u108 108),Z2434,Z2434⟩,(R Z3288 u56 56)⟩,⟨⟨(R u30 Z683 30),(R Z5594 u56 56),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1503 30),(R Z6855 u99 99),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2677,(R Z7788 u99 99),Z2677,Z2677⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4107 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z820,Z6078,Z820,Z820⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z7073 u99 99),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z350 u69 69),(R Z4922 u22 22),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6472,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z2311 101),(R Z7270 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3155⟩,⟨⟨Z560,(R Z5308 u56 56),Z560,Z560⟩,⟨(R (R Z1354 u82 82) u94 94),(R (R Z6649 u44 44) u108 108),(R (R Z1354 u82 82) u94 94),(R (R Z1354 u82 82) u94 94)⟩,⟨Z2471,(R (R Z7471 u44 44) u108 108),Z2471,Z2471⟩,Z3315⟩,⟨⟨Z710,Z5737,Z710,Z710⟩,⟨(R u27 Z1564 27),Z6878,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2734 101),(R Z7806 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4769 u8 8) u22 22),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u18 Z898 18),Z6158,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u37 Z1973 37),(R Z7143 u99 99),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z405 u104 104),Z5066,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 Z1176 85),(R Z6588 u99 99),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2361,(R Z7334 u99 99),Z2361,Z2361⟩,(R Z3209 u94 94)⟩,⟨⟨Z612,Z5372,Z612,Z612⟩,⟨(R u91 Z1390 91),(R Z6723 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2568,(R Z7663 u104 104),Z2568,Z2568⟩,Z3382⟩,⟨⟨Z739,Z5851,Z739,Z739⟩,⟨(R u30 Z1608 30),Z6913,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2794,(R (R Z7822 u44 44) u108 108),Z2794,Z2794⟩,Z3696⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z4830 u8 8),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u91 Z977 91),Z6226,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z2112 u97 97),Z7162,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z472,Z5102,Z472,Z472⟩,⟨Z1206,(R Z6609 u104 104),Z1206,Z1206⟩,⟨Z2386,(R Z7374 u104 104),Z2386,Z2386⟩,Z3259⟩,⟨⟨(R Z666 u69 69),(R (R Z5450 u22 22) u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1424 91),(R (R Z6772 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2642,(R (R Z7772 u99 99) u104 104),Z2642,Z2642⟩,Z3443⟩,⟨⟨Z768,(R Z5996 u99 99),Z768,Z768⟩,⟨(R Z1654 u94 94),(R (R (R Z7002 u44 44) u99 99) u108 108),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2833,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z805,Z6038,Z805,Z805⟩,⟨(R u37 Z1880 37),Z7027,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2894⟩,⟨⟨(R Z321 u8 8),(R (R Z4894 u8 8) u56 56),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1036 u82 82),(R Z6320 u104 104),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R (R Z7258 u44 44) u99 99) u108 108),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u27 Z522 27),Z5192,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6631 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2439,(R Z7459 u99 99),Z2439,Z2439⟩,Z3297⟩,⟨⟨(R u30 Z687 30),Z5636,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1510 30),(R Z6859 u104 104),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2688,(R Z7794 u99 99),Z2688,Z2688⟩,Z3546⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4715 u56 56),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z824,Z6094,Z824,Z824⟩,⟨(R u101 Z1939 101),(R Z7109 u99 99),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z382,Z4949,Z382,Z382⟩,⟨(R u85 Z1125 85),(R (R Z6572 u99 99) u104 104),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z2320 101),(R (R Z7274 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u30 Z3173 30)⟩,⟨⟨Z579,(R Z5316 u22 22),Z579,Z579⟩,⟨(R u27 Z1377 27),Z6654,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2485 u104 104),Z7475,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3321⟩,⟨⟨Z719,(R Z5749 u56 56),Z719,Z719⟩,⟨(R u27 Z1572 27),Z6889,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7810 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4788 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u18 Z908 18) u22 22),Z6186,(R (R u18 Z908 18) u22 22),(R (R u18 Z908 18) u22 22)⟩,⟨(R u101 Z2000 101),(R Z7147 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u1 Z415 1),Z5075,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1182,(R Z6596 u99 99),Z1182,Z1182⟩,⟨Z2367,(R (R Z7362 u99 99) u104 104),Z2367,Z2367⟩,Z3221⟩,⟨⟨(R Z616 u108 108),(R Z5404 u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1394,(R (R Z6741 u44 44) u108 108),Z1394,Z1394⟩,⟨(R u98 Z2579 98),(R (R Z7669 u44 44) u108 108),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3388⟩,⟨⟨Z749,(R Z5863 u56 56),Z749,Z749⟩,⟨(R u30 Z1621 30),(R (R Z6925 u44 44) u108 108),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2802,(R (R Z7826 u44 44) u108 108),Z2802,Z2802⟩,Z3719⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4837 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z989,(R Z6260 u99 99),Z989,Z989⟩,⟨(R (R Z2139 u34 34) u44 44),(R Z7179 u99 99),(R (R Z2139 u34 34) u44 44),(R (R Z2139 u34 34) u44 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z482,(R Z5123 u56 56),Z482,Z482⟩,⟨Z1232,(R Z6614 u104 104),Z1232,Z1232⟩,⟨Z2394,(R (R Z7378 u44 44) u108 108),Z2394,Z2394⟩,Z3264⟩,⟨⟨Z671,(R Z5462 u22 22),Z671,Z671⟩,⟨(R u91 Z1428 91),(R Z6785 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2647,(R (R (R Z7776 u44 44) u99 99) u108 108),Z2647,Z2647⟩,Z3463⟩,⟨⟨Z773,(R (R Z6002 u44 44) u108 108),Z773,Z773⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7006 u99 99),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2839,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z810,(R Z6065 u99 99),Z810,Z810⟩,⟨(R u37 Z1885 37),(R Z7045 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2903⟩,⟨⟨Z326,(R (R Z4900 u8 8) u56 56),Z326,Z326⟩,⟨(R Z1041 u82 82),Z6325,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 Z2281 37),(R Z7262 u99 99),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z544 91),(R Z5211 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6636 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2449,(R Z7463 u104 104),Z2449,Z2449⟩,Z3304⟩,⟨⟨(R u30 Z691 30),(R Z5659 u56 56),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1519 30),(R (R Z6863 u44 44) u108 108),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2698 u100 100),(R (R (R Z7798 u44 44) u104 104) u108 108),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4744 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z828,(R Z6136 u99 99),Z828,Z828⟩,⟨(R u37 Z1959 37),Z7114,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z390,(R (R Z4962 u22 22) u56 56),Z390,Z390⟩,⟨Z1148,(R (R (R Z6576 u44 44) u99 99) u108 108),Z1148,Z1148⟩,⟨Z2341,Z7278,Z2341,Z2341⟩,Z3192⟩,⟨⟨(R Z590 u44 44),Z5341,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1381 91),Z6670,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2490 57),Z7482,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3352⟩,⟨⟨(R Z723 u94 94),(R Z5813 u56 56),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1586 91),Z6897,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2758,(R Z7814 u104 104),Z2758,Z2758⟩,Z3663⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4800 u8 8) u22 22),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u27 Z947 27),(R Z6199 u99 99),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z2064,(R Z7151 u104 104),Z2064,Z2064⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z437 65),(R Z5084 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1187 85),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2374,(R Z7366 u99 99),Z2374,Z2374⟩,Z3239⟩,⟨⟨Z639,Z5417,Z639,Z639⟩,⟨(R u27 Z1398 27),Z6749,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2594,Z7673,Z2594,Z2594⟩,Z3415⟩,⟨⟨Z754,Z5872,Z754,Z754⟩,⟨Z1640,(R Z6938 u104 104),Z1640,Z1640⟩,⟨Z2806,(R (R Z7830 u44 44) u108 108),Z2806,Z2806⟩,Z3745⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R Z4854 u8 8),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u18 Z1001 18),(R (R Z6268 u44 44) u108 108),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z2150,Z7186,Z2150,Z2150⟩,Z3074⟩,⟨⟨Z495,Z5146,Z495,Z495⟩,⟨Z1239,(R Z6619 u104 104),Z1239,Z1239⟩,⟨Z2406,(R (R Z7382 u44 44) u108 108),Z2406,Z2406⟩,Z3270⟩,⟨⟨Z675,(R Z5492 u22 22),Z675,Z675⟩,⟨(R u30 Z1450 30),(R (R Z6822 u44 44) u108 108),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2656,(R (R (R Z7780 u44 44) u99 99) u108 108),Z2656,Z2656⟩,Z3472⟩,⟨⟨Z777,Z6010,Z777,Z777⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),(R Z7010 u104 104),(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,Z2850,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z796,Z6018,Z796,Z796⟩,⟨Z1791,(R Z7015 u104 104),Z1791,Z1791⟩,Z2857⟩,⟨⟨Z293,(R Z4876 u8 8),Z293,Z293⟩,⟨Z1021,Z6286,Z1021,Z1021⟩,⟨(R u98 Z2163 98),Z7199,(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z3093⟩,⟨⟨Z507,(R Z5174 u56 56),Z507,Z507⟩,⟨Z1249,(R Z6624 u104 104),Z1249,Z1249⟩,⟨Z2431,Z7431,Z2431,Z2431⟩,Z3280⟩,⟨⟨Z680,(R Z5507 u22 22),Z680,Z680⟩,⟨(R u85 Z1493 85),(R Z6851 u99 99),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u36 Z2667 36),(R Z7785 u99 99),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3491⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3888,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z817,(R (R Z6073 u44 44) u108 108),Z817,Z817⟩,⟨(R u101 Z1895 101),(R Z7060 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z347 u69 69),Z4910,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1079 85),(R (R Z6466 u44 44) u108 108),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z2304 101),(R Z7267 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z555 91),(R Z5254 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u30 (R u18 Z1324 18) 30),(R (R Z6645 u44 44) u108 108),(R u30 (R u18 Z1324 18) 30),(R u30 (R u18 Z1324 18) 30)⟩,⟨(R Z2460 u44 44),(R (R Z7468 u44 44) u108 108),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3312⟩,⟨⟨Z704,(R Z5734 u56 56),Z704,Z704⟩,⟨(R u27 Z1558 27),(R (R Z6868 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2708 37),(R Z7803 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4764 u8 8) u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z6146,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 Z1970 37),(R Z7140 u99 99),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z402 u104 104),Z5061,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1170 u21 21),(R Z6582 u99 99),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2355 u38 38),(R (R Z7300 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3206 u94 94)⟩,⟨⟨Z603,Z5361,Z603,Z603⟩,⟨(R u91 Z1387 91),Z6693,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u18 Z2548 18),(R Z7656 u99 99),(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3376⟩,⟨⟨Z732,(R Z5848 u56 56),Z732,Z732⟩,⟨(R u91 Z1597 91),(R Z6909 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z7819 u44 44) u108 108),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3690⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4819 u8 8),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u91 Z970 91),Z6210,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u121 Z2096 121),(R (R Z7156 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2982 121)⟩,⟨⟨Z459,(R Z5095 u22 22),Z459,Z459⟩,⟨Z1194,(R Z6606 u104 104),Z1194,Z1194⟩,⟨Z2380,(R Z7371 u104 104),Z2380,Z2380⟩,Z3251⟩,⟨⟨Z656,(R (R Z5439 u22 22) u56 56),Z656,Z656⟩,⟨(R u91 Z1421 91),Z6760,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2621,(R (R (R (R Z7769 u44 44) u99 99) u104 104) u108 108),Z2621,Z2621⟩,Z3434⟩,⟨⟨Z761,Z5968,Z761,Z761⟩,⟨Z1651,Z6977,Z1651,Z1651⟩,⟨(R Z2829 u56 56),Z7837,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3840,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z802 u8 8),Z6032,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u36 Z1837 36),(R (R Z7019 u44 44) u108 108),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2889⟩,⟨⟨(R Z298 u69 69),(R (R Z4885 u8 8) u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1033,(R Z6317 u104 104),Z1033,Z1033⟩,⟨(R Z2193 u44 44),Z7233,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R Z3101 u108 108)⟩,⟨⟨Z511,(R Z5188 u56 56),Z511,Z511⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6628 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2435,(R Z7455 u99 99),Z2435,Z2435⟩,Z3291⟩,⟨⟨Z684,Z5601,Z684,Z684⟩,⟨(R u30 Z1504 30),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2678,(R Z7789 u99 99),Z2678,Z2678⟩,Z3539⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4195 u22 22),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z821,Z6082,Z821,Z821⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z7074 u104 104),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z352 u69 69),(R Z4937 u22 22),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6474,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z2313 101),(R Z7271 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3158⟩,⟨⟨Z565,(R Z5309 u56 56),Z565,Z565⟩,⟨(R (R Z1355 u82 82) u94 94),(R (R Z6650 u44 44) u108 108),(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2477,(R (R Z7472 u44 44) u108 108),Z2477,Z2477⟩,Z3316⟩,⟨⟨Z712,Z5745,Z712,Z712⟩,⟨(R u27 Z1566 27),Z6879,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7807 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4773 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u18 Z904 18) u22 22),Z6166,(R (R u18 Z904 18) u22 22),(R (R u18 Z904 18) u22 22)⟩,⟨(R u37 Z1974 37),(R Z7144 u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2949 57)⟩,⟨⟨Z406,(R Z5069 u56 56),Z406,Z406⟩,⟨(R u85 Z1177 85),(R Z6590 u99 99),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2362,(R Z7335 u104 104),Z2362,Z2362⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z613 u108 108),(R Z5399 u56 56),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1391 91),(R (R Z6724 u44 44) u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u98 Z2570 98),(R Z7664 u104 104),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3384⟩,⟨⟨Z742,Z5852,Z742,Z742⟩,⟨(R u30 Z1617 30),Z6920,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2797,(R (R Z7823 u44 44) u108 108),Z2797,Z2797⟩,Z3706⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z4833 u8 8),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u91 Z980 91),Z6246,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2117,Z7165,Z2117,Z2117⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z475,Z5116,Z475,Z475⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z6610 u104 104),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨Z2388,(R Z7375 u104 104),Z2388,Z2388⟩,Z3260⟩,⟨⟨(R Z668 u69 69),(R Z5452 u22 22),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1425 91),Z6775,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2644 u99 99),(R (R Z7773 u99 99) u104 104),(R Z2644 u99 99),(R Z2644 u99 99)⟩,Z3445⟩,⟨⟨Z770,(R Z5998 u104 104),Z770,Z770⟩,⟨(R Z1655 u94 94),(R Z7003 u99 99),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2834,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z806,Z6040,Z806,Z806⟩,⟨(R u37 Z1881 37),Z7037,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2896⟩,⟨⟨(R Z322 u8 8),(R Z4896 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1037 u82 82),(R (R Z6321 u44 44) u108 108),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R (R Z2221 u99 99) u108 108),(R Z7259 u99 99),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u27 Z524 27),Z5195,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6632 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2443,(R Z7460 u99 99),Z2443,Z2443⟩,Z3299⟩,⟨⟨(R u30 Z688 30),(R Z5648 u56 56),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1512 30),(R Z6860 u104 104),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2691,(R Z7795 u99 99),Z2691,Z2691⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4733 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z825,Z6122,Z825,Z825⟩,⟨(R u101 Z1940 101),(R Z7110 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2936 121)⟩,⟨⟨Z384,Z4950,Z384,Z384⟩,⟨(R u85 Z1131 85),(R (R (R Z6573 u44 44) u99 99) u108 108),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z2322 101),(R (R Z7275 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u30 Z3174 30)⟩,⟨⟨Z586,(R Z5320 u22 22),Z586,Z586⟩,⟨(R u91 Z1378 91),Z6656,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7476,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3337⟩,⟨⟨(R Z720 u94 94),Z5750,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1580 91),(R Z6892 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7811 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4792 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u18 Z909 18) u22 22),Z6188,(R (R u18 Z909 18) u22 22),(R (R u18 Z909 18) u22 22)⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z7148 u104 104),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u1 Z417 1),Z5076,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1183,(R Z6598 u99 99),Z1183,Z1183⟩,⟨Z2368,(R (R (R Z7363 u44 44) u99 99) u108 108),Z2368,Z2368⟩,Z3233⟩,⟨⟨(R Z617 u108 108),(R Z5408 u56 56),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1395 27),Z6744,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u98 Z2581 98),(R (R Z7670 u44 44) u108 108),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3390⟩,⟨⟨Z751,(R Z5869 u56 56),Z751,Z751⟩,⟨(R u30 Z1622 30),Z6926,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2803,(R (R Z7827 u44 44) u108 108),Z2803,Z2803⟩,Z3739⟩⟩,⟨⟨⟨Z247,(R Z4838 u8 8),Z247,Z247⟩,⟨(R u18 Z990 18),(R Z6262 u104 104),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R (R Z2141 u34 34) u44 44),(R Z7180 u104 104),(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z484,Z5140,Z484,Z484⟩,⟨Z1235,(R Z6616 u104 104),Z1235,Z1235⟩,⟨Z2398,(R (R Z7379 u44 44) u108 108),Z2398,Z2398⟩,Z3265⟩,⟨⟨Z672,(R (R Z5477 u22 22) u56 56),Z672,Z672⟩,⟨(R u91 Z1429 91),(R (R Z6786 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u36 Z2650 36),(R (R (R Z7777 u44 44) u99 99) u108 108),(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3469⟩,⟨⟨Z774,(R (R Z6003 u44 44) u108 108),Z774,Z774⟩,⟨(R u98 Z1758 98),(R Z7007 u99 99),(R u98 Z1758 98),(R u98 Z1758 98)⟩,Z2840,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,(R Z6066 u99 99),Z811,Z811⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7046 u44 44) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R Z2908 u104 104)⟩,⟨⟨Z331,(R Z4902 u8 8),Z331,Z331⟩,⟨(R u85 Z1069 85),Z6336,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z2284 37),(R Z7263 u99 99),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z546 91),(R Z5213 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1307,(R (R Z6638 u44 44) u108 108),Z1307,Z1307⟩,⟨Z2450,(R Z7464 u104 104),Z2450,Z2450⟩,Z3305⟩,⟨⟨Z698,(R Z5689 u56 56),Z698,Z698⟩,⟨(R u30 (R Z1521 u22 22) 30),(R (R Z6864 u44 44) u108 108),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R Z2699 u100 100),(R (R (R Z7799 u44 44) u104 104) u108 108),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3574⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4747 u8 8) u56 56),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z829,(R Z6138 u104 104),Z829,Z829⟩,⟨(R u37 Z1960 37),Z7115,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z391,(R Z4965 u22 22),Z391,Z391⟩,⟨Z1154,(R Z6577 u99 99),Z1154,Z1154⟩,⟨(R Z2350 u38 38),Z7287,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3195⟩,⟨⟨Z592,Z5345,Z592,Z592⟩,⟨(R u91 Z1382 91),Z6672,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2516 121),Z7483,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3353⟩,⟨⟨Z724,(R Z5819 u56 56),Z724,Z724⟩,⟨(R u91 Z1590 91),Z6901,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7815 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3666⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4808 u8 8) u22 22),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z953 27),(R Z6202 u104 104),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u57 Z2067 57),(R (R Z7152 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z441 65),Z5086,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1188 85),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2376,(R Z7367 u99 99),Z2376,Z2376⟩,Z3240⟩,⟨⟨Z640,(R Z5431 u22 22),Z640,Z640⟩,⟨(R u27 Z1399 27),(R Z6755 u99 99),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2600,Z7674,Z2600,Z2600⟩,Z3417⟩,⟨⟨Z755,Z5954,Z755,Z755⟩,⟨Z1641,(R (R Z6939 u44 44) u108 108),Z1641,Z1641⟩,⟨Z2819,(R (R Z7831 u44 44) u108 108),Z2819,Z2819⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4855 u8 8) u56 56),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u18 Z1002 18),Z6270,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u98 Z2152 98),(R Z7193 u99 99),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R Z3075 u44 44)⟩,⟨⟨Z498,(R Z5161 u56 56),Z498,Z498⟩,⟨Z1241,(R Z6620 u104 104),Z1241,Z1241⟩,⟨Z2415,Z7383,Z2415,Z2415⟩,Z3271⟩,⟨⟨Z676,(R (R Z5499 u22 22) u56 56),Z676,Z676⟩,⟨(R u30 Z1457 30),Z6825,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R u36 Z2657 36),(R (R (R Z7781 u44 44) u99 99) u108 108),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3473⟩,⟨⟨Z781,Z6013,Z781,Z781⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z7011 u104 104),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,Z2853,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3824,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z798 u8 8),Z6022,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u36 Z1824 36),(R (R Z7016 u44 44) u108 108),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2858⟩,⟨⟨(R Z295 u69 69),(R (R Z4879 u8 8) u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1022,Z6288,Z1022,Z1022⟩,⟨(R Z2166 u108 108),(R Z7229 u99 99),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3096⟩,⟨⟨Z508,Z5176,Z508,Z508⟩,⟨Z1250,(R Z6625 u104 104),Z1250,Z1250⟩,⟨Z2432,Z7432,Z2432,Z2432⟩,Z3283⟩,⟨⟨(R u30 Z681 30),(R Z5568 u56 56),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R Z1496 u94 94),(R Z6853 u99 99),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2674,(R Z7786 u99 99),Z2674,Z2674⟩,Z3493⟩⟩,⟨⟨⟨Z35,Z3892,Z35,Z35⟩,⟨Z818,(R (R Z6074 u44 44) u108 108),Z818,Z818⟩,⟨(R u101 Z1896 101),(R (R Z7061 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z348 u69 69),Z4914,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6468 u44 44) u108 108),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z2307 101),(R Z7268 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z557 91),(R Z5264 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u30 (R u18 Z1325 18) 30),(R (R Z6646 u44 44) u108 108),(R u30 (R u18 Z1325 18) 30),(R u30 (R u18 Z1325 18) 30)⟩,⟨Z2464,(R (R Z7469 u44 44) u108 108),Z2464,Z2464⟩,Z3313⟩,⟨⟨Z706,Z5735,Z706,Z706⟩,⟨(R u27 Z1559 27),Z6870,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2729 101),(R Z7804 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4766 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 Z885 18),Z6150,(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u37 Z1971 37),(R Z7141 u99 99),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z403 u104 104),Z5062,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1174 u21 21),(R Z6584 u99 99),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2356,Z7301,Z2356,Z2356⟩,(R Z3207 u94 94)⟩,⟨⟨Z605,Z5366,Z605,Z605⟩,⟨(R u91 Z1388 91),Z6704,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u18 Z2554 18),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3378⟩,⟨⟨Z733,(R Z5849 u56 56),Z733,Z733⟩,⟨(R u91 Z1598 91),(R (R Z6910 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2784,(R (R Z7820 u44 44) u108 108),Z2784,Z2784⟩,Z3692⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4826 u8 8),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u91 Z971 91),Z6214,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2100 121),(R (R Z7157 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z463,(R (R Z5098 u22 22) u56 56),Z463,Z463⟩,⟨Z1199,(R Z6607 u104 104),Z1199,Z1199⟩,⟨Z2381,(R Z7372 u104 104),Z2381,Z2381⟩,Z3257⟩,⟨⟨Z660,(R Z5441 u22 22),Z660,Z660⟩,⟨(R u91 Z1422 91),(R Z6770 u99 99),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2627,(R (R Z7770 u99 99) u104 104),Z2627,Z2627⟩,Z3437⟩,⟨⟨Z764,Z5982,Z764,Z764⟩,⟨Z1652,Z6978,Z1652,Z1652⟩,(R Z2830 u56 56),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z803 u8 8),Z6034,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R Z7020 u44 44) u108 108),(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R u36 (R Z1844 u34 34) 36) u44 44)⟩,Z2890⟩,⟨⟨Z300,(R Z4887 u8 8),Z300,Z300⟩,⟨Z1034,(R Z6318 u104 104),Z1034,Z1034⟩,⟨(R (R Z2217 u99 99) u108 108),Z7234,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u27 Z515 27),(R Z5189 u56 56),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6629 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2437,(R Z7456 u99 99),Z2437,Z2437⟩,Z3292⟩,⟨⟨(R u30 Z685 30),(R Z5628 u56 56),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 Z1506 30),(R Z6857 u104 104),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2684,(R Z7791 u99 99),Z2684,Z2684⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4363 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z822,Z6084,Z822,Z822⟩,⟨(R u101 (R u98 Z1937 98) 101),(R (R Z7075 u44 44) u108 108),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z380,Z4941,Z380,Z380⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6476,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z2316 101),(R (R Z7272 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u30 Z3168 30)⟩,⟨⟨Z567,(R Z5314 u22 22),Z567,Z567⟩,⟨(R Z1357 u82 82),(R (R Z6651 u44 44) u108 108),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7473 u44 44) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3317⟩,⟨⟨Z715,(R Z5747 u56 56),Z715,Z715⟩,⟨(R u27 Z1570 27),Z6880,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2738 101),(R Z7808 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4780 u8 8) u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u18 Z905 18) u22 22),Z6170,(R (R u18 Z905 18) u22 22),(R (R u18 Z905 18) u22 22)⟩,⟨(R u101 Z1998 101),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u1 Z408 1),Z5071,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1178 85),(R Z6592 u99 99),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2365,(R (R Z7336 u44 44) u108 108),Z2365,Z2365⟩,Z3211⟩,⟨⟨(R Z614 u108 108),Z5401,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1392 91),Z6728,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u98 Z2573 98),(R (R Z7667 u44 44) u108 108),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3385⟩,⟨⟨Z744,(R Z5853 u56 56),Z744,Z744⟩,⟨(R u30 Z1618 30),(R Z6923 u99 99),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2800,(R (R Z7824 u44 44) u108 108),Z2800,Z2800⟩,Z3708⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4834 u8 8) u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z982 91),Z6248,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2124,Z7173,Z2124,Z2124⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z480,Z5119,Z480,Z480⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R Z6611 u104 104),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨Z2389,(R Z7376 u104 104),Z2389,Z2389⟩,Z3262⟩,⟨⟨(R Z669 u69 69),(R Z5457 u22 22),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1426 91),Z6776,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2645 u99 99),(R (R Z7774 u99 99) u104 104),(R Z2645 u99 99),(R Z2645 u99 99)⟩,Z3446⟩,⟨⟨Z771,(R Z5999 u104 104),Z771,Z771⟩,⟨(R Z1656 u94 94),(R Z7004 u99 99),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2836,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z808,Z6054,Z808,Z808⟩,⟨(R u37 Z1882 37),Z7041,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2898⟩,⟨⟨(R Z323 u8 8),(R (R Z4898 u8 8) u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1038 u82 82),(R (R Z6322 u44 44) u108 108),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z2276,(R Z7260 u99 99),Z2276,Z2276⟩,(R u57 Z3117 57)⟩,⟨⟨(R u27 Z531 27),Z5206,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6634 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2444,(R (R (R Z7461 u44 44) u104 104) u108 108),Z2444,Z2444⟩,Z3301⟩,⟨⟨Z689,(R Z5649 u56 56),Z689,Z689⟩,⟨(R u30 Z1513 30),(R Z6861 u104 104),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2695,(R Z7796 u99 99),Z2695,Z2695⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4736 u8 8) u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z826,Z6124,Z826,Z826⟩,⟨(R u101 Z1941 101),(R (R Z7111 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2937 121)⟩,⟨⟨Z385,(R Z4953 u22 22),Z385,Z385⟩,⟨Z1137,(R (R (R Z6574 u44 44) u99 99) u108 108),Z1137,Z1137⟩,⟨Z2329,(R (R Z7276 u44 44) u108 108),Z2329,Z2329⟩,(R u30 Z3178 30)⟩,⟨⟨(R Z588 u44 44),(R (R Z5323 u22 22) u56 56),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1379 91),Z6660,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7477,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3341⟩,⟨⟨(R Z721 u94 94),Z5751,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1584 91),(R Z6893 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7812 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3658⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4795 u8 8) u56 56),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u27 Z941 27),(R Z6197 u99 99),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u36 Z2016 36),(R Z7149 u104 104),(R u36 Z2016 36),(R u36 Z2016 36)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u1 Z424 1),Z5077,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1184,(R Z6599 u99 99),Z1184,Z1184⟩,⟨Z2369,(R Z7364 u99 99),Z2369,Z2369⟩,Z3234⟩,⟨⟨Z618,(R Z5412 u56 56),Z618,Z618⟩,⟨(R u27 Z1396 27),Z6745,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u98 Z2584 98),(R (R Z7671 u44 44) u108 108),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3412⟩,⟨⟨Z752,(R Z5870 u56 56),Z752,Z752⟩,⟨Z1626,Z6928,Z1626,Z1626⟩,⟨Z2804,(R (R Z7828 u44 44) u108 108),Z2804,Z2804⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4845 u8 8) u56 56),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z995,(R Z6264 u104 104),Z995,Z995⟩,⟨(R (R Z2143 u34 34) u44 44),(R (R Z7181 u44 44) u108 108),(R (R Z2143 u34 34) u44 44),(R (R Z2143 u34 34) u44 44)⟩,Z3052⟩,⟨⟨Z485,Z5143,Z485,Z485⟩,⟨Z1237,(R Z6617 u104 104),Z1237,Z1237⟩,⟨Z2401,(R (R Z7380 u44 44) u108 108),Z2401,Z2401⟩,Z3267⟩,⟨⟨Z673,(R (R Z5484 u22 22) u56 56),Z673,Z673⟩,⟨(R u91 Z1430 91),Z6790,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2651,(R (R (R Z7778 u44 44) u99 99) u108 108),Z2651,Z2651⟩,Z3470⟩,⟨⟨Z775,(R (R Z6004 u44 44) u108 108),Z775,Z775⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),(R Z7008 u99 99),(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,Z2841,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z812,(R Z6068 u99 99),Z812,Z812⟩,⟨(R u101 Z1889 101),Z7049,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2909 u104 104)⟩,⟨⟨Z332,(R Z4903 u8 8),Z332,Z332⟩,⟨(R u85 Z1070 85),(R Z6458 u99 99),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z2285 37),(R Z7264 u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z5218 u22 22) u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u30 (R u18 Z1318 18) 30),(R (R Z6640 u44 44) u108 108),(R u30 (R u18 Z1318 18) 30),(R u30 (R u18 Z1318 18) 30)⟩,⟨Z2451,(R Z7465 u104 104),Z2451,Z2451⟩,Z3308⟩,⟨⟨Z699,Z5691,Z699,Z699⟩,⟨(R u30 (R Z1524 u22 22) 30),(R (R Z6865 u44 44) u108 108),(R u30 (R Z1524 u22 22) 30),(R u30 (R Z1524 u22 22) 30)⟩,⟨Z2700,(R (R (R Z7800 u44 44) u104 104) u108 108),Z2700,Z2700⟩,Z3575⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4753 u8 8) u22 22),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z830,(R Z6140 u104 104),Z830,Z830⟩,⟨(R u37 Z1961 37),(R (R Z7137 u99 99) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2941 121)⟩,⟨⟨Z393,(R Z5038 u56 56),Z393,Z393⟩,⟨Z1156,(R Z6578 u99 99),Z1156,Z1156⟩,⟨(R Z2351 u38 38),Z7290,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3196⟩,⟨⟨Z593,Z5350,Z593,Z593⟩,⟨(R u91 Z1383 91),Z6674,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2529 121),Z7486,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3372⟩,⟨⟨Z726,(R Z5839 u56 56),Z726,Z726⟩,⟨(R u91 Z1591 91),Z6902,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z7816 u104 104),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3668⟩⟩,⟨⟨⟨Z175,(R (R (R Z4809 u8 8) u22 22) u56 56),Z175,Z175⟩,⟨(R u27 Z954 27),(R Z6204 u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u57 Z2070 57),(R (R Z7153 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z443 65),(R Z5089 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1189 85),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2377,(R Z7368 u99 99),Z2377,Z2377⟩,Z3245⟩,⟨⟨Z642,(R Z5432 u22 22),Z642,Z642⟩,⟨(R u27 Z1400 27),(R Z6756 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2616,Z7676,Z2616,Z2616⟩,Z3418⟩,⟨⟨Z758,Z5958,Z758,Z758⟩,⟨Z1642,Z6940,Z1642,Z1642⟩,⟨Z2821,(R (R Z7832 u44 44) u108 108),Z2821,Z2821⟩,Z3747⟩⟩,⟨⟨⟨Z285,(R Z4857 u8 8),Z285,Z285⟩,⟨(R u18 Z1005 18),Z6272,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u98 Z2160 98),(R Z7194 u104 104),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R Z3076 u44 44)⟩,⟨⟨Z500,Z5165,Z500,Z500⟩,⟨Z1243,(R Z6621 u104 104),Z1243,Z1243⟩,⟨Z2424,Z7384,Z2424,Z2424⟩,Z3274⟩,⟨⟨(R u30 Z677 30),(R (R Z5503 u22 22) u56 56),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R Z1473 u21 21),Z6826,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u36 Z2661 36),(R Z7782 u99 99),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3475⟩,⟨⟨Z783,Z6014,Z783,Z783⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z7012 u104 104),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,Z2854,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29791 ok29791)
