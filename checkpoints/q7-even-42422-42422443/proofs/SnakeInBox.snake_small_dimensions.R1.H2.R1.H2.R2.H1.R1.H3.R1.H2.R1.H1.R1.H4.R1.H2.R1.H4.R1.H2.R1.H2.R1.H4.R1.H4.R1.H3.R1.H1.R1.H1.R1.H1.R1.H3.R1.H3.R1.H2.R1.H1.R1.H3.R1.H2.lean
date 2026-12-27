import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s38752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 16107995236) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840344261) (lf 1112519959374577678) (lf 125907840344261) (lf 125907840344261)) (node (lf 1639378441399517284) (lf 6936768483318561112078) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9961448981879698046982) (lf 3219847) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11215908654132681343016) (lf 954873082634993692) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134419) (lf 1112496872717058108) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 8707863086577828479002) (lf 2007251) (lf 2007251))) (node (node (lf 102815008776339) (lf 1008911878976176192) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526453) (lf 9298023798844391161900) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862871) (lf 8707583853505326350344) (lf 140202833862871) (lf 140202833862871)) (node (lf 16846119099) (lf 15838576720) (lf 16846119099) (lf 16846119099))) (node (node (lf 35736342749213) (lf 16107503656) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401632412) (lf 1144046261780856928) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134705812644037) (lf 122055186694156) (lf 134705812644037) (lf 134705812644037)) (lf 141304224555201))) (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 128105521225897) (lf 9150539907251877609496) (lf 128105521225897) (lf 128105521225897)) (node (lf 126458200178822) (lf 1112518860668239898) (lf 126458200178822) (lf 126458200178822)) (node (lf 9298240007368016167116) (lf 9445615749340171108366) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161240211) (lf 12080734260) (lf 14161240211) (lf 14161240211)) (node (lf 1080961229026328744) (lf 1080987066340999196) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1108007568553951382) (lf 135805524607056) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566565) (lf 8191147090228696973344) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093911069) (lf 1135030260728823904) (lf 4093911069) (lf 4093911069)) (node (lf 138001528627387) (lf 7084387492795500675124) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510338129) (lf 8191237149027105013768) (lf 6510338129) (lf 6510338129)) (node (lf 139104664527037) (lf 8560172052492199690288) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123705863954589) (lf 123156980039726) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325103) (lf 12013600776) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777063) (lf 8191237151226128269324) (lf 131407277777063) (lf 131407277777063)) (lf 3178761))) (node (node (node (lf 1368199) (lf 3244381) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 1080956280014962716) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695883) (lf 1112518861070893088) (lf 1695883) (lf 1695883)) (node (lf 140203907735783) (lf 8707583863400931000346) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080579607) (lf 16644137080) (lf 2080579607) (lf 2080579607)) (node (lf 12685090997) (lf 8264916051025648255006) (lf 12685090997) (lf 12685090997)) (node (lf 745555) (lf 5903588682303826657288) (lf 745555) (lf 745555)) (node (lf 9298276040562678857908) (lf 1071944679627030560) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 34636831121435) (lf 16107372568) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064438813) (lf 1135039059975962682) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838113) (lf 6493893502061884063756) (lf 8657838113) (lf 8657838113)) (node (lf 141304358887647) (lf 1071964470836330564) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11611218083) (lf 136351925076026) (lf 11611218083) (lf 11611218083)) (node (lf 96718788228421268288241712) (lf 806229005090111500) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132506789404841) (lf 8781713105571002810380) (lf 132506789404841) (lf 132506789404841)) (lf 3195163))) (node (node (node (lf 122891) (lf 3195245) (lf 122891) (lf 122891)) (node (lf 131403519221927) (lf 8264925057125391384604) (lf 131403519221927) (lf 131403519221927)) (node (lf 1827023) (lf 2023504) (lf 1827023) (lf 1827023)) (node (lf 132507192074417) (lf 8781442897289941483546) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268893321) (lf 1035913685531148316) (lf 10268893321) (lf 10268893321)) (node (lf 1564823) (lf 8265096200508301541416) (lf 1564823) (lf 1564823)) (node (lf 1567320846489043028) (lf 8781289765007005958152) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 9445854497302812360888) (lf 140749300564016) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122608365609119) (lf 138548935098396) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187741) (lf 1117018065336205412) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930430972003) (lf 8559982881516640485388) (lf 59930430972003) (lf 59930430972003)) (node (lf 70927023808577) (lf 1071986461069115472) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 3154452519) (lf 16644636792) (lf 3154452519) (lf 3154452519)) (node (lf 141300197630113) (lf 1112518859728715788) (lf 141300197630113) (lf 141300197630113)) (node (lf 9150666052578913616040) (lf 7231844330904412749838) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506479)))) (node (node (node (node (lf 90119) (lf 3375425) (lf 90119) (lf 90119)) (node (lf 11342766217) (lf 16644964472) (lf 11342766217) (lf 11342766217)) (node (lf 125358017413317) (lf 12013748250) (lf 125358017413317) (lf 125358017413317)) (node (lf 1639378441399468076) (lf 8707655914397899292686) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 81605370723245044522893318) (lf 3383707) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1369129474381414440) (lf 131954818383900) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 696403) (lf 1112519962461585468) (lf 696403) (lf 696403)) (node (lf 2056419) (lf 8781713113267584204826) (lf 2056419) (lf 2056419))) (node (node (lf 8043618172539944263818) (lf 1144019867797536832) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526441) (lf 8486457131592242069548) (lf 12953526441) (lf 12953526441)) (node (lf 140202699612375) (lf 103363220307976) (lf 140202699612375) (lf 140202699612375)) (node (lf 8658067565) (lf 129757271130206) (lf 8658067565) (lf 8658067565))) (node (node (lf 53330676293663) (lf 98967589650476) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592315) (lf 1080990369707769956) (lf 4362592315) (lf 4362592315)) (node (lf 16443613413) (lf 140746884644876) (lf 16443613413) (lf 16443613413)) (lf 141303419248833))) (node (node (node (lf 1006706695) (lf 3178833) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 9150593950447406153752) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 792721498770374688) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298226494919463764140) (lf 8560289127390813863950) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147990675) (lf 1638411) (lf 12147990675) (lf 12147990675)) (node (lf 434227) (lf 8486529180390187106332) (lf 434227) (lf 434227)) (node (lf 8120967255) (lf 140754065293392) (lf 8120967255) (lf 8120967255)) (node (lf 7852564533) (lf 7231970441589584003104) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914654638235) (lf 138554572365948) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126004373065261234) (lf 9298023803242437673012) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8657838175) (lf 1062924286098538504) (lf 8657838175) (lf 8657838175)) (node (lf 1153060609606910140) (lf 1044931877553176624) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 106113677893785) (lf 136351119769646) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325167) (lf 882803942382665736) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 9445615748240659480588) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326217))) (node (node (node (lf 1188972292462395396) (lf 3162463) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304812884109) (lf 6862963500321660567580) (lf 130304812884109) (lf 130304812884109)) (node (lf 1053962173398220938) (lf 12013928496) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 131407411994799) (lf 10335420442) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14429659287) (lf 109961364463640) (lf 14429659287) (lf 14429659287)) (node (lf 16443220149) (lf 8264916056523206393896) (lf 16443220149) (lf 16443220149)) (node (lf 14967070931) (lf 8190984947447971807240) (lf 14967070931) (lf 14967070931)) (node (lf 974935) (lf 8781650066171335786528) (lf 974935) (lf 974935))) (node (node (lf 52228882915343) (lf 95667980976156) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977629) (lf 9371954901322555981888) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101313184) (lf 8190993956846249820172) (lf 15101313184) (lf 15101313184)) (node (lf 140204578824383) (lf 8781650085962545086532) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15369347235) (lf 117660629778496) (lf 15369347235) (lf 15369347235)) (node (lf 106115691323553) (lf 12013633548) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789388489) (lf 6493947546356924235790) (lf 132506789388489) (lf 132506789388489)) (lf 3490079))) (node (node (node (lf 1269899) (lf 3342701) (lf 1269899) (lf 1269899)) (node (lf 131403384938639) (lf 9150395794262824747036) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972559) (lf 16577708126) (lf 14966972559) (lf 14966972559)) (node (lf 141303419347121) (lf 8781496940485470027802) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12416393353) (lf 1134992877333479452) (lf 12416393353) (lf 12416393353)) (node (lf 2023575) (lf 1080990365681238056) (lf 2023575) (lf 2023575)) (node (lf 1567320846488993820) (lf 6936669400828223897608) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 8523849851) (lf 127555966140476) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606218076303) (lf 123155906297886) (lf 122606218076303) (lf 122606218076303)) (node (lf 103916399599773) (lf 8265105231896812109908) (lf 103916399599773) (lf 103916399599773)) (node (lf 13134604257418583777378) (lf 87970325725196) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70926889394241) (lf 8781695136252470034526) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11745435815) (lf 16107864148) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595480224) (lf 806232303759261710) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8255283307) (lf 8707583856803861233678) (lf 8255283307) (lf 8255283307)) (lf 3309873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 139654620758136) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503909065) (lf 882803943590625306) (lf 15503909065) (lf 15503909065)) (node (lf 132507057823917) (lf 8560136005003482988558) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927837191354310794) (lf 3211649) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 132503030849705) (lf 8486457122796149047324) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443416773) (lf 135802840023108) (lf 16443416773) (lf 16443416773)) (node (lf 1859763) (lf 107762877497376) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 16107765899) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622825) (lf 9150593961442522431532) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161194702) (lf 127552476479496) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8389500989) (lf 130857453863016) (lf 8389500989) (lf 8389500989))) (node (node (lf 53330676293657) (lf 117659287601196) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341883) (lf 1144050660901109880) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 8560081960708442816524) (lf 1892455) (lf 1892455)) (lf 9482770506746634698944))) (node (node (node (lf 9597689991) (lf 3293521) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723149) (lf 9371657643955939688476) (lf 59927477723149) (lf 59927477723149)) (node (lf 876635) (lf 1112492472791433248) (lf 876635) (lf 876635)) (node (lf 69826438291503) (lf 8781695092272004923406) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14295474329) (lf 14362435670) (lf 14295474329) (lf 14295474329)) (node (lf 1482931) (lf 1080990364875931676) (lf 1482931) (lf 1482931)) (node (lf 6510256153) (lf 1062977063395098728) (lf 6510256153) (lf 6510256153)) (node (lf 16712114389) (lf 8781496943784004911136) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805813389) (lf 1144050654123114616) (lf 10805813389) (lf 10805813389)) (node (lf 1548349) (lf 8265006138411358617658) (lf 1548349) (lf 1548349)) (node (lf 794705) (lf 8781650052977196253192) (lf 794705) (lf 794705)) (node (lf 70927023726687) (lf 8781713125362212110384) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 864779649745649816) (lf 123157382692916) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35738356260897) (lf 999897532694511624) (lf 35738356260897) (lf 35738356260897)) (node (lf 66527500754985) (lf 1071933684510752780) (lf 66527500754985) (lf 66527500754985)) (lf 3260685))) (node (node (node (lf 110511187370119) (lf 3375461) (lf 110511187370119) (lf 110511187370119)) (node (lf 34637904994319) (lf 8264916049926136627228) (lf 34637904994319) (lf 34637904994319)) (node (lf 129756131000460) (lf 16577429564) (lf 129756131000460) (lf 129756131000460)) (node (lf 8855513644349823500462) (lf 130852219371546) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429708439) (lf 774704907143184412) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 8265006128515753967656) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 5682236760618164142088) (lf 16846119067) (lf 16846119067)) (node (lf 2023639) (lf 8781713116566119088160) (lf 2023639) (lf 2023639))) (node (node (lf 88521357615255) (lf 13423050780) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311901) (lf 1008922878186094676) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913040483) (lf 9445372553860781031436) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099733975230) (lf 9445795923012080205892) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15369412777) (lf 138551351017536) (lf 15369412777) (lf 15369412777)) (node (lf 106115557171361) (lf 846775145632071692) (lf 106115557171361) (lf 106115557171361)) (node (lf 136905372803273) (lf 8191048001141289992206) (lf 136905372803273) (lf 136905372803273)) (lf 3277089))) (node (node (node (lf 1206988890263601156) (lf 3391859) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1071953480082833550) (lf 7822257242551085383708) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 22549241934) (lf 16577790056) (lf 22549241934) (lf 22549241934)) (node (lf 1153054011731837104) (lf 8707745992987516633114) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 32437673631771) (lf 1008898684836642856) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 7084360466799689891884) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701855) (lf 8559982879317617229832) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114833147) (lf 13153992772) (lf 17114833147) (lf 17114833147))) (node (node (lf 7010483411371519295630) (lf 95668786282536) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472885) (lf 9298194957620464107604) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604257418583777348) (lf 8191075021639542636556) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 141304359002337)) (node (node (lf 15503515811) (lf 16107880534) (lf 15503515811) (lf 15503515811)) (node (lf 680003) (lf 846775145766289422) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 103363622961166) (lf 16846266603) (lf 16846266603)) (lf 3424565)))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 12416524425) (lf 1008916277895102488) (lf 12416524425) (lf 12416524425)) (node (lf 126458200178888) (lf 84670381948954) (lf 126458200178888) (lf 126458200178888)) (node (lf 139104127590605) (lf 8191237152325639897102) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269907) (lf 10604339230) (lf 1269907) (lf 1269907)) (node (lf 132504104607917) (lf 1080981568782778396) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248672278) (lf 1071964475467087940) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389599349) (lf 129753110380576) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946378253) (lf 1135023663659057236) (lf 1946378253) (lf 1946378253)) (node (lf 11584834534455804051482) (lf 1135039059036438572) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9371954918370892693662) (lf 8707655911099364409352) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139105067180221) (lf 140753461313646) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10625756967207516225560) (lf 136350985551916) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575611) (lf 806222407751811080) (lf 12953575611) (lf 12953575611)) (node (lf 13208400242012121219110) (lf 8191201122429109239820) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 3227993) (lf 10134610055) (lf 10134610055)) (node (lf 11879686285) (lf 7822176177757792567324) (lf 11879686285) (lf 11879686285)) (node (lf 1925325) (lf 1044923082466983968) (lf 1925325) (lf 1925325)) (node (lf 13503584176538181550126) (lf 87971265249306) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 116558702772370) (lf 15301959780) (lf 116558702772370) (lf 116558702772370)) (node (lf 1387141674337476658) (lf 1135039057962696732) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 1549304248956272664) (lf 1153057309863182440) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980549813) (lf 8781532972581023940640) (lf 16980549813) (lf 16980549813))) (node (node (lf 846764701413228684) (lf 95667712540696) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723839311931) (lf 8486511182484352008250) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510223393) (lf 9445795890026731372552) (lf 6510223393) (lf 6510223393)) (node (lf 115457138711701987074490430) (lf 8781695117560772362300) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1008911880453079192) (lf 13423296570) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862567457) (lf 639588116323221516) (lf 70922862567457) (lf 70922862567457)) (node (lf 1621361843598295080) (lf 8781650055176219508748) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3211535))) (node (node (node (lf 109962438189190) (lf 3457383) (lf 109962438189190) (lf 109962438189190)) (node (lf 11142112670088899641358) (lf 9150359765465805717532) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465167) (lf 16577495108) (lf 5436465167) (lf 5436465167)) (node (lf 132507192107241) (lf 792718202181648410) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1677910025) (lf 954848892238331932) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 1035937876733116456) (lf 1564851) (lf 1564851)) (node (lf 8389402709) (lf 639585919246123016) (lf 8389402709) (lf 8389402709)) (node (lf 141303956283625) (lf 122057602613296) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88521357582479) (lf 125354795368476) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570745373) (lf 1117015866312949856) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504007331) (lf 6936669403027247153164) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841401) (lf 1071978764487606352) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125356406538402) (lf 15034024032) (lf 125356406538402) (lf 125356406538402)) (node (lf 141300197728417) (lf 135799081926668) (lf 141300197728417) (lf 141300197728417)) (node (lf 9150666052579048063144) (lf 9445426598155821203470) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375405))) (node (node (node (lf 112160656171146) (lf 3375481) (lf 112160656171146) (lf 112160656171146)) (node (lf 26941189365801) (lf 1080966175619760156) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 15973376110) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 1044919782925271066) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 87421711769747) (lf 131952939196460) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120705081) (lf 7084387488397454164012) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664121374) (lf 6493974564656153624584) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816747) (lf 130855037943876) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843072142) (lf 13423149096) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905906333) (lf 1080990369439334496) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676963) (lf 96766418878476) (lf 15906676963) (lf 15906676963)) (lf 141304224751841)) (node (node (lf 8486285992611741450374) (lf 16107962464) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1459212463387459588) (lf 882783600276701198) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1941613) (lf 127552879132686) (lf 1941613) (lf 1941613)) (lf 3408183))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 90117) (lf 90117)) (node (lf 10920724719606218145800) (lf 136354743648356) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 125908377215173) (lf 1153019920428040206) (lf 125908377215173) (lf 125908377215173)) (node (lf 1639370194860933164) (lf 7231916388498450808846) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9961593097067773902854) (lf 3416479) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1369121227842879528) (lf 1008916278163537948) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14698569875) (lf 1112516663926652988) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 9445732849527552720922) (lf 2007219) (lf 2007219))) (node (node (lf 120409073901723) (lf 131954281373760) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 1035937877001551916) (lf 12416622761) (lf 12416622761)) (node (lf 123710025162911) (lf 8781370829800298774536) (lf 123710025162911) (lf 123710025162911)) (node (lf 9372081034554964132026) (lf 15972810832) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53328528793629) (lf 136350717116456) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298010295745849426076) (lf 9298276029010826690656) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16443580645) (lf 127552744914956) (lf 16443580645) (lf 16443580645)) (lf 141303956250849))) (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289417) (lf 8265105198911463276568) (lf 128104984289417) (lf 128104984289417)) (node (lf 15638012101) (lf 12013797408) (lf 15638012101) (lf 15638012101)) (node (lf 9298240007368016167084) (lf 1062927584633421838) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10537345171) (lf 12080144436) (lf 10537345171) (lf 10537345171)) (node (lf 1080969475564880044) (lf 9150593952646429409308) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6510272597) (lf 140746078945331) (lf 6510272597) (lf 6510272597)) (node (lf 8389566549) (lf 8560081971703559094304) (lf 8389566549) (lf 8389566549))) (node (node (lf 4093878285) (lf 1144037459983581280) (lf 4093878285) (lf 4093878285)) (node (lf 138001394393243) (lf 8264979113515059462196) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838175) (lf 8560172030501967134728) (lf 8657838175) (lf 8657838175)) (node (lf 1153060609606975724) (lf 8707746005082144538672) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 106113677910169) (lf 125356003328046) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325087) (lf 16577003528) (lf 12819325087) (lf 12819325087)) (node (lf 15638257831) (lf 8560172032700990390284) (lf 15638257831) (lf 15638257831)) (lf 3211529))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 9150341751067296202780) (lf 12684992653) (lf 12684992653)) (node (lf 1925339) (lf 1112519960582537248) (lf 1925339) (lf 1925339)) (node (lf 132507192058031) (lf 96767358402586) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893331) (lf 16912572540) (lf 10268893331) (lf 10268893331)) (node (lf 1515701) (lf 9371720695450234617886) (lf 1515701) (lf 1515701)) (node (lf 1007707) (lf 76974940848136) (lf 1007707) (lf 1007707)) (node (lf 991351) (lf 1153009474127659040) (lf 991351) (lf 991351))) (node (node (lf 52229017165851) (lf 86871887822876) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860077) (lf 1080987068756918336) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010214945) (lf 6936615359831718608908) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358887615) (lf 1153029265336959044) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12148088995) (lf 138550948364346) (lf 12148088995) (lf 12148088995)) (node (lf 96718788228421268288241696) (lf 1112473779751305228) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835915977) (lf 9445795892225754628108) (lf 136904835915977) (lf 136904835915977)) (lf 3277083))) (node (node (node (lf 221195) (lf 3244397) (lf 221195) (lf 221195)) (node (lf 105015240155279) (lf 8412499009715336232988) (lf 105015240155279) (lf 105015240155279)) (node (lf 1958095) (lf 14898937907) (lf 1958095) (lf 1958095)) (node (lf 141303419363505) (lf 7231970438291049119770) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88520954929289) (lf 131951865454620) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023615) (lf 8265105207707556298792) (lf 2023615) (lf 2023615)) (node (lf 1567305452923551772) (lf 9445372551661757775880) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 1153058410315284664) (lf 107764756545596) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87421577519247) (lf 139648446742556) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472891) (lf 1117019164847833190) (lf 139101174472891) (lf 139101174472891)) (node (lf 64328745951333) (lf 8707556834106585333772) (lf 64328745951333) (lf 64328745951333)) (node (lf 70927023611969) (lf 1153051255569743952) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6912548903) (lf 16913072252) (lf 6912548903) (lf 6912548903)) (node (lf 7121298999747529801888) (lf 1112519959240359948) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925227) (lf 720654011073822734) (lf 1925227) (lf 1925227)) (lf 3178801)))) (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 15637749927) (lf 16913399932) (lf 15637749927) (lf 15637749927)) (node (lf 125358554284229) (lf 16577151002) (lf 125358554284229) (lf 125358554284229)) (node (lf 139104127639781) (lf 8781442890692871716878) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 783713206178758790) (lf 3408255) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783085) (lf 1117002669220626460) (lf 106114751783085) (lf 106114751783085)) (node (lf 696389) (lf 107757508788275) (lf 696389) (lf 696389)) (node (lf 2056403) (lf 9445795899922336022554) (lf 2056403) (lf 2056403))) (node (node (lf 8043618171440365453450) (lf 116561655455828) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526425) (lf 8265105209906579554348) (lf 12953526425) (lf 12953526425)) (node (lf 122610245099679) (lf 107761266884616) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889492541) (lf 130856782774366) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 35736342732825) (lf 102266124582956) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592303) (lf 1117024664285020260) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 7231916387398939181068) (lf 15906676933) (lf 15906676933)) (lf 9482770506747171700960))) (node (node (node (lf 1543577607) (lf 3211601) (lf 1543577607) (lf 1543577607)) (node (lf 33538393350157) (lf 1135039057694261272) (lf 33538393350157) (lf 33538393350157)) (node (lf 127556839309448) (lf 1112485875721568288) (lf 127556839309448) (lf 127556839309448)) (node (lf 9298240007367613317292) (lf 8707863079980758712334) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14295474323) (lf 1638539) (lf 14295474323) (lf 14295474323)) (node (lf 483379) (lf 1080989265364287516) (lf 483379) (lf 483379)) (node (lf 6510272537) (lf 1112516666208354398) (lf 6510272537) (lf 6510272537)) (node (lf 7852433461) (lf 8191201133424225517600) (lf 7852433461) (lf 7852433461))) (node (node (lf 10537361549) (lf 138554572243011) (lf 10537361549) (lf 10537361549)) (node (lf 9224227824150620029082) (lf 1080987067951611956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338081) (lf 1071931485487497224) (lf 6510338081) (lf 6510338081)) (node (lf 1139548161054703804) (lf 1062946276331094064) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 123705863938201) (lf 102266661453876) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325151) (lf 74772159815688) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 999876089399083020) (lf 1908841) (lf 1908841)) (lf 3178765))) (node (node (node (lf 1188972293469052934) (lf 3211615) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1062952877965025420) (lf 7084324429206577840156) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15906480325) (lf 12616958003) (lf 15906480325) (lf 15906480325)) (node (lf 140203773452463) (lf 122056126218266) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546515) (lf 1008889885857349643) (lf 10671546515) (lf 10671546515)) (node (lf 2007221) (lf 8264925063722461151272) (lf 2007221) (lf 2007221)) (node (lf 16846151899) (lf 8707493781512778776584) (lf 16846151899) (lf 16846151899)) (node (lf 2040055) (lf 9445732852826087604256) (lf 2040055) (lf 2040055))) (node (node (lf 52228882882575) (lf 98966515908636) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311925) (lf 1117024661869101120) (lf 68723839311925) (lf 68723839311925)) (node (lf 140752589668512) (lf 8559928838321111941132) (lf 140752589668512) (lf 140752589668512)) (node (lf 140203773386943) (lf 9445732872617296904260) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15369412771) (lf 123158187999296) (lf 15369412771) (lf 15369412771)) (node (lf 141300197744817) (lf 9396215820) (lf 141300197744817) (lf 141300197744817)) (node (lf 132506789388457) (lf 6936669404126758780942) (lf 132506789388457) (lf 132506789388457)) (lf 3178785))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 9297969746852769595420) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714383) (lf 15570108467) (lf 16040714383) (lf 16040714383)) (node (lf 141303419314353) (lf 882790194729222170) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 101715631349897) (lf 1116979578335592478) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361316282518) (lf 1117024660258488360) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 7231817306008113594376) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 129754989428796) (lf 8389615675) (lf 8389615675))) (node (node (lf 122608365592731) (lf 136350046027806) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100906021037) (lf 9150548947436481200212) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134568226422340206660) (lf 6493974566855176880140) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 70926620958785) (lf 8781713150650979549278) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11342766215) (lf 138552693194836) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933327044768) (lf 1112477078420455438) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449960547) (lf 8781370833098833657870) (lf 7449960547) (lf 7449960547)) (lf 3326257)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 139654889193596) (lf 12416589993) (lf 12416589993)) (node (lf 14430052487) (lf 1112496870435356698) (lf 14430052487) (lf 14430052487)) (node (lf 139104396091597) (lf 8707709957593427836942) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7600842271574514024582) (lf 3277185) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 132504104607919) (lf 9150539909450900865052) (lf 132504104607919) (lf 132504104607919)) (node (lf 134154714497220) (lf 999906881429028932) (lf 134154714497220) (lf 134154714497220)) (node (lf 1728691) (lf 10738073632) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477275) (lf 136352864755832) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622809) (lf 9298167914032467279916) (lf 16711622809) (lf 16711622809)) (node (lf 8265145767599913156766) (lf 129751499767816) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658419772) (lf 140753058660456) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10625612834976808796184) (lf 123156845821996) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228243487) (lf 1144052859924365436) (lf 4228243487) (lf 4228243487)) (node (lf 13208400242012188368994) (lf 8707655913298387664908) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 9482770504547611443392))) (node (node (node (lf 10134560903) (lf 3342673) (lf 10134560903) (lf 10134560903)) (node (lf 1351139265865973805) (lf 6346436651858344083484) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 12175328519692063621130) (lf 87966299349024) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13503584176538450182222) (lf 8781713106670514438158) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14295670937) (lf 15033171979) (lf 14295670937) (lf 14295670937)) (node (lf 1532083) (lf 9150620974244193681436) (lf 1532083) (lf 1532083)) (node (lf 8120868889) (lf 1112518865902731368) (lf 8120868889) (lf 8120868889)) (node (lf 16712114357) (lf 882793493264105504) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684894365) (lf 1144052853146370172) (lf 12684894365) (lf 12684894365)) (node (lf 35738222026805) (lf 9298023806540972556346) (lf 35738222026805) (lf 35738222026805)) (node (lf 1056865) (lf 9445732839631948070920) (lf 1056865) (lf 1056865)) (node (lf 115457138711704186634747998) (lf 8560172059089269456956) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1008894837821505688) (lf 16107601972) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35738356162593) (lf 1062947927477813256) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500738601) (lf 1152998479011381260) (lf 66527500738601) (lf 66527500738601)) (lf 3293453))) (node (node (node (lf 110512261243017) (lf 3391845) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060943) (lf 8412490002516081475612) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695823) (lf 13153894451) (lf 1695823) (lf 1695823)) (node (lf 9372026984762365821102) (lf 140747824168986) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429642887) (lf 837755301926486044) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 954873083440300072) (lf 1515687) (lf 1515687)) (node (lf 1126021967331868826) (lf 5903597689503081414664) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2039929) (lf 103365904662576) (lf 2039929) (lf 2039929))) (node (node (lf 88521357615247) (lf 116558702215196) (lf 88521357615247) (lf 88521357615247)) (node (lf 33538661785629) (lf 1008923977697722454) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504023779) (lf 5903651734897633214476) (lf 15504023779) (lf 15504023779)) (node (lf 9445881518900173848766) (lf 9445804930211334963268) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15369412781) (lf 139650862661696) (lf 15369412781) (lf 15369412781)) (node (lf 141300197728441) (lf 1112492471449255948) (lf 141300197728441) (lf 141300197728441)) (node (lf 136905372803241) (lf 8559982882616152113166) (lf 136905372803241) (lf 136905372803241)) (lf 3326241))) (node (node (node (lf 1206988891270258698) (lf 3424627) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1071961176731410574) (lf 8264979100320919928860) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 184724396580942) (lf 15839158380) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153054011731804336) (lf 8781532969282489057306) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 85232590831888008332066826) (lf 131952670171176) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639541) (lf 900818893063749676) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 8707556831907562078216) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599019) (lf 122058944790596) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191075032088930599054) (lf 98967321215016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557073053) (lf 1080987070233313366) (lf 106115557073053) (lf 106115557073053)) (node (lf 128108474425541) (lf 8707583855704349605900) (lf 128108474425541) (lf 128108474425541)) (lf 141304359002305)) (node (node (lf 11745419399) (lf 139652339056726) (lf 11745419399) (lf 11745419399)) (node (lf 811075) (lf 1112492471583473678) (lf 811075) (lf 811075)) (node (lf 16040943843) (lf 107761669537806) (lf 16040943843) (lf 16040943843)) (lf 3473717)))) (node (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 1117002668952191000) (lf 15637881001) (lf 15637881001)) (node (lf 117661570236550) (lf 135800021450778) (lf 117661570236550) (lf 117661570236550)) (node (lf 139104127590573) (lf 8560172033800502018062) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1728659) (lf 11275427880) (lf 1728659) (lf 1728659)) (node (lf 132504104607913) (lf 9150548916650155622428) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967038163) (lf 1153029268759904324) (lf 14967038163) (lf 14967038163)) (node (lf 8121131109) (lf 130852622024736) (lf 8121131109) (lf 8121131109))) (node (node (lf 4093878299) (lf 131956428857440) (lf 4093878299) (lf 4093878299)) (node (lf 11585104751533025091634) (lf 1144046258291195948) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371950412022486253726) (lf 7231970428395444469768) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224719085) (lf 8191201142220318539824) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10625756967207516209176) (lf 138550008840236) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575599) (lf 1112467182413004808) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777123) (lf 8560136003903971360780) (lf 131407277777123) (lf 131407277777123)) (lf 3326211))) (node (node (node (lf 11208351879) (lf 3277145) (lf 11208351879) (lf 11208351879)) (node (lf 15906250925) (lf 8264898035527627112476) (lf 15906250925) (lf 15906250925)) (node (lf 1679499) (lf 1112516662047604768) (lf 1679499) (lf 1679499)) (node (lf 132507192090855) (lf 6936696432321592819738) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 116560313385106) (lf 1966091) (lf 116560313385106) (lf 116560313385106)) (node (lf 11363716799950966136882) (lf 1144046257217454108) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549304248956256280) (lf 1112519965682810988) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16443547861) (lf 999887084515360800) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 105563317338136) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 1080987068354265146) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838113) (lf 5682236762817187397644) (lf 8657838113) (lf 8657838113)) (node (lf 115457101795695841518534718) (lf 999906875724660804) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1008911880453062808) (lf 123157785346106) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35737953509409) (lf 806222408020246540) (lf 35737953509409) (lf 35737953509409)) (node (lf 132506789404901) (lf 9445732841830971326476) (lf 132506789404901) (lf 132506789404901)) (lf 3260687))) (node (node (node (lf 900812294652502150) (lf 3211625) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11142328850567662002214) (lf 9297933718055750565916) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449862223) (lf 655411) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363565) (lf 8191147086930162090010) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2214797321) (lf 963856091493089308) (lf 2214797321) (lf 2214797321)) (node (lf 1466535) (lf 131954818482216) (lf 1466535) (lf 1466535)) (node (lf 6510256157) (lf 8190993954647226564616) (lf 6510256157) (lf 6510256157)) (node (lf 136905641238713) (lf 127555160834096) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122606352326807) (lf 126454307012636) (lf 122606352326807) (lf 122606352326807)) (node (lf 95509714830349899919622172) (lf 1135030264822464608) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15772442787) (lf 7231817308207136849932) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841377) (lf 1153043558988234832) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125356406571170) (lf 15302459492) (lf 125356406571170) (lf 125356406571170)) (node (lf 106115288670369) (lf 999897532962947084) (lf 106115288670369) (lf 106115288670369)) (node (lf 8855486620552901755048) (lf 87970459942926) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440941))) (node (node (node (lf 112161729912970) (lf 3408249) (lf 112161729912970) (lf 112161729912970)) (node (lf 35737416622125) (lf 9150422815860589019164) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 882803945067020336) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 1062934181703188506) (lf 2023669) (lf 2023669))) (node (node (lf 102815008792731) (lf 1135001673426501676) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825541145) (lf 9297996777246626889772) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424395685918) (lf 6936696422425988169736) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816731) (lf 140750642741316) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140077751713934) (lf 123156577386536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7084401006900703232156) (lf 9298194964217533874272) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789637) (lf 103363488743436) (lf 15369789637) (lf 15369789637)) (lf 141304224751809)) (node (node (lf 1384489) (lf 136354475212896) (lf 1384489) (lf 1384489)) (node (lf 1459221259480481796) (lf 1112516660839645198) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68726792478821) (lf 129751902421006) (lf 68726792478821) (lf 68726792478821)) (lf 3424567))))) (node (node (node (node (node (lf 155653) (lf 3277117) (lf 155653) (lf 155653)) (node (lf 10920940896786848227366) (lf 139653278580836) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 125908377247941) (lf 1153057303823384590) (lf 125908377247941) (lf 125908377247941)) (node (lf 1639378441399517228) (lf 8191147080333092323342) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 9961593105863866925062) (lf 3539325) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1369129474381430828) (lf 1026930676673052700) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 981902380739747986) (lf 1071960077420576828) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2056439) (lf 8707908122574102265882) (lf 2056439) (lf 2056439))) (node (node (lf 6862900449933387776138) (lf 1116998270033264704) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622745) (lf 131954818514988) (lf 12416622745) (lf 12416622745)) (node (lf 123710025097375) (lf 9445453616455050592264) (lf 123710025097375) (lf 123710025097375)) (node (lf 2072701) (lf 17180917840) (lf 2072701) (lf 2072701))) (node (node (lf 35736342749209) (lf 138549740404776) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808193998979228) (lf 9372063005305799114848) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15638241477) (lf 129751768203276) (lf 15638241477) (lf 15638241477)) (lf 141303956250817))) (node (node (node (lf 4630618117) (lf 3260747) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160329) (lf 9150548914451132366872) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490495625) (lf 10738393120) (lf 13490495625) (lf 13490495625)) (node (lf 8855504637150434525356) (lf 1071934784022380558) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147957907) (lf 12483387450) (lf 12147957907) (lf 12147957907)) (node (lf 1080969475564880040) (lf 9298167905236374257692) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8120885333) (lf 140749501890640) (lf 8120885333) (lf 8120885333)) (node (lf 8389566517) (lf 8707655924293503942688) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805813403) (lf 136355549110392) (lf 10805813403) (lf 10805813403)) (node (lf 138001528610971) (lf 9297996781644673400884) (lf 138001528610971) (lf 138001528610971)) (node (lf 6510338081) (lf 999873890375827464) (lf 6510338081) (lf 6510338081)) (node (lf 9445872513900345131196) (lf 8781532981377116962864) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 123705863954585) (lf 126455514972206) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325179) (lf 846775145363636232) (lf 17114325179) (lf 17114325179)) (node (lf 16040911075) (lf 8707745985290935238668) (lf 16040911075) (lf 16040911075)) (lf 3227913))) (node (node (node (lf 9740061028098481635332) (lf 3293533) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906349229) (lf 9297915703657241051164) (lf 15906349229) (lf 15906349229)) (node (lf 1794187) (lf 1153009474127421472) (lf 1794187) (lf 1794187)) (node (lf 140203907735759) (lf 103364428267546) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671562903) (lf 17046790270) (lf 10671562903) (lf 10671562903)) (node (lf 16443187381) (lf 131954818400286) (lf 16443187381) (lf 16443187381)) (node (lf 745499) (lf 6936606350433440595976) (lf 745499) (lf 745499)) (node (lf 1040503) (lf 8560289137286418513952) (lf 1040503) (lf 1040503))) (node (node (lf 18144022421519) (lf 92369446043676) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860061) (lf 9150593972437638709312) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490593) (lf 7231763265011608305676) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358756543) (lf 8560289157077627813956) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15369314467) (lf 139650460008506) (lf 15369314467) (lf 15369314467)) (node (lf 96718788228421268019740704) (lf 1112477078286237708) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835915945) (lf 9445804899425009385484) (lf 136904835915945) (lf 136904835915945)) (lf 3326235))) (node (node (node (lf 1155211) (lf 3260781) (lf 1155211) (lf 1155211)) (node (lf 131404458762415) (lf 6862999529118679597084) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695887) (lf 14899634270) (lf 1695887) (lf 1695887)) (node (lf 141303419347177) (lf 8560136011600552755226) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10805780617) (lf 131951864864796) (lf 10805780617) (lf 10805780617)) (node (lf 1368215) (lf 1080987067146305576) (lf 1368215) (lf 1368215)) (node (lf 1567320846489042972) (lf 5903651732698609958920) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 1121531563521933496) (lf 12617121852) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606218076311) (lf 116558836432926) (lf 122606218076311) (lf 122606218076311)) (node (lf 103916399665325) (lf 136355549610104) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930430971973) (lf 8781343810401557757964) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889590881) (lf 1153052355081388112) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6912598055) (lf 17047289982) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595545776) (lf 1153057303689166860) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449976939) (lf 8191075022739054264334) (lf 7449976939) (lf 7449976939)) (lf 3211569)))) (node (node (node (node (lf 548871) (lf 3440961) (lf 548871) (lf 548871)) (node (lf 97318121824393) (lf 17047617662) (lf 97318121824393) (lf 97318121824393)) (node (lf 125358554316997) (lf 846775146571595802) (lf 125358554316997) (lf 125358554316997)) (node (lf 139104396091621) (lf 7231970431693979353102) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927828394254614662) (lf 3441023) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132503030849709) (lf 1135017067730141212) (lf 132503030849709) (lf 132503030849709)) (node (lf 958549) (lf 107764152664132) (lf 958549) (lf 958549)) (node (lf 2056371) (lf 96767761055776) (lf 2056371) (lf 2056371))) (node (node (lf 8043618172539877081226) (lf 123158724870155) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 9371909854331165917228) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612319) (lf 9127460872) (lf 140202699612319) (lf 140202699612319)) (node (lf 8658067517) (lf 140752387571806) (lf 8658067517) (lf 8658067517))) (node (node (lf 53328528777241) (lf 105564659515436) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592287) (lf 1117024664419237990) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 792710505600253964) (lf 16443547845) (lf 16443547845)) (lf 9482770506747171700928))) (node (node (node (lf 2617319431) (lf 3244369) (lf 2617319431) (lf 2617319431)) (node (lf 59927477755949) (lf 7895918118056491204636) (lf 59927477755949) (lf 59927477755949)) (node (lf 745551) (lf 846764694902824992) (lf 745551) (lf 745551)) (node (lf 1957999) (lf 8781650056275731136526) (lf 1957999) (lf 1957999))) (node (node (lf 14295670931) (lf 1638467) (lf 14295670931) (lf 14295670931)) (node (lf 417827) (lf 9150611967044938924060) (lf 417827) (lf 417827)) (node (lf 8120885273) (lf 1112518865231642718) (lf 8120885273) (lf 8120885273)) (node (lf 16980582645) (lf 8560136014899087638560) (lf 16980582645) (lf 16980582645))) (node (node (lf 12684861595) (lf 139654083993726) (lf 12684861595) (lf 12684861595)) (node (lf 1126003273486450842) (lf 9298167918430513791028) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329681) (lf 1152996279988125704) (lf 70925010329681) (lf 70925010329681)) (node (lf 1153060609204256956) (lf 8707863098672456384560) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 123708011454621) (lf 105565196386356) (lf 123708011454621) (lf 123708011454621)) (node (lf 9371810785588751483038) (lf 98415418146824) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 66527500755045) (lf 1044912086343876620) (lf 66527500755045) (lf 66527500755045)) (lf 3195149))) (node (node (node (lf 1188972293469052932) (lf 3318163) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1433647) (lf 900814493943431196) (lf 1433647) (lf 1433647)) (node (lf 13758931085) (lf 12617932860) (lf 13758931085) (lf 13758931085)) (node (lf 9372026984762366017742) (lf 127553684439066) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429642899) (lf 1008889885857701912) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 900822191330246696) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 8781280757807751200776) (lf 14967070875) (lf 14967070875)) (node (lf 2089207) (lf 8707908125872637149216) (lf 2089207) (lf 2089207))) (node (node (lf 52231030431759) (lf 102265050841116) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738221912093) (lf 1135039060378615872) (lf 35738221912093) (lf 35738221912093)) (node (lf 17181712544) (lf 8707502790911056789516) (lf 17181712544) (lf 17181712544)) (node (lf 9445881521099734106334) (lf 8781695121958818873412) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12148121769) (lf 16107700288) (lf 12148121769) (lf 12148121769)) (node (lf 141300197744801) (lf 16577036300) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835899593) (lf 7231817309306648477710) (lf 136904835899593) (lf 136904835899593)) (lf 3211553))) (node (node (node (lf 24740957888517) (lf 3309935) (lf 24740957888517) (lf 24740957888517)) (node (lf 855780697969049742) (lf 7084387479601361141788) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 184724396580942) (lf 15570722920) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153054011731837160) (lf 8191237158922709663770) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 828750302635278472) (lf 1134993976845107230) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515577) (lf 8264925065921484406828) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 693629114774667272) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833403) (lf 130854501072956) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606218043535) (lf 139648580960286) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021021) (lf 9150593983432754987092) (lf 139100906021021) (lf 139100906021021)) (node (lf 13134604255219359170628) (lf 6936696424625011425292) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 14167680481138641207360)) (node (node (lf 15503532199) (lf 139652204838996) (lf 15503532199) (lf 15503532199)) (node (lf 9445602263833815416992) (lf 12013649934) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040960235) (lf 9445453619753585475598) (lf 16040960235) (lf 16040960235)) (lf 3375413)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 11879653513) (lf 1080949682676662296) (lf 11879653513) (lf 11879653513)) (node (lf 15503794311) (lf 84667764465690) (lf 15503794311) (lf 15503794311)) (node (lf 139104396091565) (lf 8781496933888400261134) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 10201686040) (lf 1204243) (lf 1204243)) (node (lf 106114751766697) (lf 9298113862040845713436) (lf 106114751766697) (lf 106114751766697)) (node (lf 1761367) (lf 1112511166905303108) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 122056528871456) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214830107) (lf 138551888011388) (lf 2214830107) (lf 2214830107)) (node (lf 9150449853405299277976) (lf 9371954890327439704108) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371954918371161194654) (lf 130851011411976) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768237) (lf 130857722298476) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10625756950164884652056) (lf 125355869110316) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341871) (lf 2023475) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798886) (lf 8781442889593360089100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 9482761497348356702400))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865974057410572) (lf 6862945485923151052828) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1695949) (lf 87968916832288) (lf 1695949) (lf 1695949)) (node (lf 13503516619794991923246) (lf 9445795893325266255886) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295670941) (lf 15033524320) (lf 14295670941) (lf 14295670941)) (node (lf 1466531) (lf 9298194926834138529820) (lf 1466531) (lf 1466531)) (node (lf 8120967193) (lf 1071984262649856104) (lf 8120967193) (lf 8120967193)) (node (lf 16980549861) (lf 8191237162221244547104) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914654638221) (lf 85772107743256) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026797) (lf 1035937877941076026) (lf 35738222026797) (lf 35738222026797)) (node (lf 794657) (lf 8707908112678497615880) (lf 794657) (lf 794657)) (node (lf 115457138711704186634747966) (lf 8707746011679214305340) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8265006124671624773784) (lf 138550545711156) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738221944865) (lf 1112518859460280328) (lf 35738221944865) (lf 35738221944865)) (node (lf 1621353597059760168) (lf 8560289126291302236172) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3326221))) (node (node (node (lf 92369178402950) (lf 3359079) (lf 92369178402950) (lf 92369178402950)) (node (lf 61026049777679) (lf 8486276978811053899804) (lf 61026049777679) (lf 61026049777679)) (node (lf 6376005711) (lf 13154803780) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762097385646) (lf 6936768489915630878746) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7895918115861830975622) (lf 864776899690758172) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 1008916278968844328) (lf 1515671) (lf 1515671)) (node (lf 6107602973) (lf 78074452492296) (lf 6107602973) (lf 6107602973)) (node (lf 8658034793) (lf 107763951239216) (lf 8658034793) (lf 8658034793))) (node (node (lf 105014166282395) (lf 117658213859356) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810925) (lf 1117010368754810966) (lf 68723570810925) (lf 68723570810925)) (node (lf 15369789603) (lf 84671790792716) (lf 15369789603) (lf 15369789603)) (node (lf 9408965512754617893054) (lf 1044957166320730192) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 98967590600866) (lf 14228717652) (lf 98967590600866) (lf 98967590600866)) (node (lf 106115557105825) (lf 882803942651101196) (lf 106115557105825) (lf 106115557105825)) (node (lf 132506789159081) (lf 8707556835206096961550) (lf 132506789159081) (lf 132506789159081)) (lf 3375401))) (node (node (node (lf 9887652997285959254020) (lf 3539315) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 8412553052910864777244) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 184724396580942) (lf 16577822828) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153054011597586608) (lf 9445615755937240875034) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 85232590957988797898440714) (lf 837764098019508268) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362543145) (lf 8264952087519248678956) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664186958) (lf 9445426594857286320136) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599003) (lf 127556503011396) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843104918) (lf 102265856147496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472877) (lf 9150593984532266614870) (lf 139101174472877) (lf 139101174472877)) (node (lf 15638241507) (lf 8781370831999322030092) (lf 15638241507) (lf 15638241507)) (lf 141304358969537)) (node (node (lf 15503581351) (lf 125359358771296) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 882783596854009870) (lf 1613893) (lf 1613893)) (node (lf 16846282987) (lf 9530114062) (lf 16846282987) (lf 16846282987)) (lf 3522869)))) (node (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 15637749897) (lf 7896161310237346398232) (lf 15637749897) (lf 15637749897)) (node (lf 126457663258758) (lf 1112516661644951578) (lf 126457663258758) (lf 126457663258758)) (node (lf 130307497500845) (lf 8707745986390446866446) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403111059) (lf 11543863340) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544936) (lf 9371909845535072895004) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430134423) (lf 135805256138832) (lf 14430134423) (lf 14430134423)) (node (lf 8121131093) (lf 140748226822176) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537319477261) (lf 131956428505155) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178124558541550665754) (lf 8265006131814288850990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 8560136001704948105224) (lf 1843297) (lf 1843297)) (node (lf 141304224719037) (lf 882802289357127728) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88521357631641) (lf 98967723868206) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575583) (lf 806229004821676040) (lf 12953575583) (lf 12953575583)) (node (lf 15638257891) (lf 8781496932788888633356) (lf 15638257891) (lf 15638257891)) (lf 3547567))) (node (node (node (lf 1171591) (lf 3178845) (lf 1171591) (lf 1171591)) (node (lf 103915728511117) (lf 8412471988117571960860) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794255) (lf 1062937480237834272) (lf 1794255) (lf 1794255)) (node (lf 140203907735787) (lf 720660608143589402) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 116560313417874) (lf 1966219) (lf 116560313417874) (lf 116560313417874)) (node (lf 1387172460663054386) (lf 9298275991627431346204) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1794139) (lf 5239505895649074839560) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 1044923081460154400) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022454295) (lf 13423018008) (lf 18144022454295) (lf 18144022454295)) (node (lf 33539064504349) (lf 9298167921729048674362) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838161) (lf 5903597691702104670220) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985967) (lf 1044942872669454404) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1368227) (lf 125356808634426) (lf 1368227) (lf 1368227)) (node (lf 70922862534705) (lf 639588120886624268) (lf 70922862534705) (lf 70922862534705)) (node (lf 128108608659657) (lf 8781695091172493295628) (lf 128108608659657) (lf 128108608659657)) (lf 3326223))) (node (node (node (lf 109962438312073) (lf 3309929) (lf 109962438312073) (lf 109962438312073)) (node (lf 11142328850567594819598) (lf 9371720694350722990108) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6375989263) (lf 1466448) (lf 6375989263) (lf 6375989263)) (node (lf 132507192107185) (lf 8560081968405024210970) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3825410057) (lf 1008892087766876188) (lf 3825410057) (lf 3825410057)) (node (lf 1466519) (lf 1117002670025932840) (lf 1466519) (lf 1466519)) (node (lf 8389402653) (lf 8559928836122088685576) (lf 8389402653) (lf 8389402653)) (node (lf 141303956185273) (lf 129754184122416) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 105014166282383) (lf 16107405340) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187765) (lf 1035953272043389028) (lf 106115557187765) (lf 106115557187765)) (node (lf 1053968771944571042) (lf 693631313797922828) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70927023841345) (lf 1062977062656868432) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125356406571176) (lf 15436677222) (lf 125356406571176) (lf 125356406571176)) (node (lf 141300197695665) (lf 1112511163147206668) (lf 141300197695665) (lf 141300197695665)) (node (lf 9150634525732254580904) (lf 6493974567954688507918) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359023))) (node (node (node (lf 918828892453707914) (lf 3449251) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 35737416622121) (lf 9297996768450533867548) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 135801497845808) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 1071941381092147226) (lf 2056437) (lf 2056437))) (node (node (lf 120407194837147) (lf 1135006071473012788) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639529) (lf 900825490133614636) (lf 8120639529) (lf 8120639529)) (node (lf 123710025195735) (lf 8191075019440519381000) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114816699) (lf 14898937936) (lf 17114816699) (lf 17114816699))) (node (node (lf 1318945) (lf 125355600674856) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697964) (lf 1117024664016584800) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307766132933) (lf 107761535320076) (lf 130307766132933) (lf 130307766132933)) (lf 141304224686305)) (node (node (lf 57727112241161) (lf 138553498501216) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940565910645915652) (lf 1062947927880466446) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 59930565189677) (lf 130851414065166) (lf 59930565189677) (lf 59930565189677)) (lf 3473719))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 11879653543) (lf 16108011622) (lf 11879653543) (lf 11879653543)) (node (lf 116561924391109) (lf 10335182874) (lf 116561924391109) (lf 116561924391109)) (node (lf 13429788191944845590572) (lf 8560081961807954444302) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961593105864873598986) (lf 3359103) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1369129474381430824) (lf 1035937875927810076) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1744981) (lf 1071960073394044988) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 8781695098869074690074) (lf 2023635) (lf 2023635))) (node (node (lf 8043492070650799079562) (lf 1135012668542779456) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 1135017068803883052) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 96766150443016) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389615725) (lf 127558247841886) (lf 8389615725) (lf 8389615725))) (node (node (lf 53328528793625) (lf 139649252048936) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564735) (lf 9372081019704308629600) (lf 1564735) (lf 1564735)) (node (lf 134706081079493) (lf 130851279847436) (lf 134706081079493) (lf 134706081079493)) (lf 141303956119745))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123400) (lf 1080987066072563736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15638012041) (lf 16577200160) (lf 15638012041) (lf 15638012041)) (node (lf 9298240007368015970476) (lf 1152999578523009038) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295441555) (lf 12886040640) (lf 14295441555) (lf 14295441555)) (node (lf 1080969475564863656) (lf 9371954881531346681884) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5839167513) (lf 140746079264848) (lf 5839167513) (lf 5839167513)) (node (lf 7852564565) (lf 8781442900588476366880) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521223397517) (lf 138554572242955) (lf 88521223397517) (lf 88521223397517)) (node (lf 855787295844221082) (lf 8265006135112823734324) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338129) (lf 1044909887320621064) (lf 6510338129) (lf 6510338129)) (node (lf 1153060609606975676) (lf 999895880608383024) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 123708011454623) (lf 16107552814) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819226783) (lf 1112492471180820488) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 8781532961585907662860) (lf 16040911015) (lf 16040911015)) (lf 3260681))) (node (node (node (lf 1188963496369373188) (lf 3342685) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15906218125) (lf 6641602571436743295004) (lf 15906218125) (lf 15906218125)) (node (lf 1925259) (lf 11811577904) (lf 1925259) (lf 1925259)) (node (lf 140203907735727) (lf 107762474844186) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268893319) (lf 702645114081869848) (lf 10268893319) (lf 10268893319)) (node (lf 1548469) (lf 900814494748737576) (lf 1548469) (lf 1548469)) (node (lf 6376087579) (lf 630578719991365640) (lf 6376087579) (lf 6376087579)) (node (lf 974951) (lf 8707863089876363362336) (lf 974951) (lf 974951))) (node (node (lf 52229017165839) (lf 94568469331996) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977645) (lf 9298167925027583557696) (lf 35738221977645) (lf 35738221977645)) (node (lf 17181712606) (lf 639588118269378572) (lf 17181712606) (lf 17181712606)) (node (lf 140204578824415) (lf 8707863109667572662340) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 12148121763) (lf 13423345728) (lf 12148121763) (lf 12148121763)) (node (lf 106115691421857) (lf 9395658764) (lf 106115691421857) (lf 106115691421857)) (node (lf 136905372803301) (lf 84671925010446) (lf 136905372803301) (lf 136905372803301)) (lf 3359007))) (node (node (node (lf 1171595) (lf 3309933) (lf 1171595) (lf 1171595)) (node (lf 131403519221903) (lf 7084360458003596869660) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845519) (lf 14899142750) (lf 16040845519) (lf 16040845519)) (node (lf 132507057856689) (lf 8707709964190497603610) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416458905) (lf 1116978478823964700) (lf 12416458905) (lf 12416458905)) (node (lf 2023591) (lf 1080989266169593896) (lf 2023591) (lf 2023591)) (node (lf 1567320846086340636) (lf 84671522357256) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 1153058410315186360) (lf 122058407919676) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 105014032031887) (lf 117658348077086) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 1135043458961997944) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280644) (lf 9445426597056309575692) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70926889590849) (lf 8707908159957497610334) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11342766243) (lf 123159530176596) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595545760) (lf 806229005224329230) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742819) (lf 8560009904213916385294) (lf 7315742819) (lf 7315742819)) (lf 3260721)))) (node (node (node (node (lf 548883) (lf 3522881) (lf 548883) (lf 548883)) (node (lf 128104984289447) (lf 138555109113976) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503843529) (lf 1112492472388780058) (lf 15503843529) (lf 15503843529)) (node (lf 132507057823949) (lf 8191201123528620867598) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 927837190347636870) (lf 3539327) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 106114751783081) (lf 8412670146501176623132) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916741) (lf 107760126132292) (lf 14295916741) (lf 14295916741)) (node (lf 1859795) (lf 103364830920736) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 123158724870211) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 1080987067414741036) (lf 12416524441) (lf 12416524441)) (node (lf 140202699579551) (lf 122054918258696) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389566573) (lf 129757942218856) (lf 8389566573) (lf 8389566573))) (node (node (lf 53330676293661) (lf 13423181868) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523358271) (lf 1135043461646352504) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041039229124) (lf 8191147079233580695564) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 9482770506747171569856))) (node (node (node (lf 1543626759) (lf 3260753) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416781) (lf 8264852999531353325596) (lf 59926672416781) (lf 59926672416781)) (node (lf 876623) (lf 846764698862321696) (lf 876623) (lf 876623)) (node (lf 69826438324271) (lf 8707908115977032499214) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147990681) (lf 14228217940) (lf 12147990681) (lf 12147990681)) (node (lf 417811) (lf 9298185919634883772444) (lf 417811) (lf 417811)) (node (lf 8120967253) (lf 1062977062656868403) (lf 8120967253) (lf 8120967253)) (node (lf 16712114405) (lf 8707709967489032486944) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914386186381) (lf 1135043454868357240) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126004372998078618) (lf 1135039059573309492) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332689952801) (lf 8707863076682223829000) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089087) (lf 8781650074967428808752) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454617) (lf 13423247412) (lf 123708011454617) (lf 123708011454617)) (node (lf 1581121) (lf 74774777298952) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 1062926485121794060) (lf 57731273498665) (lf 57731273498665)) (lf 3244301))) (node (node (node (lf 92919001325703) (lf 3514795) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189316623) (lf 7822194192156302082076) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480269) (lf 12617441340) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762366017710) (lf 129752707727386) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671546503) (lf 756690508633669660) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 9297996775047603634216) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 9445363544462503018504) (lf 14698569883) (lf 14698569883)) (node (lf 2023655) (lf 8781695102167609573408) (lf 2023655) (lf 2023655))) (node (node (lf 86441664369572614550798358) (lf 105563585773596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311917) (lf 1144046259633373248) (lf 68723839311917) (lf 68723839311917)) (node (lf 1859683) (lf 8781289767206029213708) (lf 1859683) (lf 1859683)) (node (lf 9445881521099734106302) (lf 8781713136357328388164) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15369347241) (lf 136352327729216) (lf 15369347241) (lf 15369347241)) (node (lf 106115557171377) (lf 1112485874379390988) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904835899561) (lf 693632413309550606) (lf 136904835899561) (lf 136904835899561)) (lf 3244321))) (node (node (node (lf 1206980094170578948) (lf 3482023) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071961176731410598) (lf 900822190524940316) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 184724396580942) (lf 15570231400) (lf 184724396580942) (lf 184724396580942)) (node (lf 1085498367919587504) (lf 8560172040397571784730) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269787) (lf 1144001176099864606) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 6862999537914772619308) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 8191047997842755108872) (lf 53332690001951) (lf 53332690001951)) (node (lf 8255266875) (lf 140750105870396) (lf 8255266875) (lf 8255266875))) (node (node (lf 122608365592719) (lf 94569274638376) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138605) (lf 1080990368634028116) (lf 106115557138605) (lf 106115557138605)) (node (lf 13134604257418382426180) (lf 720652911562194956) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 141304359002361)) (node (node (lf 11745419427) (lf 123159664394326) (lf 11745419427) (lf 11745419427)) (node (lf 565315) (lf 16577052686) (lf 565315) (lf 565315)) (node (lf 15906726115) (lf 96766553096206) (lf 15906726115) (lf 15906726115)) (lf 3391797)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 963880281621315608) (lf 15637815465) (lf 15637815465)) (node (lf 15503908999) (lf 98416626106394) (lf 15503908999) (lf 15503908999)) (node (lf 132507057627309) (lf 882783597659455502) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237139) (lf 10470121500) (lf 1237139) (lf 1237139)) (node (lf 132503030833321) (lf 8265105201110486532124) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376054867) (lf 1044942877702815812) (lf 6376054867) (lf 6376054867)) (node (lf 2007157) (lf 127554087092256) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025421) (lf 1008922874092453972) (lf 33537051025421) (lf 33537051025421)) (node (lf 1531963) (lf 1117024660526923820) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161129118) (lf 792708306576998408) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224768189) (lf 140753327095916) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10625756967207516225564) (lf 16107536428) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341855) (lf 1112466082901360648) (lf 8523341855) (lf 8523341855)) (node (lf 13208400238713586335782) (lf 7231970430594467725324) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3252619))) (node (node (node (lf 1122439) (lf 3211609) (lf 1122439) (lf 1122439)) (node (lf 12685025453) (lf 900812294920142876) (lf 12685025453) (lf 12685025453)) (node (lf 1794253) (lf 1044923081459916832) (lf 1794253) (lf 1794253)) (node (lf 13503584176538449985582) (lf 9445804900524521013262) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 98966516727954) (lf 15033172035) (lf 98966516727954) (lf 98966516727954)) (node (lf 1466515) (lf 1117024659453181980) (lf 1466515) (lf 1466515)) (node (lf 1549291054145634328) (lf 1112519965414375528) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980549845) (lf 8707745996286051516448) (lf 16980549845) (lf 16980549845))) (node (node (lf 12684861581) (lf 94568200896536) (lf 12684861581) (lf 12684861581)) (node (lf 35738222026781) (lf 131954818629690) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657838161) (lf 8781695088973470040072) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711704186634616894) (lf 8781532987974186729532) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1008911880453079196) (lf 105565599039546) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 70922862567473) (lf 1153057303420731400) (lf 70922862567473) (lf 70922862567473)) (node (lf 1621361843598311464) (lf 8707863078881247084556) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3162383))) (node (node (node (lf 109961364447366) (lf 3408231) (lf 109961364447366) (lf 109961364447366)) (node (lf 61027123585039) (lf 1080958479038251036) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449747535) (lf 13154312260) (lf 7449747535) (lf 7449747535)) (node (lf 9372022478413690945710) (lf 7231916395095520575514) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1253401) (lf 109961632899100) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 1026930677478359080) (lf 2023609) (lf 2023609)) (node (lf 8389353501) (lf 6936615357632695353352) (lf 8389353501) (lf 8389353501)) (node (lf 113643749955258445950943288) (lf 11811815472) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122606352326811) (lf 123155772080156) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810909) (lf 131956429357152) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772475619) (lf 6493947545257412608012) (lf 15772475619) (lf 15772475619)) (node (lf 2105473) (lf 1062971565098647632) (lf 2105473) (lf 2105473))) (node (node (lf 125355869667490) (lf 14362935382) (lf 125355869667490) (lf 125355869667490)) (node (lf 141300197728433) (lf 98415686582284) (lf 141300197728433) (lf 141300197728433)) (node (lf 136904835670185) (lf 8781343811501069385742) (lf 136904835670185) (lf 136904835670185)) (lf 3457321))) (node (node (node (lf 94568470126730) (lf 3252619) (lf 94568470126730) (lf 94568470126730)) (node (lf 1450033) (lf 8486340029205837201436) (lf 1450033) (lf 1450033)) (node (lf 22549364817) (lf 15972810803) (lf 22549364817) (lf 22549364817)) (node (lf 958563) (lf 999883785980477466) (lf 958563) (lf 958563))) (node (node (lf 85232590957989897410068490) (lf 1008900883859898412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543129) (lf 9297969755648862617644) (lf 4362543129) (lf 4362543129)) (node (lf 105784551419033653416149022) (lf 87970057289736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980598971) (lf 129755526299716) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627843104910) (lf 105564391079976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472861) (lf 1080989269927690336) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681093) (lf 9445453618654073847820) (lf 130307497681093) (lf 130307497681093)) (lf 141304358904001)) (node (node (lf 15503515783) (lf 126458870415456) (lf 15503515783) (lf 15503515783)) (node (lf 1459221260487139394) (lf 882803942785318926) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1126030764565946594) (lf 122055320911886) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3359031)))) (node (node (node (node (lf 89070240874630) (lf 3162443) (lf 89070240874630) (lf 89070240874630)) (node (lf 101716705222793) (lf 8265096191712208519192) (lf 101716705222793) (lf 101716705222793)) (node (lf 126458200129670) (lf 1062947928685772826) (lf 126458200129670) (lf 126458200129670)) (node (lf 139104127393965) (lf 8781532962685419290638) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161207443) (lf 11678081070) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320616) (lf 8486511165991677591580) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967038103) (lf 129754385449040) (lf 14967038103) (lf 14967038103)) (node (lf 8121131061) (lf 792721500716531744) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214830093) (lf 1117015862219309152) (lf 2214830093) (lf 2214830093)) (node (lf 105016045559963) (lf 1117024660661141550) (lf 105016045559963) (lf 105016045559963)) (node (lf 794719) (lf 882780299124572168) (lf 794719) (lf 794719)) (node (lf 141304224653501) (lf 8191237171017337569328) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 106113677910173) (lf 13423198254) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114341567) (lf 1112473779482869768) (lf 17114341567) (lf 17114341567)) (node (lf 16040927463) (lf 882782498147827724) (lf 16040927463) (lf 16040927463)) (lf 3383707))) (node (node (node (lf 1237127) (lf 3195229) (lf 1237127) (lf 1237127)) (node (lf 130304812916909) (lf 8486258964412544385052) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925327) (lf 1062937480976498720) (lf 1925327) (lf 1925327)) (node (lf 132507192090799) (lf 8560009910810986151962) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 116560313417880) (lf 1966147) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685090997) (lf 7895981169550786134046) (lf 12685090997) (lf 12685090997)) (node (lf 778331) (lf 5682227753418909384712) (lf 778331) (lf 778331)) (node (lf 16443416757) (lf 1062937480238071840) (lf 16443416757) (lf 16443416757))) (node (node (lf 18144022454287) (lf 123155503644696) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 9298194943326812946490) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510223393) (lf 78074720927756) (lf 6510223393) (lf 6510223393)) (node (lf 141304358985951) (lf 1062957271447371844) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1859747) (lf 16107651130) (lf 1859747) (lf 1859747)) (node (lf 70922862469153) (lf 1112467182681440268) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608659625) (lf 9445777877827245113356) (lf 128108608659625) (lf 128108608659625)) (lf 3162395))) (node (node (node (lf 106507) (lf 3178861) (lf 106507) (lf 106507)) (node (lf 97318524477583) (lf 900815593455075356) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731087) (lf 974928) (lf 7449731087) (lf 7449731087)) (node (lf 141303419363561) (lf 8707655920994969059354) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10805780631) (lf 1008892084880957468) (lf 10805780631) (lf 10805780631)) (node (lf 1564839) (lf 7896161319033439420456) (lf 1564839) (lf 1564839)) (node (lf 8389304349) (lf 8707502788712033533960) (lf 8389304349) (lf 8389304349)) (node (lf 1153058410315284712) (lf 130853695766576) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122606352326799) (lf 136349911810076) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187757) (lf 131956697792612) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 8191048000041778364428) (lf 1876069) (lf 1876069)) (node (lf 70927023808609) (lf 1071984262045827152) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1368103) (lf 1966280) (lf 1368103) (lf 1368103)) (node (lf 141300197695649) (lf 1112516660705427468) (lf 141300197695649) (lf 141300197695649)) (node (lf 9150666052579047833768) (lf 6936696425724523053070) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440943))) (node (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 35737416605737) (lf 9298023790048298139676) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698602707) (lf 1112518862144634928) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 1153006175592775706) (lf 2007267) (lf 2007267))) (node (node (lf 120409073885339) (lf 1135009370007896122) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639513) (lf 8265006130714777223212) (lf 8120639513) (lf 8120639513)) (node (lf 123710025195679) (lf 8560009900915381501960) (lf 123710025195679) (lf 123710025195679)) (node (lf 16846250171) (lf 15570108496) (lf 16846250171) (lf 16846250171))) (node (node (lf 18144022470681) (lf 126455112319016) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401697948) (lf 1135039062526099552) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15906709733) (lf 9395896332) (lf 15906709733) (lf 15906709733)) (lf 141304224686273)) (node (node (lf 57727649128457) (lf 139653010145376) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747322053) (lf 1071955127135223822) (lf 117111747322053) (lf 117111747322053)) (node (lf 68726792478765) (lf 140747018862606) (lf 68726792478765) (lf 68726792478765)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p38752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c06281710746229437686c50316230c1c382e302e613ac1b68737110e416444488971012410a1b6c75720aa40a20c2c0c306da229c770818b088a11044758e050a3623143b086d1030a230482a88c291d723bc476876111d61b2c82a818486db030c2228441205e229c0c28757031605f4034806511324084461838d02720db43bc80b1015e0cc445288c1115e228417c869d1ede3ffc15d40c38316030c4618771209d41561898f98a05f145c72d48b180d2019c1ce80d102e1030e06188a68317062c45a902f20aa22c444a5055a0b602c482a4e5b82fa01a403381731cb522c6033817d00d2061c44c839d02e2034425588b0a0b7416444b5055831622d426c88aea05f062c0be88b5114e1da4061902f0322063c44a9055112d062e0c5904ea0af12b4458418b8316415c453505980d2019408a811f1aad415e3c488bc863b0aac18e503f80d2019c80ec2d505a205c2355c06900ce40fa0c5c17d03163b843ae86ab203a2312355c6ab1131062e3ab86ab02fa01a40328067113240740b984eb118a1b143749057071e1cdc44a888703160bdc4448897101204e419883c0a0af231437486c500d205f4033817309d603140b883870746229482a873705560ce444b888b1106200408a831ca0ab01a403380c502e20e1c0b984eb118a410c36286e90e6e414e40490519112221a355c3af02fa01a4032813b071a413c3ab8185204204e419880af0162228445782ef0d560aec7ff83c0a09f05f42a64e5b913238160348067209e396c09f8e04a09f01a40338143028e3722482c1771209413636583110dc1412e263814901e5412617083eaa08f06b41f45045a06601c2821c06900ce0314057817111420e8c1ce88a51ede229a40ac881102941067eb83faa07f0e741f582d502e140f67c287aaa0770fbc81ac025206a01ba7e4c5d71f9140e625a8894a06f0fbc038903587f240ce3da8807103940c6424887f1051203e40788111109030e0be80690036004c2208067205e05cc28783ab02e2030c45a8191112940be44c81891169061644c818511291fc643e87f08fff22243ff502d874e09b2810c897204222621b3c3671fdd339608c8ce4a05709ec44f5029914e23043b088c4a04f0e6c0f4828f04d9409636585cf0dc13ff63658ffca02f07a4136501587521942481c91b124a1dac4814fc780ca40527c9c309073e0a6c1f247f58fea3f1a496c91b0ebe24b2491c205059a3e4c3ea47f5a02e248a3cec79d0fe90aee15482baa0471b34378874ca04306044534ffb835a01a40328ffaa03f1834394492992521d9c481486f91861d9c45347d790de1f5a80ec06900ce141c0b9501b8c2a1ca2491c9090ed6248a80cc6b50e4d405e3af87611201400e03482b32005405630a824a8ecb1fbc43d417782ee24843b3890082ef1d943b5890682e705cc1708176a0270654808c7ad201f22043e6500d8d6a18342c786890e45402e35c8726a0131ae43788726a00f1e7440750058aa6163a801c399064d21664378858a0031b2c35983070dc13ffe40587ef91061fba7cac6fd0ea11fde17882a903fa3e5415e479f8f3e1fdc1664855911221527fec6ad0dc13fee1bb81389ff31a341754ff78de21a527fac0d505d524c615986cd0dfa1a5247ec347069e23f2497c92f12621d744824ff384623b4a7f8c6eb06370aac18d42738ed224ba138c27105be09ca396c1bd03f11ca6396867d0e513fbe15986f706593fb636880c908f212827f5c6cb0d5e28825c8c2b3064d2e3e3658b8e95bf1adc39545598d962b7a1f6c6cf03e215642d443e987da0b441f44b8f86221ac43724b4b96962e3c3ae8b909fd302640834fe78d76163a7f2c30f044d3f8e0768fe1826201e603280789fbf03b40b082ea9fbb0c2c0d180ec90bb0f741e582ea8f331e6442e4fdb80ca091c227807a9fb33eb47d78fd790c6205e43b88169fab0c241138fd385be0f927e8c30d0dcd20de40a8881106d3f3e3ef887d0ff53f363658fc89f970194226807a9f930c443734fc79262247c3b189049f8b0c2418781b89f871b4431e844908fe142437d84a105c21d427e0c67d0d16124a571c23900f52b861878a29819203b2512c2b701963de2510c3110dc9030e06280c30a26111400f4a1f943e288451284a314512b7e18986e49447288c57184a515c1288e25484af15bd287e50e8a23094a287a50ec4a9095e28727dfc067011d3ef60fa85530b513eee35786de9f73034428783ab09421a2c3a84fb780e23ed61418fb38f5a22043f24fb180ce0234047805900ae03441d3830f1ef13ebe1f7856500460fea3cbc0710f5e1e5c40b83fa9f5b15943014fab86020f9a7d4c7b11f4f21ac4214fa588f61a527d1c5ed08913e8607280b69f3f132434a4f9d84a602127cdc4cd089101c602f80709f331ab4371408580c202127cbc22300b13e5616687ed1f2722243fb4f91873609d27c7c21500b13e3610e80589efb0eac3788f7c9f171eac7c4c87f0f6d3e1e07182ea9f0b21fc3df4f838f8222043dc4f8190ce21343d94f7f87120aac19a831a9efb1b3428387710ea13dee051801e9ef31b3c0f682ea9eef11ac0494f75838a007a5c6c44d08112bae5c685af15d52de60f685a896ef2ddc2d68b789ee70324250420f8442083c1754f71807e10827b7c2ef06660f027b6c1c1003d) (ReplayFast.packedGroup 6 0x103289ec463089144ee12f872c90db097c175484d909a21b22c0c5730b021a5289cc7310c6d44de1268634a2570394895513587b644ba899c0610f461ee4023808301ae04ec0d9512f806644ba898c3c904ca0a92897c03505d544ae89580b885f741c402382fb124544b62af8608a257005402a51299fae180a3d4c8070f511ed63da8807106611c2893c22300b9449621691238e221392890c0db0a6a066a88fc21b05d5023e033803b04d2023a88ec16305d51e5e0128796a23742e43264fcf8272251a41fc83f11021f340cb4225844a0baa71ece3d023a3f3a71ecd6f022e38f23e8c54d0a2d1f0644087c08f4f012c3d387d0a233046c0908e3ca22f007405d51158336403e807883ea22708740ee510580ce13340b49104a22344446b681151ab1444608f81191c75443e1178d7aa21b07fc02547ad91021eb2885c3bf1ddd44261178eeaa10701a48414843908621ac40c51078962139a882c107002a0232881c1230236357a880c6fb0ea143fe3888604a1fb00840ff80711f660a223dfc0210f7d43ee7d982849633092c58c50f980620152195c2b307460caa87bc7ad11021e8c87ac0db008d354e09081230236354a848c42f085a1c4484850f393a6272c3af89cea1e31f9414450ef8a761392876c2d304dd43ae1da82848fd7201c3f550e9836e06cc18583e4a1cf0b0c0ea50e588f21a52871c21901d20152848d0910c0921c64388678a1c304ac04c80bca1bf005c0eb50dd802e0752427c78914ad1f2642787c89f9f044c6ae425d859a3f3c12e47a790d61e9a86dc0250aca1e5a86cc53509c5435e06d804aa1ab050c29590d381b60652868c42d091611dc867c4e3219b4254415486190c2220441550cb8886194a864c7b5100e20cc7ca47a5804a4204038404d90ee1e94025c04d0002012a863c48b2075410617083e29f5b3eb42b290409fbb03147ee50c58f62425c0cd483590fa20d2861c1e904dd430640a87cc86530acc19450bf86260baa85ec8330fa7201c3e950bb889242e62fa85f30d2902460338090a16f0ed40cb50b580d21122859c1ff00913fa60328157024e3fa2836c54520d942c63a58516a15f19fc344872aa15b1d0432950ab8dee0ca2854c0db0335429e44088610c09429618583e2a14703a417550a181ca015a84fc24b132d20164358804a13b201c3da509b80623efa84cc197212f21ac3e85095910220fa849c11b0a621392848c8651f4e1392847c54308ed42160329084a11b0484272508b889a1614204508980ce4212843c53d08ed4216018808ca10702642668106a1031ed4403883308ed41fe0108070a0fb11dc144907b8fd220c2832c42f20c941e636886cd0a3541de21b843520eb1b443668510a0e7086402d47bf80de1eac3d6887f11021efc3d180f30016012236dc6db0d2941c601080488f8721ac3e1506f8cc6194a836c7410a2d1c5e38b871d0d2941ae01b8425083941a61368656a0cf10e421a865f0b3e1932832d05700e1418e11b829ca0c31c4411881230c0a3e04039505f8c0a219c422505d879a0f7c175505b8876416615b82b5003d415e7c08604a09f3f247bb4fb7804207fc7db50438b3e108c20e503f82322a223f4c84d0fd140e63a0878aa05f20cc423846f085a138a810c5310a66147c7ad50079ef20bac20e841f03ce1104230801f090212827fdc22501d2016a7e4c15902ba0baa7cac53908ed219e42688669267113403e4519861e03b228ac519087a145231ec6450c7a1122497c0cd094124a636683a51f291d463668750864f0acc1b28327038e247e04c801e92130c4411346e385661b8a483c92f123e241c3ac8908923f1d843b38932920b24a449247b7808e09ce3db887f0f4105de482817704e6247a7ccc1191ad53dbe16a82d102f53c6e43788c09cb700a472ac0710f5a22043d18046904f209c2194e0587de009423783f91c03205441548f5804a23be03888ed88de1cde3da880710651b8e1d183268d571b2c371418b8316230c39b81ad035e069c3558899112e01a447688a501e2390a476c01911d91cde39b8ee1116a14dc76b48ed86ba02da475c6cb1f91221e43b87a48dcf1b2c37348099012234c1a188d090130d141ac88f48e6f062c1ec9003088e10ec03288c3114a1aac443819f113223ac19f83431142227412581d30c421e1446088090e6d23ae44c83d90d561114034844100ce395470088090292230478d87750a2d221e45a88c309ba225a404c3d90d5622d480188a501e2225c0d490388e6f230c223843b00d2019472a833f0686228444e824b039a074c44d8621117219942d98e5c8d57400c4528069035a069c44b8899068a03c472a436d84da07d4326418b9d1a030e0c588c320b6030c0be837707d20db4061817d0ee6064472d436d8316230c1b680c302fa1e04355889886db416c70280c303160db40be819111860ddc3b983e886db030c0c58ffb1185064622284410a2e22c428840c38316030c461418591022182061c0c302fa061481f836d101205f40348067088a05cc220851101a205c41d1838709d622d445388c5114a063c0c886c50dda225c44a8737111e401c82148098eae20243fa436d8316230c1b6818500d205f403381730a0640fc06188871dc21de446090571129221e3ab902910131b2c7cc436d818623140c2817d00d2)) (q (ReplayFast.packedGroup 6 0x24c939c16d02de0baa436c3a710d9473e29291ce959309f45645271849a3efa937c099021549b6224810b0dfe0ca2935c7a30f5a4592934c09b24cf126c242526581ae0652401c1cb003d19e64018678a4c70b440ba52618286131c079525f88d6023292ec03900760baa91ec44b2479496e21b84d1099e49668be840ca23b059c88e52578476077292ad21b089143de01490f6a363131409f91b101e5494e074912ea4a3005c0ec524fa1723e6a926c1470a564914925c195212e1eea924c0e105d5491e02082eaa48b11740a38082a4870e8c1944f8b81063e2c03752418bda3e6e0348f9aa47f0e8c435523d8b16476291dc30501d948e60128565246f4874037504388c6410a91ac52309c148ce2278fe0a463113c123807ca45f17b489e522d889e090403e520b8d66482a915c44b0afa1022914c45d0292021a913c069013202dc912c1c3003d488e05b86bf017148860af84692111487e235808f1f9242228b0c46b22c1487681983faa43717c490cc5ef0d29485e0729168a42b162c11d821503ae005c8b145b98f3216e2909c7fd109548462258448a41f07ec02451f1889647c28acc5ed08c619648ac520d837e16742ae520b860e1aaa904c09b0909481e00e81d6a40b133c34a5203a29a099c047815d02b23f2410783db054915a642b88490ad148060a99192a3ff08ec10b91fd83ae007405c51d98bda08ec8ec51fb88d642128fcc7ad00e947de1068054a3eb1c6c34a51f3889610948f8c58b081147be07291bca2ab08ec8aa51ed84823f2a8f5c58b081947a63ca87930de21d528f3c3a50dfa1d528f2c5530b51478e21a843f0c49478642c82cca3bf023401c82eaa3bb11e425051db83f602d40ee51d98cba18928cec45f2339475e2f686590c4947562348516a3a70c5433486671f75474626280f4a2ab197410a82a122620a9c1308f8722a9473e25f84e29f0f03ac7c351cd893e03528d5c4bf2355472e84e806ea393199c2bf8624a38f112c2c386290d6e10328e2c6b70e4d470e01188172315470611c8076a37f087402a51bd884a00dc02b519b8cbe21f43a0919aa3771d0428851b98e020caa8dbc2eb236b032c067801ea3673e2404151b18f861eec04151af889a3f828d6c59f083146ae28f84e29f37119c7cd51a9890e10328d3c44310f946967f6841aa34720f427151a1a25e01528cfc44d00f146760148f9ca337110c3265199823201ca2cdc1bf0b35465e00a8017225e0b0c0ec840301754656211840aa32704948b351919002202a8c7c26306514636232803d049a024a8c5c48b07f146260de801ea30f123c34a518587c2460e33182a4911f200c44751818c0a45fe21884e4a1b7049486d517d8af6163434a517b8b4e1cb28bcc4cd10f945de3a08790a2eb038c1065173806e109402c516d9f0a13148b680f2a2e31fe4446516f9f0a131407a916d801e1fea8b5c029008d45a610a8054a2cf02640835135879244d28b2c02100dd458e0728054a2c3099c7df515f804a0fe28aec15b05d5456e23191598b3e19428abc0290105455689a8054a2a708bc83f515181be039c175514f88c6106a2cdc5750b3615728a6c26708d602428a5c029010944162328090a1b7026405c50d180e2431e0008084a163145c855c6fd074a0ca2836c14910ea413e0058082a097007405b46378bca094c31b50438b3e107281dc03d10210836106821f05d540d6232803d01193f7e01487ab1f12021217dc02105f53f0e033904e9f6303147ef4ae380623ec2322c6451f85287602f9034912714c48684889845a443a441c05f218d22061f790da90ff017c81d487d88ce41b243bc467216121d6031904a90e701945714871896a28722cbc6c70b2d164e36385928b331b1c2cc45958d8e16521fcc3ef07f10ff61f783fc87ef0fbc1fb43fb87de0fea18cc2ab0631126636484988daf1b0c36b47398d8a1ce2399c6c50e651cee362873a8e6b1b1439a40f780c603da07ac06301e90ae62d68b6481e7018c079408780c2021a154c2a905710af615482bc81030184040408980c20222041c061010501be02f806e80e7017c039407580be01d2435c2b32155208623491049023118c82148039022200a403c87d10411fe643e87f88023201c00847c5900e1f123dec8070f791ff644087fc90a7220c43848499106214a400c88310011f7644487dc8f8f22243e3483b90d6224a41cc86b1075209643b88388ff721fc3fd482390fe212233cc8750cf12086439867888672094219481f904610ca3fec82108651fee40f8432859b1ff416647f98ff60b323cdc7f9059900463cd8010a0ab01a40338172a04b049c03c8437020d3fae365905492670194499492f890224ba188c31120493e4e3bb8f929f731b347dc4fbb8d963eea7e8c6cb1fa128863658a209f7b1b3c7de410980d20422082c0690209042e034810a821b01a4086408b80ce022a7bbc0671eed024e03380928e9b1b343a6432f85660cba196c2b306591d5636687548e9f1b343a7410780d2041a03ec06500f901de03280768dcb1b2c37246e18d961b8236fc6cb0dbd1d4e366875296f31b3c5bc45a98d9e16a2046c067011901ee032807a9ee71b447b944a18da21282047c46b011d173e2e78feaa293169c0fc51478daa16e28a2c2eb01ce450e16180b6a28320543d1513f8b1a) (q (ReplayFast.packedGroup 6 0xfe29f0c42908114a8e25f88231f1214949228147004e4a8a9efc22f00e14f7623c93db81a212829ecc57f0c454f5e2dd8fbca7ab054c81a53d389ca472e8e58846a7a3046444153b38a7e036c9d98476a79f057c81a53cd90824f2e40b83f6a7931c7c31153c7879e084c15353c5a06a140c4ec53c3823e4dbe9b78072a783108c20447338dd21cca9dfc0212609491e01f9246a77b113420353bb818a144a9dcd11703b54ede194810aa76b20bc23753b3a5c2012a9d8c03d08ca106a8d6c46323594ebe18583e6a75b0b8416880eca757212443d53a992be254c2528954a60b00a422c9305008d395601480211ca94e9e4af84af12ad490e0859243020d4e9605d93a3803a07629d0c52f08dd4e7e19a89aca73b1164237539b8292455a9ccc1fb00954e5e35b8722a5a74b4c2505395814e007a9c9c4a1094d2bbe4d989cd066626fa525c34d06a60d045904a4795de4e44523833314954e465778337067a2bc29c7c23b26594e36787938b84623ba29c4c59f0ca209b401e8af989421082577ca4915de0d2457c538784563fcc76e4afba70e2c0457b833315f54e1e9c38af9067e2bc29c3c33906962bba9c2c3fb1c0211ba9c1c02500e14e0622c8084a6ff11643dbc0290f6e0212836cf851f12117483652298aca0fea8fcc65b265921c691488710f7200148fc5237804a48da9bec0cd003d2d562d2842096a7110c21e86cf0d9a195a50dc0cb003d28660148080942f285c5a98a190952286a5a9c4ad09562d6250bcb53142e12d45aa537b88b2021a7b8c5a51ee111d6293845508e94de622c8470a537380423848858d3e4a6a3cec79d11092ac62d88ab0a06f009481b4f83888610f45bac6cf0d9a19325b6c02900912dae08b807296d300fc20e4b3780524cba562c097016d287e40a87e490eb170c37240f1966e2a240788ac490e348a47c18874894f287c4388b690956129c5b64b6996d612c45ba4871896621c42568b68a58b02fc05c82b125892b6e56d8b5f0b662d929bbc5e508ae1fea8d9c02923661eaa9bac74120dd13ee09d849509f54ba69748472a6e708bc302537182321314079536f9f52138a9b6c48b09c14dae25f84550ff94da622c9156a6cf0e9c13753658a6211ba9b1c111045e01ca9a5c7ad1f124d2c0375361819e031402b535f804a4c1a9aecfa709d1415e82b8074a6b713340ab851295c7109457153599f0e47da421c84309cd4d5e07383db03754d561fc884309c54d4e3988aa6a6a30084014914b010641c40238393018209e40f082faa69f03a49a6c2c1016d4d2e0008082a69314c4245846f268f38041fc5345804a01ba948c44f25214d0e235909a8c5707540eb85c72001175e2eb8a208c47188c21c862aa683190c99fc1f50b514cf62668108a677007c82c81ef05d51bce37986f508914ce618980ec872b0e5439a5337802e076a99ac26b02ba0242999c427006e410a5b1c5cf171e102a5b0c7930f221ab4510479787de1e5a5aec03d08ca3efa56ec75d071f0e3c1e1438d871a0f0a56cc0fb06552b5e5ae8add15b216b456b4b5d96c216cc2d88b5c96c32d8c2d78b60a6631154236903109e93f667d78fd9102e10bc4168470a65f116423892eb01094cb62f68626a6571bc43a853298cba11ac3284603885e180a993c45708e14c9611c807ca5bb047c96e92e4a64714dc23653218ff6217c3025295a52a459a901c66124054c7e2218624a63b123c90d531b8be24c662f793178922461a98ac4cd262704ac8b3531182760ca4086530f8a7e4c1487a530da6124c2e39b92e4a6130084983c11f00dd4c16970846ea377119c8dd47a1a3661e82981c119098a138a980c4331f4e138297fc12502ae459a8ffc57f23fd4bf636585d8a43318ac31286f324314bee10b823b054d4be6234815f01194bde0af81b6a5eb0f8415352f3a36620a2978c53925df04fc976c45925ce11ba975c7bd10654ba63fd8828a5cf20a47c49156a5cb14e423752e3905211b2970c7a91065495e2c59256a5bf21ac08652dd8e6e01ba96dd0cd09d14b6639b8070a5af13143fe51d582be47528a6d14d04ce3f241ed821305391f8e7c487e2a0e703a483952d58b460baa969c46108393eb61f78faca5a313340bc52cf83a602fa966c02323154b2e2f68652a5931ef441352c7843208247b692c5812e0baa961c42321154b0619486ff08914afe90984f6a57b035c05d52bb803e02a40ed52b983f60a8295bc7a900914ad643692b382da0232958c4cb09924a32957c4c521b14a7e94f800523454ab686c883d10823e1440b80f3000a0fe2955c81507f54aa687081d31265493606d924ca45710a491552a7a10a0e9c84d52a588d205bc84252a389ee125420d50bb88c642ea950c253010d48fe085923f020d4a7e94e83f895c7119401b841d15c6106a7cec45f1f394a7642191cea5370bcc36b529985ca09ba3a7c6fd074a1d3a94bc13b22ad4a561d1810aa52711a40b49084a523090403d528f89a2133c946c5770b0e1a52945d1cf248a4a263de8846a50f04fc8ab524d80524932942c58503b1436624590d8a4ff00c4436820d24fd4a0e09d9166a5030bac93fc0e921f149f62f28602906f0fe441b84b6844b084411251a3898a49842928f85234549ee22d87fa90db02344368fbea4f313441d08328a4ef09a413582eaa4eb) (ReplayFast.packedGroup 6 0x3ec1c254eb8e3e4caa97ec6cf25f953a609991510361539e22b80250f6a01baa63c85d053d44e622d9138943700c40338a1b041950b607090f8a857151c0db5391885e531a066c0cd2855203e3ae880ea3630494a1650578462415a8b7c115236145b6031916ea047018c8b64753a0461d4a868c45921a124b608c892c87871d9c1e14a4b94964e42954d2a929c9518622b9322a34704548d1519b88ce466a830c02321e91d9602f906085e70bcc3b24917821e245a8fbcfbb23ed4fe62a2946096d708c45b5538786624e1a7f9c22f1fe54bee33392faa653099c99451cd807e47328e4c23b2391156e2ad94c88493113c1244735873a1cd234fc2f30d3d4ce62d793f896ab118c5aa4f7188c63dc243ac6b110e94cd60649338a2f311ac99a512982ae45e27f5d12907f51de63bc8feaa9cb1134206459b8be6166a497c6d1125d0c463578310a9c710fc31354e1858e0772509c6950592076a4e9ca1113a61d9c50954dfa9b211c2a6ec3d5054d536e2138f8ca9b338041fd491f80d2247aa6bd20b0bb1534ea69805aa9ab03140bc54d39fd61782a68c82b2901533e1fd8e01264d533610e805ca99712fc27b54c98dfe17daa63c4bf0a4218bc23a903109f150ae064849d28550abe07290da85570abc15591d0a02b405432654c582aa0f240db45bf8aa616fc5bc534da2a24d32a61c025298311649a454bf858e2b74a5ed151016d0ab62c2840a802311641f78061055e0ab4014802308e2004441954bb889a21caa5cc425081152de094831f02aa04128bad4b700ae45d402c54b7806a00cc7c3820d00b952d60ab84cd0252041a124c24900f50c4e18986aaa9674b9439b945c9f2f10a47cb54b190564de2a57c025269152b622b92e4a957118422454a9891646aa899c0292265529e023839303c2030417d54a5814a007a8fec0d723f9528e10782a6a387470c3d753a188aa4e82a50c4950971527e08f8882a93b092c4c7549b845e220295bc1ff256e3ebaa4cc0232691525e216846ea92b04ac41054938b5a281c20881ed13e23f942568940a923250425689f0a91f24fc25689ee8dbf1ac436f52b9849a4ae2a46c4d10122463ca3f52ff899a4bfaa45c44b081952262718455276b3e9c9da548788b20464a42c7b522c94a8e22e92a2a3d7112c8f552e7884a101a8dcc45925ce4b92081c1032371520e04c810ca903116497252b7a56e207293dc4bf24f5223e01891608e6b068c9d7465587221bb418d888f0e69193e32a843f0c9d1d9634f8765110901f6227807ca7cb14849bb883d27c951fe04c810495bb01048c447538ea624a41cf8380901f1ba44078adc9c7738ec0a48eaaa8fb01a403291119aa644420c8c445088206440d18516a8f71a6c2d982fd85fa1b5a1b6c4470882019c1b68270a8f303440bd5053a0a61ce27c0cf8100e551de3ff87eca8eb0b1c0ed4699874209b22ebc6b10bad0f0e17c869906721bac1e1880f901e1c4aa39c5d31f991a7e34f82baa8e308540eb546f8d5a1b7a18ec6eb063951b61bf946b87420cba7ffc2bb1ffe0f0aa04c3a10ca547de00d920b1f9a07628d9c15b02c247da81ec45923664592079c11501e523862d888e0925b1314a04903d00e522c6034806702e6111422088b10f021dcc2884925925a2492935c021005249ac024538f8cba4e3aa34c55f246d0c1e35983070dc92486223843b0476189a48cc7f90fbe096a48bc9191242137c48b4919a8d2136c26e8918a8d3236426c88e8a8cf22d400f502582a6049c8128079002a10d40465361874e015c02c936101d207a417554658daa27ea7d9c2891f6601caa31c6b10ab151863a281610a2d517e17084a0a8bb047c039545b857e08640ea4f3585060bd41424da59e6a08ac6d254318456048c03953aba86212da2b3c56727561b5aa2cc0570baa0152a2bc459005207fca1054558416514e2d1872ca8a301c43d6882b264d513e26485108f7f017c3df544d807a007aa25c12b00f14e6e8ce825301011f8e22e939a81031f8c1414045808a09f40405449848601eaa23c3b502424482a22c24300f9510e4168f94a883119401e9035083604ec24a84f6a87f1dfc0dd4639807a20c431c884d086218caa1ec03700b150ee24a8420a873115c29b94378e1a4c8ca1ad0cd09c950ce1338b5ca8632094416542f805e051404147a18f42011aa16c0992326133ca15d223092602e2a14c2c70709509e00b83ed0839509601b841ca8471164014847125c20122a10c47125c241c2a0fcfb500e550761ec941b826606ea3e5c135047a01da079c13f032e1f343e587c11f12021c040842d001603ca0a8c09d02a2041aa0cc13500ed505e09090b6a82b0b1c0ea5413807a410aa08c12d1041503e09983d90709503610481bd03a9502e04b80e10175502608c80f2a80f3ea40395405842a0a9aa01c5890af21a52a00c469011918e623288311052213441184f909ea04ec24a8093084209342c88638a7ff068481a53fd8a6211da9fdc45708aa3d2298fc437263d415e38885e520ad4fe60f18596a7ef0b1c0ec801d056a4fd60de91448b2f15442cb437586ea1ca29f9c46b007a169420e53f188ae11ca9f7c53f01b64c1294dd29b2451475e2bf844f048e475a9f6c44f049201f29f5c3b505114fa6262811501e54f9e090852527cb12fc89153e38046)))) (q (q (ReplayFast.packedGroup 6 0x1392ae6c82b030a42549a480030a72573468495d5845a1c448c0c1212301573629c83ef026e573424595d38862205484a95d187ee17ec27055cd8ffa4dac26295c99a1e208467355c78e8e1c0aad5c01d01794af62af83f6a53f090c09b82c7252702f4937c01d03b51656095926e8ad315442b48594a37f35a40b68cc321db3e54871c82b210b20549664281812a4af20b6d55102d9063e395878c82db063c76b818f2b925734140816d16ba119494c92a721da421250fc5e51e050a06749846921364a94949816d0062019c13782d303d207bc02a8f7b00ee090c77283e3076a44644a7416d82da0a0401895c701c246fa140ce9302da4d0c1268c5d08d64a9c04791fb0062019c87195c72b56032c0fd92252816549c243810f026e3b9411683b5253e15941fb8a1f05014a7e7aa929f1cf105b623592a7011e47ec62e816cab9f1cbc32b521380c6484a8a1c0e92285484e26392132aed57360c78d7eab9700147c293e8ab93063c7805583898a4dda842c031254e4214137812b05b6560c03c529985c24a629f2c4bf27c9571e23591fb011e438c84255c5813a007aa48d4911411570e15882b503b1570612195b8ab7f0adc15880baab7b00149f45085a54e05d484250e38062438c095905b00f156ee238907ba0f60a0aadcc13700ed56de3e093e8ab6b0ac415a86830d22163c0ec55b381c2025c05c55b18432082417555af825a042aad5c16d21c656aaa88d51107ed2b2e13f827b1595569606282eaa1d708b4875559b81c2025c06a559982d235c29b0c2c728153fae0a195968bef17947f5418f831e17da956c48b098a0454956418f88ca426c842956926c2109c953803100ce5664ad2959b02da19bc1698209037a07d456e91a12af6108405183e3031e3a62ad6c5492b4d56aea168174ab53122c4f3559988ca426cab49361084e4214953803100ce5694acd816d0cde0b4c10481bd03ea2b748d0957b0842028c05283e300ee0764114855f031e563c40d886724fa3a6a0c7d59912ba063c4e655a588ca426c842956926c2109c95385492b4a569e29889f8ab4b55a423280310cde190c047842121c603440ba55a1890e0fda96ac4271ff64b5420e45f78bee35e2acdd5952ad240d4047816ca88748a440b9442ab33140c4fc5137874209ba2fbc5f71b0905b6018816d2b31438e01890e3223917de2fb88311f2a35a22fbd56908ca00c4426959b2b42109c10e841b083a016c2c885a3019217dc7fd82eb1b0e05bc22b85e5226e44122fbc46500625684213841b043a016c064841d0b3a566c1fa806709421a2c23f85f708a21122ad0c8672b36360c2b295a0a1cf086487355a3850a463609d918cab43361c93e8229045a35ec163940d26cd567e00e81d4ab37566c6b4959d8aca14fcac88476ab374ccc6c15599a1c60baaacbc113216d56560b7959384d64412ac8c82b102a563e24583f687530ea4882839d07561e3a1d4c3a907361e3aaa8c4652aa143fe11690feab1b24bc00f5585898a5612ac5c24d16b94c862f29320ab131c1418b8243058e04dc1c15587858e0df2ac2c11509c5560e04c8067086e007c98981bd22395606135816f1eed55fe03184c525ca55f69bb8828aaf7090ca0a511f8416447aabcd2e5204620a22d0c5a10e5955de0a184c709ed417e9f3871120bd55d604c812d016d55ce12194fca57f12fc29292beaa6f018ca9b5571899a520a9b3d03526ce2d72ab7d07305d555b61ce83e2a6c300c48429361213555ae08e8196aad3019c0189058aacf0ac415a81daaacb084c16181dca41f009c90790deaac7520c09c5561804a0464aaf92b39f5201d201cc0392565557e262811909c9557616381332ab70f541c25559886e110c3135557aaae077499b81db040e084caa382b523bd555e15882c32aa5555601d886caaa700f481a815910d9554636786d1007a1082aa7c123023239a2aa6c1231d61552e23c8492aa9301d481983f8aa8f098c0ae808a99df131425f8cee9a67148429b8d32aa8b0f541f08eee84430f6c11082a6aa87039487c532984ce02448bc85ed08d61974329932905461a341f08750aa83009496cd2d908e149fe29085371d95286e50d8b5d04c6097c81a84650062019ca1690f920b203a493f94f12a7f1b3c2104a1b843e088c5ae826304be40d4232888f0062019c82c94f108421b3c1f68a1aaa7b047c8e754e3886a538aa9dd4d9274154e622a9537898e1fea9ccc2c72772077406b9398aa6b077499b82911f7d54ce33393d8aa63084ca7e552f898a12fc73b552da92e1392a95c2b105660e0aa94c2b70566042aa93c0cb018a02daa92c1dd03b607ec00e80b7017a035c243804b22824f8aa91c08d02c621b2a90c48b206d547e23481690119547610c8054a50704b49415519813204b4a8c551b8132546616380bca40b1344902551787f254567008476aa2711549a45511890e02faa87c4372a1b110c3144893a6be047c3d6882b11264b92a85c82b08e9542622b94aeaa0f1bdc8055505837a075aa81c8ed00dd5406215841c812311a40af8090a9ff11a404954fd857e0772a7dc435087e18a2a7cc37d02520cba8efcfc923bd53de5bc8420a9eb3de4210532984ce11ac2f6932922c2194c15082a30122033c1d583091ef153ce21094f18da2034417554ef85d606f4a0a54ed86fa) (q (ReplayFast.packedGroup 6 0x529c01284592536017c1f78cb51a6e17949bc882b0f5a20543fe962700dd32d6012845925364de4008882b106220a44168815109a3e2444383fb26a217f43198cb4a94f5924b2a9575004a116494d8277294d596e1a58988a94f01c43d788870f563e2422c945118ee34dc65a80292296020ca538048aaeb009422c929b07c2198cb2395751a2159663d694b0acab592401296551036207440b8867213a20b40378df90aca4a6c23b842f09ba1802b2bc82d264d59560129229259a3372b29c427006e4282b28c7050e5e1e42b27d20502194d1e9a38470ac9b514468a564b90d642ac3c85649842e19ac1f0952104520a9aa1ec4272879591e012964588b24b62b20c0252c81590e7c391a0ac83122c0919548ac7f08dc15350578246415a8e1c025238601c2b1ed14b2c77117c781562d8b061ae40ee562789aa0fe2abac229004a2cdc126829f03f6508a50cc13b049a286217dc0c10726095417d539989624e72877c46307ea2fb492382eb2c52576c24f8df69fb3009403887ad105637d49938dfc9f8707cc99d4edf807a106a363c70921dd18ce36286c70c6533e61639574906f343cb098ce681eb58b476e963b01ea33e4021962d07ea019c41b8fd9045200f4232955120b24e6476f95db1fe60b1c09995250abe48dcb06892f15ba3f0c05b560da5fe04647214fd9906e58ec07a8cf9008658b41fa8fd9206e1e5cb1484870abe00f423296272bb63b64033803d20b25544b068eda906f58ec07a8cf9008658b401283f52c7a00f423293991dbe576c74684950a7e036c2458836a73308a40129327105620b440a888707f6457c2af848727323fcab1ed52101e9589e07a963b004a5144b168ede99f358b467c95e71a0d33e6b1d962d01ea009467c8e8d0a7e11dc41587ad102a01bc8af8111090e3fcca8c8e4299f303d4b1d962701ea0094b1d9451110258b467c8ea326663a9ab1dd62d1dad583601e9595093e583493b911f0586039c9d253f782664fda94fc03121da4884aa89569253d58e61178796ac6f04440ca562dac5a03d4b1ac22f2a4158b6b168f00ac67110c24290b8ac6310ac4ef562f807a43b4ab4921eac5b03d4b15c0252a2d58a622a852711e9589e01290c900e1589608b81111d5d588e77e96131c9158861ec81290369573604b95cc86c70e641b1886aac3f06fc00f561d8b662aaa7dacfb527bd582622b9608ac37115caa05619804a4a6ab0bc30105d558562e0866e9ed711547b5560f807a119420e816d96ba07d49b340f5ac2a05b407a960f204a3922421c48b1085585607a96152c1e05b4afd8ee52bce343424584c502361c44421c843259958560b68f00ac27116ca9b56118136124ab07c16d1afd5836234815f0125582e323864b0bb158262f2863482db57c40b656079f820cbab02c45726914f8e24393e2ac0304ec81a55e9905211d2ae9c08d002a02dc18081b0a3f70b0c05f416d81ea57a40b691fb2c02574aafed5eb1a1d574e81295fd2ba557ce29895f2ac03409491083ef2bd614c47258f0b2be7560c971c45725c505b66898c7518e605b28fdd5f323f600f4b0055d387de339c298848b00c61314236882b2ba61ff2b01c86108d95806af592f91a1d47eeaf58031244247ec0ac8c652c0157ce689803123f60564af9803124425806aa890ed253d57fe1618314abfb115c22a93cf1a6157ee1219418abf31b443668514abef08b43888608abeb073405f55f3a0b63f822d1c465083a40d42d1815d02b208961128f8700b957a6af495f18046545a7e1c0e722a209ac7e146db85d6447c36d85d8abdf04cc16380beabdb1c4408d84e4abd357a466155eb891614c41f7847510562054ae983f900064daaaf4c0f52bcf039488a55e3834640d294fc06708ca2d7481a815d1f924cec0fa9141925e108288ac03121da01542329551206a0824ab4815d23bd43b6075951c8b7b218430443bf87360f920b6d543041208647e4903481eb05b407a90ed1dae0efc74944bb876e3b0a1dfd5e31a1a3c0477e83bf1dca0ed406d9114877f152406d8137058e090c8a0800b00464a7c4098f851032425c40e87a92bc2121c0139445086a16f4af38839086e0cc402581ff0a5612ecaf48199077e09fc1798af4abd304ec9898e48abcf050c26380f7062e036c295837b075e06622dec02301b614d4025883703f607fc24a81dd0b7a3d52af2c4791ee602da88ac52527ce048488a55e3abca3a4a8a0c023253e4504024804703f6035caf155e5abca525472455e59a1a11a41fa803d259a206440e90970f52036c02581fb2bca3b941da81132241579612182c72bc255ec0ee86bb037e124c2c7849b0b7b106c2de8420abc704dc163904b2af557861638137017e02f406b801d009607ecabd529f87f60fe42af929eabbf1e241f451bf845a1c4499050ed9afe03d60b691bf2bbe03d48768e8cabbf03d4683535da6ba2062aeec6ff0659576e20d84210b3e10aaaecc5a70841545e24585312a2d575e22a929a81eb4ff487180f4ab9b02640ba4a29925e02f405c830514514a7e243929ea7d708b49f555a3837e1572a0bd5a3282d03d607a8cf6ab07018cac155898a4233f28c5c59f084144962f2860481eb3e54689882b212a1f0440a95cd085a115468785392316001407a8d090242449207ac1371042339c08a80f52b12) (ReplayFast.packedGroup 6 0x43ba50fcb371fb11ff611482311e1a0f5c6f8428d943e343450f87fd049a085c6f18661051a2d7c4c74a1f943e009466c4ca38bee376a50fd521049a287a3fec7fd194634346f1c217049a17dc0128fad1bc600a472d907f01ae1eac3d78f89110e452c22f94d721ea3b026f1c5f7004a378c713879700e2150406d855f0f6258ec84b8ee5077204740cd4fad842e09342fb8025045208c41538ee507364f1c6fa8b5f04c2118c2cf8c5d18c23a4c06d82eb0f6e321cb2e4b5f9bea00945af855f07f6204c7c4963c994700946518cd999b247f466a4f19a6f220ac40a83fb0abe329a651c7fd049a328c13282612a42118c2fb83f5045208c459b8ddb17de37c45f680db278e250492382eb0192576a651c025143e514481b80710f5a20acb308e3727324dfa50fc217166e37fc118802529b2598a3fec5ab04ee0094330828d05220a4c2e485d10ffa287c7138b5f1945287e6868b5f143e26343b3899896bf08c4b2447fd849a00945af8f1904621ff4b324f19ac8a59aa5afc02516be329c66cd64519b1329e118966496bf00945af9541131a26643b3906496bf09343fec231166e598a3b1c72f21e61d843b189fa831f19ec34286cd031d17de3fe94330bee2d7c3fe93cf0bee329c90196291e1517de3fe85f716b934de8f48b61144219f43aa45f78bee34dc3fe45f7842e1ff41318ca70bee11949e79551206a3c641f0866b1f5a554cb0d8c5c9f5b1b748f481a52bfd3c66b0d8f04994f329c11485f71e320f847868b5f9e061ff40128b5e9e1b085c33582a6994f1ff46538d378bca00941f793cf206a054c69b85652c4534de77f8f072cfe3932653c5f70ffa0fbc118954504524f3c81a8153042e0a9c3358f0d1e0a59fc729488f824a59ba2fbc7fd2bce55844478fd70bee1ff477f8d0d0aca023c7d7881b10ce318462e8609194e45322fbc88f1e0655844478fd7004a17dc5b2c5651dfd2d7e9e78b5d04ce3c44aeb8f0a911f223caf387fc911f1ff4ab0888f222a3eb4a1983f508561d5c2fc866d1a6e159436a8b5f1f762d9288ac02507ea010caa0968b08564194038898f05321eb44e3882b0ed211da447c7fd2ac23eb43ab85f90452578c447866d2229578eaf18d15011e2e8c5d0914cabc71d5c1fa968b286619b27d6c7572ac217e4316866d0bca1ff401283f52d16578c7d695e70eae17e4316866d08562c14a308237105634740c2870b2249578e3ab95610bf218b433687fd04525a3c88ad4052bc64452b47c7572ac217e4316866d07ea58c2b45c0432c6154c611b9530ad1320c49935203a4063c0aab0cfd72d121c243fe93cf206a2d740a982672d1e148cab096291cf95a267eb8217004a17dc82b855f2c3659227ebc7fd0e124f3c5ae82671fae3c0caf58f0a9faf08a43fe80252d16157c1fd8fd72d11418e1ea9062a407318462e9202ad1f59847ac562387f6204c40b96572c455a2eaa884652aad59fe263967ead0f11743fd53978e124492219c4331f4e139a9c5c037083d321e923849f08411ff6a908c87004a08c4b4587fd271615941fd8817105a4de477250dda26a45a23fed68b045200941ea8133058e1ff42b283fb1026207440b8f890f5220b49bc96871a1a039410a90dd22d11ff6b458c870ffa00949cb83fb102e20b49bc8efead1b0e8413a539787aa08a409982c706f6556c37b85f90abe076c00e939701795a2e1188df1004a321c6fc856507f6206c433822902660b1caad87050c0210bcb0c8df4ad1317943005687805245ac83880d703f606c450c829c8f4300a43d056858d9a193ab41c4bf09c15a0616082eaacff017cabed57d264d53662af94d9210d59f6163966cacf71e8c3dc9350acf320acb3bc81507f6157cb1d51fd842e08c4114802526f220ac41687ad102a221c03783fb07f2043c2af84872cca47f48b54cd999b25984671567585620acc1bd567388b24de49758086ace310c427054d78b3e535ab37c099228959b68259414acd7514471b56698586491a643cc871ecb088ca1e4e0fa5fe383a643d521046208a410b8f65190e3b941ea829d02660b1ca0a8c5d18c20dec00e81bd2ccf0e84a5e4c87842e08c40128c8726f220ac40a83fb0abe5996b1d8d08990f116411882290b56009459b824d05420a7433083d526f200444158831105220b440a884d1f12221c1fd93510bfa18cc6434f65aa4237d40128231042e598c2af83fb102e20b49938f650cc237f2b31d63b1be13d9610b82312c7e37c2653c70b046e3b9250fd07f0f66219c50f8604994734b46518ca71eca0bee17d907ea9af1e5c81b855f090e535c9d256618a7a1e92b1fc3d52c7d597e01b8f8eacab1b2c36687928ffb1ff4abac0e52ae95926772963b846e5382abac03722d11ff6aba87fd2c92595477f8d0d004a15941fd881d0f5242744098f89005241fc0239239045208c406b810f1dca00a433183e12c761df4aae563b836a04ecb1d808285f7117c01487ab0f5e3e244438083010a0bec023517b84c245eab2ad6490ffa55d477f8565004a0fec40e87a910263e241f08881045259542a28d0d004a00a402481fb053e0934042965d88ba3bf2b2acd0d0aca00941fd881d0f52204c7c48029008e48e402480d7021e07ec0da8a19053d589e81187aaaaeb1ff46fa54a7846e557265acadd05d51ff6b2a96492aea))) (q (ReplayFast.packedGroup 6 0x81cb334c3fa986349c0c38c3f03f61e8c935881502320fe473c84872a3530fe012818703f62db261ec229004a34d46578cb11eba38bca9284590abe4aacb3d4b65858e08a40088025042e07742af857f07f6204c40e88171f121ea44168b65194630fc6808ebf187a11649a84ca3858e085c0ea81bd026658fc83183d506f61984b464b65842e00446f48e2316ca58fa637c0111e1d31ae5b692b92295316e343849296cb19849938e328b43199c8f142f5802237ea12cc02500de1eb441587b11f4e157c1148dfb0cce188c382871f1bea37fc29b952c8023004450d8c5b04b2168401282f518d63b9408e80750f5e205c5b283fa98d70bd462d802500e21eb44158259110252046fc4c5f80b2494c02e42f598b6096417a4c5b8b4200441188ee5143608c412c85a1004a317c7008c5a98bf08c49bc8df098b748a47744c358fba0a84153839b10ba4eba619c2eb04c20a943cbc39f0ca509861308796984b04ec0824a1f8f5a5342491c12d22cd23d636786cb0bbd206e1eb82a68fbb0ac415a81d48fab0f5c78645a18022286c2d0477581c246822d0c775002208542d0479784ca0baa3bac02500220854b1d855f07f6205c41685f71bb64de474943b1804a596403742599eca00420ccd4810e6e4d7a0c9c2b12c2d061e012963b058e50542af801d07f602dc40e80d70f5245aa008c1871a1a064c7d7881d0f52061c00885f907ea48e4440810f045208c47728a1f022217f40fd804b01ae33e47244193830e004477f41878022061c2fb80251a2215949148817105a4de467b953b2472043c08895c919a9061e008819904b2061c1d88881004a01c43d882f50eea425c3d78887046e09dc6378c6b1dd2441409d81928eeb009403887ad10560bd49d087af110e22043cb855f241e3ddcab2956718e23c1c17d92728763586c4408f1085f700f410385a72275061e0088199004a220417a81871bf10bd644085f71d2d096600881991102586c1268b371bf2099c788418780e21eb441587ab1f12116472d9157030e4e720ccc0110bf200941fa82290462066417a82fb04b20ec42b28faf247254ec40e8817021e04443d4882d08ee063402581fb0bfa3b9c4108e448bfb0b1cb1d9415003a06fc7f380bc876308a411882f505f60964882822904620bec12c8025076248dca9d810f02223c1c4108e4c876317e49c682c718e231b4114805f07de157c2fe95312c765494103810f025a49cc8b28e4d1e0e54e43d542fb804a4fba17ac5f7004a3a5c2b28faf253648e440d8817085e219c416860109ba11da0ccc5f7004a093459b819904b2099c01282f50aca48e4a67953b021e044478588211ca10bd65cd8f1084b300946f88df90aca3ebc94d92391036205c217810f10ce20b4300908f058e1c146ff83d70709066674b8ddb0aca099ca678e9a80230664686801105f61dd40cc90350f2e157c09d85ab04ee0964772802500e21ec484b87af110e316c62f8193823a036c83090d7032600ac01682f50762248a3bac217033208c477282fb0b4358ec2af811f246d165e335820487cf404403742fb943e06660cc8011007a0bec8b080252c9a085c0128ca70abe48dca9d810f0222572217dc1990bee33da146c03b0b4106660cc91c284b3085cb1d4199842e08c4114801107ea1194aa8803d051a0964a299105033219842cf829f2bb6193c7dc80d107ae313442e419984ee16ac03f8259220a04ec0cc82311dda09dc2d5807f04b2441409d8199042e009417d4259842e08c4012826704b23bb417dd0c922ca043c0888e512c7620842af953b1e15096603f85ab04ee0962146c011046208a42fb83f505f60a347479105007a119410b8e9b0cc2167c14f95db0c9e0f5c7dc428d842e17dc012828c85f7085c2fb802504ce3a6c146ce8f2cf24c9a12cd03502760662102c3d7053d06660129327105620c44168833102a213444387d307f643d401680db21ae14fc0cc82f5040a1f5442a87dd0b2e58241c582588023004468680110bee0a346fa88f5004a00a483f87af110e01240fd87970abe16ac13b83e705f6036c72d42fb986630d417d8ec087cf19842cf82a1054a193c2ec82370eea0e7c18683e691eb16ac11482311dca085c1508661004a316c62f8f0308be59dcb3d4011804a004447a9645004a085c78c48f599aa00460128ca308b2004472d9037096223d2008cca308b217dc2d5802526f20044414882d1bc63e244438c2526a1378e22c882b105220b43d68f89110e45948ab817f22d5328e1468025194601c43d890970f2e157ca2885f7042e378c33582a1054a08dc1d787751bd6389c70a47758b3e193c3ba85d89bc7328c10b802500e21eb441587b1212e17dc6f18ded05420a9411b83af211e3bbc713c11d0a7e42a26f6c0710f5a20ac33084770a8659aa6f1d0871bd933661eb82a2994708a410b82a10cc2328c6fe8b9b88ae4c325afc0d719f1287e2fb8e928ffb14fc47a428daa420a343fe822904623c341eb8ee48ffb0a342fb87fd143e11645af88f5173314fc67b4b5f845208c478683d71a11287e2fb866b004a334c5cd8b99042e287ca28879700e233842af87ad04ca09842cf882b0bb21b7423193a105d6321c66d4a1f845208c478683d719ad1ff61468217049a2cdc33587fd0f2e157c97e8a1f04ca09842cf85d90dba) (q (ReplayFast.packedGroup 6 0x26400f83ed0842329c037800726ee12fc6874ca7821e286c514848f0942034481a45bb8c5a286c01e846500ce10ac76f94272b1913562c18a1b19d6108c65385bb2a5a135465f890f88ae1794b00890c89ab00f429f8465083a164476f849527e220c44269609049a441409d850309a9243608a957889ab14fc9f888330fa620b4412882901b6065448784b7121a13549bb45bb8b0633ac29c803d08ca108c20e85911dbe4fc4418884d2c12093488280d10a921284247840b0b762d5a653ca1b173652b441587ad194e5172675c583119a33ac8a684570bf218b4228853f27e220a44168887231e438c6ad84c52afe43d6004800721e9438e29f90e327e1463ea0881692ae253248828689231d33ae2c188cd229a160c4669327105220b44438ceb1b4212fc00490f5000642a6003937680130024006937699d7115ca4c48df80ce00f482c955101322b7481a80990276447416180bd0176043c93248cd9436237c5cd94ad105620a43d688cd28224c1c008800719d5233608f88cc91bf017c50d8b9b295a20ac41487ad260e001c0129377097e3482466d34500e608c468d45838c5a286cab08cc7175a42a42c180111a3e4ae4425c2371199160e854805f007a11942f2862d1436349422d85832572047c2a488df19da212c24a952491bf149401e846500ce0264096801f11be0fb481a84210276484e24a92bea1531794a9c45839436160a466c03d08ca2334a0a942707da10844669415058e1194aa88a1b00ce127c24d90a922fa132c2018401222e1bcc22480ed0dfe0f3ca6848cd807a1194aa8820704265572465c099025a007c1f68421092a28a42438fed096e23344658825103d003e7c29613001e4982425c5250286484cabb800f2b6e212aad0c099064656ba8b0c12122c15586aa28d7eaabb49cc04655458042047c03787b1212e14d481a95418276434aa9cc7651dc954b601e951eaa4b1084a8dc3ed046e545616394150b7e076aa7ac02120ad537609c8956a9b30b54a9154c988ca019c26681692ae2532422454d7890e5462a68c2372b0d5286b008194a8d316442d894a1084146369f8883110661f4c4268195231a58222abc5570b51514e2928f5aa85b1ec47d3853509d1160e0088d1e858b0b142c181dca73320c49b25397804251429bfc12b2381329e2c28217194d4dae2af95a0a6a3026409c533b846e085c16380bd003a505295cc2170b0a58ea93ac76d107620ba50ec217143942a6234956503ae437c90381bd215249d295ad36b2a154aae11e8fca99d7560c675529382d2024a940c4692569494e11d858b0cd2188a914c70509d11f5611b87d4a41f1bcc34a4861a8c221849cb520382d255c28ffc0992b5d47f63888d7aa3d3131408a86c6a3871c4477751618e2213a28a6ca1b198544ee05981dca26b04ac8cf5115a33e015c05893bca1e7044403787ad10564e82877d02310794376430927ca1af08f4adc50a980ce098c99d403988d200e25e1cbc317820baa831cbcd17920baa830c5390a4235c2827c45708aa36e2808d42d25013fe611f8ff899b308fc3348cd89ff319a440d4fd9a71a251a7ebc50309413eb63428ff89bbf377c7724f1982660b1c1bd4e23858e388a672c11f19c9399e09181191ccd3c36b128e67023a3902760ceaf240d2a46968810a947328e454885b115253abe109820705d53aae4a285af12b538be09f904f27d1389e091811f1d5d388e1fd83f90abe121c94942f585ea530c0088f009c2714fc74c4e0f898a39e2700d33b03e60baa6f6c98f0532271a6f1c11920d9377e77785430a5a3aaa69cd5b3017a0adc1754cff823e048c6ef4cdd82ca0baa0c1c1832a4124f64f084b3127932c611f93c8995f115c7164ca381ca4372637c0111a25060e0c18c6b8246220a61fc70d09d130ce5ba8c32987b043ca344c398132049405b4c2fa2a233e2616c1191c81060ea4f818297f74c7c91f8622843f109c02d4187884e106a0c1c18703063d94774821f1dfd2d960728259806e015210fcc6f1d2e11641148025026603941ea82592cea06c40dd821f027614749ce882b105220547c483f9010e020c243824d004e56cc15186690a8e14140b0850329e9096607283d503620a7409d824d2ce5061e0c38df904b237c250ec57f2c75061e0c181871bf10ec6a8a83fa830f08a40088223030e377c5f98e1317e203943338055226a0a9a0c3c0110452088c6fd866729ba376a0c1c187143a2d9477f83b1030634425b2cdf9030f28740c38ee5004a37c45b28a1f00dd2d96684818388b200946f1818308dd061e1148011004a085c3ea963b0abe15fc1fd8817105a2d9491b810f030e34a469c854327392d9601282172c76157c1fd881d213a15fc008930919bd063640e87a921e9060e0c1818d0f410966008811f04b248da50ecb651dd22d9477282290022009410b8a1d1bbe3abc67d8c2d185e1164333967b05422fec3d6824d07f201bc9bf8487021e035c8ff4a1d9dca009450e94c11dc930de0088eea943b122c50e4bfb902620747c487a918d5287601283ef07f2287440b8119105a372c23a8e0e96cb08a401282c716ca2fec6f38ebd19fe30e461b84592cf61eb440a806f07f6043c2af952497f70b1c1148011004a04ccaae83d506f659d461e8c3f0dee33745fd95250c1a500c15382a30136) (ReplayFast.packedGroup 6 0x31cc5d293ed17e2548415a82b10452076a5f8cc73174a2fc461e93ec97e331cc5d2823b0d1a31cc5d294d10abe4fb401283fb246e205c41681230d1a4c9c642937926522fc2a68c2b305620f5411f837aa993119c85653ed97921a34916c13124594c2e11d82170afe07725d2d30b18e62e949f6857f18d92e96ae181fb1742008ca118ba4a8d31aac2ec53ed85b60b3c2d582272b86237c16d82cf0b56089c15a82b305624fb40ea8229048a184430d89b3137e282c19f8bd12c8e2fc2a26c1ff28454fb615a82b1048e07529f1c13527d94d8e99392eb23394d2e07295bea6172fa434692d18d061a4c07284932b7d4afe50d80f4a50b0acc15883d5046e0dea932c9bb13620cfc4fe518f824e01e25f4cbe918e5356e45288a10666229a5f4cbe91ab5434609889329ab729fc5f3c2db059e463c5f3823b044d2ff60878fa097d3109445588cc94ff112c53f4be7856a0ac42c581d8974b237c5f64a7f8afa4f02465c2b3056e054c09481048d1b237c34682db05b20b3c16e906314fe232c5d28be917fa08bc6ad882b0f5a01cc9b1810f231a2f9a6adcba51f2a2fa25d2c45918464c2c4658c2314fe31cc1179363174a3022649c82b10521eb47c490d08fe31fc44464a7f9846432453f4c65809e007a53fca7f18ca356c465827700e6043c1228c9294ff0b6c16c868d14fd49862459584a3fb112c2be8620900f1224403503d81fa04e2632c8cb04ee0b6416783e3184640f462683b518ca18544e65113a19a4b9281ec8cb1ab6308c13b82d9059e0f8c62683b51319356e34688cb1ab6329c1158c4c9ab71a3416d82d9059e0b746ad90629f5f10b49aa4d5b919609dc1148c93021e0ad41588edf18aa00949a287af102e356a76fc245231d3666122857f22251a36608868c99270b6416782b305620dec1c1871f07d51a363468c551fb62e8401188cb04ee03d461193ef17d91a363468bc1889a5122346cc4d1782232c611827705b20b3c1f1868d0d060ed43958c6585660ac460fc9ad136e0cfc4e84bc1848e463a5cec43109cd1a463488683056a0ac411c94bb1782163c0ed48cb91be308c4658b9c982301944664bdb80ca41625cecb9d17d92f0611c8ede9777008496c4b9d88b22eec5ce813f022252045d9c82b269620a25d2c459231a043c9858072973b2eec5e08ba5229a2e725d2cbc1177646345d287ab1f12043c5d082b3056e00a481e924502762f6a5d2c10f22ca01cc5d9812d04622e92606c11d00e52f068fe8c0897772eec03288cd17812f6e08684cd18c92f0650f8bbb178204ac50f8bbb1782307c29c82cf05ba52044159095026e30340768d9922c12f068c68b9d233e324c6084bbb943e2f045dd80691f5d287e22c8bdb143d3ebe22c82b5056e007c0138ceb81063e2450fc8292901232e61188df18920b6c16c82cf05ba3ebc465906317da04449308ceb0452287c0395261822204fc81e8ba097b73e247c28e2e91973ebc61188df11952eee09d82b3056e2eec5e08147021a13345ed518d85b20b7415982b7020a4b44a9450e3847633aa465d0e317da232c8c651fd80d22332465c4592902047c41588290f5a3e240378073000208a404188cb231f0ad4158858b03b5463622c82b3178201a4a4090591052009c7c4924501062f6c09d9570a29b00849f750e385b60b6416782dd20c606645f64fafa5223122649c53900462f9ca4093051056035c40a93e32b7d232e15982b7027604fc0a38c111196324a76fc2170fb9366624395be9abf0ad415892849ab70fec2af81da99d708543ee4ca785b60b6453fc2cf05ba418a487c71113f9237e03382b5056e5132466c03720b1232e266810c909729fc19f8a6c906f26ec4d88333139516ee4a6894b0666253a2c1c0ed016d135605c83050179003e2dd914d0b76003c26a8583106e243c01e88cb0a7e4fc44168825110e019c82c84650c5a358406d804b28d246344258d531ab1232e29f93f1105a2094418884d1056061401e84650bca18b40338099282205a400f910507da0934210960923fa360c24a80db097216b430048378bf218b4228918f0a7e4fc44158815121e356c7d78d608b77003c26a85830c5a286c4668b9b295a20ac41487ad2a5a33940378073000e08c4ac18067007a416450d884b19d1003e26a858308ae17943168a1b106e16ec29f88df08da33244158829212a15249f38cc51196003c65f48cb897e00f42328a1b00ce0264465812d003e035c1f680b90842121c65391ce91bf13542c188370b76152446f862d007a11946af8487091e33aca8d842127b60232675c53f27e220b4443882b212a20a467591611b3133ae67593e71ab1357e46f8a1b0c5a14fc9f88831109a00f42328edf058e546c21090e3121e357a871c8df0a7e4fc44168825110e20a4411803d08ca115c24a892f194e55dc05d8d6101ae012ca34918c9dbf00f4232862d00ce04e451484210b220fb4b04801f049a026c04b910502ea4eb405f83072725237e316853f27e220cc3e9803d08ca019c04c801f284e0fb4210803d00ce026400f905908ca55442fc961f11be123c24883ff0d2a128426880d10892156c0864ceb88ae179426390f52a6d003e08a800e906f179450d85bb173652b441588290f5a33ac672806f000e20da675c62d143652b441587ad1052017c01e846500ce))))) (q (q (q (ReplayFast.packedGroup 6 0x25844f584db13f907ae6d2822d045e365a0f3c30505620bac0f581e7294946460f591909eff0e2c7bf53aba67e1082975c0e523614876adb92eaa1ef008487b51158e1227f2883c5f50891431621480312229414ea6087f3800249123ebc48b27564d9236bc4c5220e557a34ec5330e12557a254c49124b10f1621b92b6852f060c6cd42918046487483f4203a612047c86241e192be07844ac869b28f61b5c4ae89450b5616b44a8895b2d3e080c49a84ad0521080e101895709520a46208895484070c3c0f68053044e0a444a4829b129e0e2c14b820307da02cc0ed420384ee18b4320866312c615342a3817d09d6414c1e241e192be225c4ae869d129622142d581e112a64ea425784b312ae24d44a88203128a16c4208895a84070324368830f00a610ac076841323d6163420080bd20b2026c49784fd0a8a42ec33641e192a216ac4a581e112b616c44a284030d76124c23e969d016d078620193d70aa625242088fe712aa184430684ad128e258449a83550d3e10ac3f9804300a61f5c4a281e104f2080ab4ec053085546460f3801e9eff09ec7bf9191078115562aa801e8d3b257c0e889452d421b5c34e969d12a55a864af85b112a2256cb4e969f88224ea2b4ec897016602b449a8803095a254420989548df31be43a6569b825637227d7c48b1f5e4d227d1c06708d63e8a96dc53925b64b92b4cc0111dc55a5e3a283a70a2d599e24894e4a79b2cb41998b468d1f1a3c34484d28c0f42540c28606a78f122c9e684e897131a3c33f849295d32d841524ae797122b9c2d68ae8971316cc2d88b88a6ef24bc20b801ea56f2e44194809909a249b2958c023256d49569589254a5831334989859502d6485c960530f891e4b8e2489218a537061430452298002530286ec15b02c256c2844c48724512e4e08a90d4969f00349874b2188964b9a58ac15321112c3604c94b7297d2c2e000929a96034ddc97143918ffe0e4257bc39d07c92bc686e93f0958709ac7bb435788fa11ec0854353825648c21a4c34906ae0d641a98b2886af0d24580835715e10d261a6835106922bda181c2b106060baa560c35506862c8255fcabf16162b042798b14957f2c3455f84ed15852c3627784f116192c9619a834f068e2c925a5d3c716962e4c5a755c985a60b9407652eb806e10948de80591fda16fc9c55245a48a4bac9d0553d890e1382a9cc425006e016a9c3d3872ccd4f1e39795c8851b1d84a9e420b84160a3293fc53924fd4a1611b93c687875544942438987120f0a954c12b255118de22f8636a9a315e4a9c45c7861a171a94ac09925291a467ed869087230e44a6842c584360b12934c4c924d12b8eab48ae2996319a4658559b8066566ab4ac6b12a9554ce11d9532ac370344b0d4c9f974a327a9c4c463271152fe09994bea4db01a49365007a48e401a31cc45b0c715a4e37c8448ad23190428855cb8a6a4dba86cc13f0a6a122c26290d926aa572c41e568f81324a548c450f7a1ee4c22b46c10f24995a2e8418ee6acff026409584cd0276041ab3dc13b262559e622e80611f121fec0069244a3bf11ac8bcc08f22f2477a96ac03725a959de09d81490a2e3b9a8b7c11908be04fc81187ab260e0004002916ea6eb119c9ba56758f5a59ce41593fcacdf09941e4829cacd71d2c1e483acaccf3fcc77553b5a76a138ab32c473090e433a8d2c425006e08742c2805b2972102c21a91a4acc704ac03b565f843a50f2b2ecfdb257d38be4158e2f105159360ff93b2aa7306fc2d29538ac93094c99752e188e24b848b5564182624702b1ed01504d958963269015220142168ce90850f714dce2f29372a85b10fc310535f8916047ca16935ea543117c95053d78c864f5ab11c6d51ddd4776250841a96d32da48ee561b8a064772b0bc4592536000499751c38e12470ab09c0e5026606c2b00c22b2c8157fe50d82f4abc7005c02c55db98b62aecad855d787360e9c0dc55c9969657245c9c761172557263ac8b4c97271d9c5c9553d8eb21d7c5a3469385ba1a4c250408181020212324c64903ea155a945d53d023e4a2c4238001213a4c1aad0c4d12b4156fe2af94e4ab731334491533daac64cf2a55c4cd00d252aa717c7c11f1238baadbc4612b5f00dc20e85bf00b156362f290fea2ef15148bb418da59a008c014818caaf314e4972882b212a0614aea55778a9a0fa44e554ff8e3e47e2a22c11922c9485e0979444a32f00c4a7f517f80e61ecc3d888671f4e181e8bf8606a2eb45d40729217042a465aab0ca1b0305171e3c285c70dc14ede2e38fbaa31302648a1806918b62aec89793b701c2462417553b781323f049118cf9092611ec9db4c5b8cf6316a55dc6930d06124a536c119181d292e55d8ab70ebe2a82523ca47149629b4532833514cd29b61a3833b14d9031e06280c70119557681089ef13f612944f349d18eb22742aa9c76313fd54e62f7855caa6f3e74a92d2eb08ed546e7df83a701195346376831aa7db162c0eb528588ca554a642c11900dd1e86014813f22de00143d04c25887210dc1cf83990e053026212965e96d72fb49bc882b10523e2422c868d05660adc5b58c0900d241640138125184a020a5b5c7ad174a1a345b58c4d02664a1261ec03d08ca10725f4c13117e12e965d28be918a92fc6341869305620adc24980bc974b) (q (ReplayFast.packedGroup 6 0x3c411d85df28fe470451181bd040e075c40181f30541288e56b8193197230745ef8119149503c647d83e12416177c08080af034651fc8e083c9014a01b439480f105160a3c5118193183a2f7c08c8bdc944706f40f9880303ad03c647d83e10e52482c2ef8101015e068ca3f81af01ca0f2403680b301ae288c5c580f09447470415886cd15ae3abc12f82a10452074c2058a8f1ac2366c08d8a2281e3177c32791c1056203c49c68a911d5e064c150825f03a6102c5474a91997232dc64e886119652a3e0c18ad51a4503c60788d608bbf085c2f085df03a60ae2279c9ff13de13cc4b44a8da716106c23183ec85730ae415041179cde3ccc08b8da294df1b2c366878a91f723ec5374a818afe1782537c101015e4ebc8e08a0312a128ee1188ef6947358cc3294a2395022a3426c8a82937b26f475681151cc926f6090811b1c7d23ee18288fb042a03b247dc30511f61b44367938b01d923ee15883cb18be48ea036c5ab060e01b2474c43d2aa91dde5468a6f068629321e2c933078a4442396cadd0b5109d62d385ed08c62b5c32941f7956e2ac45204113873a2912036c275020202cc0368acf137a02bc8e08a8f03ee044c39a947f0eee1cb48f585ab0daa23a42158eef01ca354a396c0b3159e26f40578a8f03ee044c036877723820c140808abf053209d4158872d0e521b544748eef140623ec0c985b10da2288a47fc515145a3b9a396c2e705be491c39648fb91f612bc584835916e123ee5bd8345167123a651c84af153e16c451d47778d7a02bc18282990b56040436787770792064c0f886d51dde407c404c80911f623fc1a088e88eef154c9d782df0b5219743bb411383ee26f435e8acf0b560c141f086690226154c3bbcaaf0b1d044e0578a8f01662b3c3bb866907c20f2c0fb91c1060a029455f806d04ea044c08080ed14360144548872d222205c40c98a390da257e451684af17890f1654b925b021507de54780af02022b3c14c806d04ea02cc0fb8ac70efe0f1248ac3c9275907de05989bd03ee3e3c18280a5015e2b3c14c806d020203b41f088030b5610ec20386d5201a3bbc404891483ef1b3c0fb8193079200dc9d64ac7958e2b345b78a87946e16c45434acd966a16c45664ac7958e16c45814b6f8682588a547ca8f159d2d9e0288724940b12143818694937b0404567829900da09d408980b3056202bc0eb91c1037a2b5c50289bd151f06bc52149bd93ea26f43af8b67095e2a3a5b3c29916ce3bbc1a0899496cf0f8454b885c95af1b341cf8192959f2afc13a82a10226074c5004abf80da09d414982b9130216c450342b987361b3c0fa819280db04044e082b900da2662522ca9102e1280e1ce83c928fe4442036c11314060294522806d00a22782522c8c1100501b64f080af00da257a3adc60f08021142392c1af01d901b61828113015e280c05281cb2382035c1a08c511af6342403688c11006009c02387a3102a0fec7718aaf07922d6215cc2750226071c0e982991172291456d427583a20a6c5008113820202cc18282b10abe044c14d8295042a081c13a81af0792068c0d483e11ef20c0c7d695f90ea20ae4368867b0e4a16b45bb84af16dd1c962d5842b0eb647ac39242758226085491d4113860a09d4adb8113155f10940764113ab6e2d9c2af8113038e0a64522cae7082a5292089c55f04ea044c52181d7037a2b9c3678c3494871e242a641138abe075c0de95b704ea04045218735275e0b8c1cf839b186a02bc2af90df0116481c0eb91c1020a29142d583ed082219745578abf1afa15947758d63022635ca55fc51505ea3c345678abf04623b8a567cee7023a3ad2557c515145a2abc17a8ef2955f36842b28db6948b44447554a4384ea157c08082b110ba1b3c57380af0cd21dfc8e08a9714862abc5e98c37190109d65b3855f079209d414c8cac84eb291421a81a30792157c18282b121be023413a8acf2a0a3eb213acae705421b3c0fa826104e92b3e2af90df07922d9c1498acf0da2064c0f8872c959f291421a855f21be481c21b8b6701660ac424282cb2c3e54fc34a4a4596ce157c56b9002946b2b3c51a8a45068628ca567c51522062afc1ac8341159d1d6e507969d138227ec50883450eb63bbab4ec515145a296453d83431dcd56de4f085b312f14f5e51b85b3151545fe368953e95af0a6486f80b3081a0f242d580e5294a10ac0de81930d9e2b5a801c3c916ce157c656cae717171b3c0f8819296cf157c059801b087602bc56981d7081a0a6456d85ab28fa2cfe072842a95d751f444b4ad391ce16cc4674ab38eb23bba15cc2b913b9290e52c85ad14a916be55985af14852abe557834306b228d42d98a7a955f2abc1a08a450b662af2557cb3f0b5e2b3a548ca91020929d65578a750686294a0f8c1f115a52b9e5738aeb17152d6618282b1248e529256ace5505ea386a569c1f72949136e26f84dd13cd0f161e289dd0b622a2c5ac84dd16cd0f1656a8a3709b62b4a080d003060a0e641948fad015e0f145c8810115b92f765ef8cb3190608c43888a5a978b2a5c7738bdd195a2a76118871122fd2a5e54b8bc502422f4a54bc11f024630c21e2c399078a459c5c843c5887a0f12518c399065128b65168a31152e13cc5534a3189e213bc54e4a2d945e28b42768a3084bf00ec12f808a9b4b) (ReplayFast.packedGroup 6 0x97c057895e83cf245c4a9405180a2097c0f382fd01da02cc0e380af03e200dca5240ed815e02cc12f8193060a03b41e6896480a30c140f380af04be064c17182b10d66071c355905d01da014444b94a480a301444a842fd815e097c036854312b9079e080825f0b9a02bc0368ad705fa174c05988fb109e21e42a181e709b2258243ccab9068629e2427c25f015e251a2e9c55f0166174c43c8a5b149e297452c87591dde1364427487992da188c4b5887892db3b4c8878eea92d7199477448799dde20264b089630eb2257a351c2791289174e769855f060a1acc4a3910f1dd6188c3c286aa85fb1734057825f0b862b5c036810110123b4c17e86b30ba6171c3518a568ba7298c52982791dd22aac2e98a3c85fb3b4c059895903a20bf4351d10f1dd615fc77442fd94b6293c52e8a4914b228cc3518759072221e417e4809815e097c0c98101016629d447d8809035e0f340f3920b095e259a404c1cb0202097c0578809060a03b4a5280510eed259e53d8abd06862962427c84f14a1173612f806d016617341f481af035225964a9920b274d245e257895e8b9b097c48b80a5015e17344a84917860a0ac40c982e320ba03b20f3ca7303ce2a9248aca87151523664ac895f0b6625122e6c06500a2173400f44dd815e13723c3c5250a423a7a2a1c1af2bbd13be9eb8a8489bb04040c9839d28fd097e0c9839d0202043ca3f84dd035e444412f830503a601b426e81af07d21e2488880650f0e071c0e6854309dd13760878193073a040426e947f22221374032923b006e2364a5248dd9dd6048408d8e4091b3043c2e6c1c700ed13ce0df869489df2b6c2f089bc89b7043c26d8da489bf3b4c091811b1aad13760808ad703260e741e6920b0166137c0c884ed09de1374279900b08c21bca279c9eb095e283a277d20b137627ec4ff84610a2e132c80589fd068a2aca276c435086e145a26fc10f28fe137c77384a324621ca481089bb068a27f226fc1f91ee61a04345872709da279c26f89fc89db13b42788a11095e27b2276c965095e25aa0fcc4f303f225b427689668947440c77342979dde3b9c2968ee483f313bc27889f283270c1403683e3032604040d181a928fe06bcafc8fad15ae07e42e68ee7181e03945d38687052e134c2518fe317e6147c21a8ee52cee4bb22e6c11b181507e6afc86d103f1170e56b806d02020c141cd83e3032606bc0d181a90da257e4a3f826d03f2128e14b91af246203d4640811b18250a6e136925f04dd07ce1cd81f303250a2e810895683f328b463441f18946239a0f3c34314a103c602084632bb101b60f880af00da482c0f380f112bd079e05781f10166254a078c4af01e207c4057895681e301b4905830503e202bc07881af0e4a2d9c0298897294a290c0f3406d860a07c405780a501e20f84076805300a207e4036878903ce238c00f41e78166071c0de8c350da24ea2036c1e7060a02cc0f880af01e20f8407680510202029450d811300a60f2c03682b10946529440181bd15ae217436895f9145a0a6c335828a8947236425788dc83cf03c418283e101da014c02881f9016607c405781e7094507e615886cb060e173442e85c3037a07e4a8244a385622a4c4738aa3294a128c0de8a9b0da221720f3c0f1060a0f84076805100a60f2c05280af03e201b408087870f121e044738a7b157a529440181c714b2079c1a192fd19050a2e97e8caa83f30a2c0fc48e99436352cab08e1a83e307c40878101014a51fc08581a3086e23a212fc10f00ed07c60f8810f00ee097a0f3c3050326079c7e182a084bf01b412f82b985721cd66b0811b1b350ae60918ee884bf07c4087810104be19ac39a807728fe0c14080825f0cd61cd415c80f10b92085c0f89111079254140c942b9821e4704a3f82978572048c536425f842e043c0788101060a097c35e81cb0b9a15fc2c2829705c61a1436689150e561e2c39a93af28fe470415c89170bee399a48bc12319010ae617382e31786046c5e94297842e097c0e58296853304546e5429783e20a5c150839b16b1097e0f882b125fa097c2ec81d7241606f442e425f857207c608791c103a604040368299122e0f240d183e114060a5414b920b04be2a3c08d83051ac207c45e14a8f80da2f4c6cd819303e307c42ec425f922e04041e481a31406039411480d7024604646078ce90326008412f8e5b1b95280e087947e922f0a5c0788305038e529402880ec91d3043c08083050562029403c8a03152e23a40c94915852e03c4182854396ce52921e2c4110a350a5e034806501660a5c88881af122d0a5e05980f1088e10ec034806522220f8439491eb23922cfa078c8ab020203c40578297075e25446f6834113710a6e6388192852f0a5c0d783e11dde3b9429e89d8852f2454052810101e20a6414980af23820a6c03680b305623b9414b866b0cce19842c287351dde3baca3f83c51ada35646ce8543001e350c977943d19890f16b4c8eea852f47046cd83c51e662d7414b43c5a3d60f147ec491581e20a6414d806d03ae06f4af18a8f122a064a547c6cb0d9e17746414a71852e3cca474d47f0216068c47481129447251c4a6834312c123ee5278a7106862a521acc35913860d044cd435986b20d144c545df886a1072078c8fb07c2482c05781af03460f24052806d0202))) (q (ReplayFast.packedGroup 6 0x3b4a8794fb184e308c4de8e91146f47ac98d9210946b1d843b58aa683c31fbc43d81e0946707fc9cd4a2daa3605d2508c0292561281602085a70839280e29893b486a312fc8d5835109c127ce38892cd09164d724f6d0df03ba02bc8b449eb8b164c3c8f5496b821e04644b549bd937a122c8af8817105a11d474a49c3804a04642629354937b122c8af881d213a00942988faf29823214087896b1bb5261e225948b24d2154a4bfc71127a525f637a923e92ef10ac9d84975891e02e24b9c35d053925b604e8ec092d7208471c49678bda15242a6896588ce196c856491780c25a1a3b7c76f26550e360c0838c922b0c3437048ff873e440247dc3a72b490aee352834b05750c4e358831291c3132c28848d98ee60dc41f248d781f61b8a069c0d326f9233e23c92d290c7121cadf4225817202ec1638138842310c428f936c806b084401a80330449084602b805904223e1a413c45908ae353a3cfc3e122ed1e162f2845f104d1dee2d581828b9b173422092d08eef30445eb46a38b225822348c53127a5110662488df0f0a110462e460385b60b3c11395b48bab0b6c16782270fb9009e3bb85d51892180c013822f18e5180e16d82d9059e0b743018c9f0ce2418c013822d0452317462694190d1919c62ea8c488c073f6c5e445d598ba0b6c16c82cf05ba1a4483188df16d5172e01e84652a01009e46f802681033f7c83f402798ba1a342e58be90b96009c5d2868d05b60b6416782dd010217dc83145cb804e2dac220c68d235e2f22040cb6b17a90136129845f0101009e62e877b03f6180c5d285f90ce219bcb0a85cb0baa087461e8ba50bf21a3415882b71742009c220908b2ace092c3518133016e213c06b87050c0a0134431444198f632645fb845704a600a4040402780461e7c013841d088241623cfc0492846221cb2b8bfe8eff0de40dd477b98ba31243018ba50bf219bc346877f0f3e1dec087813317a214c445cd08100e521e615882b71f41213e15982b107b20dfa3cfc6b30d191dfe63c8ba50bca43fc43396888ef7357c5f846a38bca31e2301c7770d461a4430146a38d4631b43bd8ba10c061dec3518c490cea0b3c16d822705660ac40ff896f12e625d43cf82431dca0ccc19f89770efe26123cfc68d235e56d23c3c7671ddd1dee608860391be2fb462e8603194e4de434682b1056e20ac3d68bfd00e5180e16d82d9059e0b74831875b18ba1a8c3c382cf05b609dc1138ba122a600843d992d90ef6219c301478798922f2446f878596d631723bdc55f2b851dde2fc875b974a317239bc2272b851af6ac58fb68d73260c4bf85ad12f91ace8d78be88d5704d48cf46a38cc2196432f93330d46317435586b317da2e8401182b505621164a11847103f620ac40a83fb0abe0762359c6610cb24ccc32f86a318aa357c2ea908a8d571a3432c866101ea46bc62a46a38d4631745e48ba120fe1eb44158bbb08b2421c60146a381ea504c2118ba917aa323464d90870e6e41fa2e6c68d18b9170e4da8333138516c621191ad087217d4203840908f216022d7c39301821e7a2a9c58724a9142629b853b1d6513c6284910089df27ec4fe875913fd13763c38ea087fb009482283fc89b725243518946895f286c04583ea888f13348ff43058eb2261a17ec39f0ea109d637d8f9e84bf10dc21a839d073e146a0fbc11f1859022e1ce839b011507c622c92e083cf03d479141af827e2eca0c8c2092a09013e027922480a30b1c028410185ce5552076c43b088e18a201dc03b011901b6a7d84ed2a1a145a028c30500da014416f83e30352068c0d783e5020203b40f38773037a0294a3f804128ce007c0328191118a226427884a283cf03b4182806d00a20b7c1f181af0166136a076c0ed00da014418282df07c606a40d780b303ce255a076c30500da014416f83e507c606a43c2895c80a301442d5830700a202bc052825f00da07dc076843b03e2200c46c41f184be0294057805100da07dc0f88193082a13ba0f8c3050166040412f80a50b9a02bc028827500da07dc07685c30d7a074c17e8b670eb607c217eca370eee297c52682791da507de2d58fe5009e014c0e188d7003d03b602880af04be03b446c4193832616bc5564193832628f42d68a3e832716c42d98aa881db13742e680af04ea02cc03681f70a8601442d580a504be064c1ce82e315ae04040e980ed05fa12bc2a9841311fe259c51a85b114ee2ad41a18a548aa7072ca5244af91ce238446742fd8d7a0ac42a991e5082a104431d8803088a2812076c6bd03a601b40fb854304ea01442d580af04be02cc2038915200a47948fc83e901ca03b20fbc27500a216ac057825f0b8602cc18281f705fa1af40e581d30aa64794471932d03e252942c78b67080d0bf612f80af00a21aac56d81f70166103413a80510b5602940c982e30b862b5c03680b3060a0bf45b384ae8d572b4c45c44af85960ac4a5283ed0822103c51c42fd8f162cfc1f4427584be02bc17e895c83e316ac56b81cb03a207dc2a985a904ea401423181f10ca6529421c8415080d0bf603680510b5602bc12f877f07d20bf4306867485fb02cc2d5830501ca089c277842b291619d2028c30500a21ae417e877b0d55022e018808a85fb01b402886b305fa02bc12f80b312ae12bc4a946b3835e174e3c083e885fb) (q (ReplayFast.packedGroup 6 0x85c7ec523582564c92912c12b1ca14836a248f38a3ff04bc03b51f99af650446aa5137837a44da8e4d5e1090e56147234a5f8e22297c84651ad85d20b8c0b89078a1c7438c77083b91da5461e3ae8a0ca3030ba417181712bf12ace0458ab2a14f20ac38490a6a2ab1c4429c92e5105642540c29180a227444c9f3512394363b5288ccef7257e37ea846c7112119443e095910b8132441e94a926c9f07119c7c19074a2075394b339186a1cf4a446be50e588ce1bcc7cf4677824219da871c3b522153e7e2338b751f3e112214cc12105314366090811519d1433e03192d6a15b1974856481b846e206a102c237040942b611f8719265941a621482230b0a102c05981d8a0c714dca8150498886459a2eec6cf0d961772822c6f309a53e362148585043a3e34a66840b01664942820c7410a913e362148f8c89e709142798628a03f14346565011899a4a0a806c24527b1401604f9402a00708ec2bf9533240e4c7c91f4f91842a286c11d86670afe4bec15081911f213f3e8888fce93db08544f64fe3897e4ed27e1c7110a623f0a7efc48b1fad3f66b1d936b26753f5e29890cf26f13f4e83688289f8750d49ce45bd8aca16f42384fb580624b1c8084fb38e020cb27d5c48328053e8636796849f331dcc9954f8f876e0a22786d4951c7139be09191229ccf1c4430290912c05396e34084d29c83131471c4e3f81c201426f6c1d703ba06fc35f869490770494a3f47e790761f9a6d2c14908ba04647c54da1926602d4a724d778bde48445c44d5f87f64e0a6acc06909a242ea396c47f090248bc3964d538d764392691c54913f133ae243840a864f11cc86684e0819f02642ca8107252a05e406280cf064e02da65bc75d0ec2283a3d3c0db0f4e44824e2d47f23261344518475f937627143af89c099670cfc19e8960995b4404b4987509957047c7cc8e389947061493e46a3807a2d74232824d0d46108264dc425276132661a582ba991b04741188072850f1fa41434a4388e2290c9a34c8783d21942641c2d5208132066798d01143e337a3cec2d705c60f9215dc6a505761c4e3ce871298f744647724c79845a3a62639c2d705c60f8a636c30703b131a676b82531be9317e16a82e5044d30fe0628a56986f1b6434a4c358e2235b2607c87919450b7616e8c0e9717025c5c548d9873e23623cfc6630f3d09d63668274951b00dc5464c2d94363422392c30b0e492b061a78ac08aeb15d49064c238b0a4f02105c26904153076020945494b311fc52c4a0588c62812609c0e72ba5303e16a8c8698174f149d84c03822a4362007c17d001d063e365818e97ff438c8aa4bfd829238e21aec39906020d741f245d18ba21b7a5fbc7c90fc12fce1b88faa8f2f0e6c3cb4bed873609b25f4c507125128ee6be8a3b1dc52a6e6f98a9b1da92f765d28c8c97ab0b4c7e942bb85de0aea5e9d2b309c92f4608c8e62851f0c2414747b780421eda5e4c11d15612f1636782e305ce1b3483446b58d6a163a5e1c48b13852ea62348067174f132c88345538896154a5c5c0e123992e1e0e3801e94fb0b548244187806e061a425c84b06660d2c53e47038e7a1c0a5c2c537187d2dee15b924296ef02fcb0880b696e30b1c12281332cd918ae188862a856f0adc050940296df13149e94b518a622d425b5c4c928052d9e2659402927b24f44ea4b1b9dde08ac7704b179c0e060c70d4b0f962e2c6c3af8b0e96b3359c08a8d7696930de48e24b3984ca4dd2026c22f009a094c0008fb4952b108c8d6430f861e2a5259ac39d033e0f8a584c24312652c0e2988e9e95ab0b4416982cf05ae0b549ac4ad3a1ce00748a14acf80d200ccae2481fa796207a566c47b09252b1e185839b11f60bac064851a851f0e6c14783ea957f03447eb436986d2235a14ac309052a0f9255ac1a921492ace184829507c5171e35785c695631ed40394aada48e1082555d25d01252aa600c80b686df0c041b783e4954f037c0284aa5a03a55b2551c64d03ea194a54fc5ed0cb2193233bc53b187d15c61da811d1f6515ae2b586770ae12a6e1298ef8952f1c7c1638245281d2a560f488fa952700949ef4a91858e56ac53144f38e321c848f5858b091e13cc5314a8f96fa2dfc3b38b4295170c841bf4a8793fa27ec3b389ca950b1b544e98a0f0eba273a53dc22f25b123b647693de94f30f648bb400d9f1217943fd800d1f3929de36886cf083129d65c28b870ece2d22539c5a52b4529b616a82d102f1182e30586190891298e122947494bf10c43004a5d897e1c2491a4a5b85be0b441134a598a164f6a52bc39d02f1295625f845b2601294e197837e949f11646754a4d9032205c7d3882d292e1382524c45929824d94521c00125e528fe2668106947b148425f948880bb0854af1805d015e075201ac661044644c401a485f845e49f442f88691f1242747ce800127bd087e01b821e9473054c092920124f251fa509d20102a6049421e948c937b45f450943fb845e0fec74c496b893610821fdc9bd0abe162c7488e93004a48dc1fd8817105a11c49bc84551bb625ac74a49bd845608a47478a390e0a1c64390871f1d3a3a4c51e8e9b137a14dc22591eb090e421c41590952abe138471c84bf24823a5251ec537184e308ca30882b212a51d4aaf81bf1c721a54a8c848f137b26f47484a399d26) (ReplayFast.packedGroup 6 0x752619d23d05f63e6468d8ee704ee19c4619810f0a925b7cb70c06901322b7401b82770ce208ec32e84630bda0b0c05780b510060c1c02b84a708224054a7892deadbf00dc48f806901322b7410a84630bda19745ba823b147a121c88b940b01d20984175928ba5960e7c14f4d1b99ae331468d819919f530ce034809915ba3b9c23185ed0cba2dd411d94d115ae02f405b84871866335c662928b19f530ce231821515a6038461956dd885625427ccc043247a3e62b34d66910055aee32e826525960e7c15152b388c617b432e8b752d6e099495956b7a9e24476923914e9f333b9c2a4842b0a42276256bc09900d20b2c1619205252a48fc92388030c450bee11d923d0cba118c50d932904ce441496583ab05f65aec32e846304ce4b2c8828a1b247a5ada1eec267220a197423192cb04764ca450d8067247a5adc1d5823b02ea46d4a9381cb0386188c7cc829e85f70bec23185ed0cba2dd413b867104ce441488e823b04260a7c1ee92cb07564ca49d7816315ae05a43a8923d1f824d42139c02908ba2db41398084adb71c8431456d98e020ca2b6bc02328995b563908694a913522423a56d380524912b68c5490a622762b67d0ab28120ca2b66c1610e961452b65c42b229d5b26095807cad8f4a9cb62c2e5094203c2ac4c5392b1131ae6358ee4ad871d5c2a356c1a40a48bab5fc98913160ccc4c656a18c865a82b2bc44b2cae18829a6c1332699588e386962281ef1ebc4438b6c81132964908400b81ee002c044558bab160a0ab5ec42b11555aee0ba80d112ed5ae632d8546ad6f143c4bb56b5a5fe339ab59d31724d15ac628784208f7f046426287bead5f125427a56ad8a9625eaa1bc4c5023650da836c11b20d94bb60a4852125d928b6516808cad57051c5d993a0a67b133427690ab267954ee7fc85cf0f191fce3f9953aad530ed4ab556a782b64732b52c0f105d5279e25989e6ad47048ca8156a194b21082b4fc4592ab7046c262848b140522d681088b490a704647e9439590a6222c1ca4ae984ca1d0c1e58ae8958b0b1c09980df15890f2613283c9054554362a284670bda196ca6487412a1a07d4aeb826ca91320ac84a9488901f188438294888d431a8440754f9a9f2556a6e7d2ff1b9d201e2468806ad3b0f642a34a798cb61c7c53c54fd848a53f2b4cc435087a48fc31052df8c464c7c96f569381ca0abc09291b102aa4622b44d3451de1520e23384cd259642aca415687823635725fec14717f95a1621e88ff0ca51b5e08c86d6acaf595c2065683848a564400e9474acef054c41d5671a5fe3962b36c16110ed595e3799316ac7f10dc3104f9f974e3e7ab1ec5231b6558ce64293071c71303e60781b0abbf060c79e5561aac23cf28e3c44b0bda471c31286290cb6577ab11c5332abd0d4628f8350a02f296c80b5611aa423bc2b01c245058e4ee2ae5c11f2b9557e681095f58a8e2762af6c09b0132134aaf1c68f08911dc637887710e4d4d0e48f81389f1f1dc499547e7876e1c3429986d51f1e1f9c3b652a7ac7a19423d3c1ff02420ed43d34e5b8de6396c393528f80d24a3c2244fb5889a11ac033807b26864a9c1348fb489773b9487184bb1d3d4d4605d935123f5577e3798726abb3113c03d4b6b9f462ea45b5444180d2026413b8441046e0b1c9be961f0af64cdaae9c1231a11574608c8ce6ab8b341c1158d08ab7f380455555b78e422dda2fec2370bf956d67f395aaab4b08a4118967d1da5568e2a489569e433c8407a8e06ab230b1c09980b6a6fb568498b951889e747ac248848f2436112c2c584f2a3c74df48f1558f8266298c16380e5209555b61158eecaaab25ec13f89caa9f7039467c537da6fa53eaa9fc4d1262d54362f6865b0c9947e6af991f8a9c72e9c34a54e18b5a27daa66c9f50b5a27ea998d1271da5180638785630c011b2636286c92661525e5488ed2a79309149e452f5a24e35ea5ffc23b0cba17b45ff82150cf61a145ba92f52c7e1c9ca71548d8aca5642a44c5212d054af61638133016e02fc00e8487257a298a893c4c52bd941a68c98d649f2f3e5c214801720d2449a191c12906460422970c5f125c151962f795a2a8ab0874aa1543d891a12244295419a91e27ea938d2710505504e29e9464a81f08ac55853eb9dce4bfc6e54bf784b62fdc0a753db96c24bd29e4c65b27914f5e2a389f89feb3e1c7fa534fa69e44ba47ac4c51fad00d633082770ce2088c47a8034a7971c543c649658bda25928d3d1a7299133ae2af8ceaa78b08bc55853c1824e4702979c43125e54e9e25f8521286a11d20f3c1e71c114e6e0ff93eaa6fb1c7c339536d985a335a9b5c09f2b613f4e7e98474a6bb49546f85359aaf23b8a99dc44d00ca103488184870be6138c25e84489ce3287c738531b8256393a895c0e52bea44aa962c0f519a947ee8fd92c4a61f1594ac75301886e10d43a581610a354bee0a8888ea5e714c424595d0a12713143889092a5df1c44b3890fe974f119c5d352e18996112212fc25f0a8d4a4e2349292963b09e458e52d7848a5382969c6cd0132593c85589312a3211ec49152d18a9a0fa487189caa5670eac96552b18abe563a941d5c11a1100ce00b803303e6075293cd4491dd13f6609b8fd8a4bf1f4ca23525da57235ea92aca5f2487218c8b0523ba892546421b968e9fb3)))) (q (q (ReplayFast.packedGroup 6 0x9dc338823b29a221d4062813900d2026456e87c5016a02bc16582c3240a491c401862325be2d1ca7892090d2a1c54800854b094d1f16062813900d2026456e810f10ea0bec77284630bda19745ba82770ce208ec91e94d10f8a157c2c48af5240a0754305885d21463f0424396cf2c9e2c9409d88d31b3e3accb4485350f62425cab548d3a46e0fdc6b788190a6a4262468d23707ee36ac94e8d6e90bb031411d82770ce2118c2f6865d16ea04e404c887500d21f1457a81d5002e53442c492050c162b7491e885d054e0a84468911706164ebc47d85590a924b4c3c548d18476197413b867108c617b45ba80c50272026443a80690f8a2bd491e81d5002e5344b4a923d1f811f16062813900d2026456e88750cba09dc338823b247a55940ee87c525bd22c6b1e8daa90eb118cb5d4357a40a041a062c4632d760bec77284630bda19745ba82770ce208ec91e94d11a8a03141ab8ad7058638f45c892471006248446988d1066a23545f9877311620fe65518d1a86af08ec13b867108c617b432e8b751a8a02f4062858905f63b9491e8fc109265b3c1ab8e3d1865031611d82770ce2118c2f6865d16ea351417d8ee5247a47645fd9565087638f41ee92472dc22b7400f817302e2031495991fb05ba549c43a81c311b610acab08dac85f7118c2f6865d16ea09dc338823b247a0fe45ff82fb0b123f8cb6f80a9016a074405782c32516491c464c80308561b9448988c90966242ab6fc3f90cba08ec1e48fe305f60fe45ff84630bda19745ba82770ce208ec91e94d11a8a5b8c1ed81a9248e5b7ab71c23b04ee19c423185ed0cba2dd46a2923d05f60fe45ff94d1054e084c103924722a25b7e05d96a79f825a566a98b28acd70984b0ed54b01a957e6b4a8b28a4df126ca014fe38cba0bec1fc8fe3039608ec13b867108c617b45ba81d1251635141619247003e248491e926f07c22a9c8058fc1017149be32e82fb07f23f8c11d81d1054d452630c90190de6402600d81d49fc72ffc23185ed0cba2dd411d923d07922cce13b86711a8a02dc21589b9940a454217dc3f91372118c2f6865d16ea09dc338823b23b2188c21d8fef05f655947f18d4515ba2ccc1754fe384ca0584b354ec1840e3abc599d1512d4d239e3a085450f250bee32e823b07f20f24473823b2aca476421d865d0c460fe45ff89b905f6118c2f68b7504ee19c491e94d11a8a491c56e92bb05d6454459980d5093a10ac741911705961a5438a95f89d071adcaa54b3388c617b432e8b7522a2491c0878bff047604ec0d0819f28f24acc15382a3084207ec0e1864b222e121c43a879316663e6429b8d330a423a0c3df8dba9acf2e045be876116852cce7738eef08aa14b47f148e7847619743118463247a231c52088e6956f046c6b34a418cba099496587432011239e231923d0476559432e91d908760fe45ff85ed16ea09dc3388d452dc22b74b6f48db9482587455b48c7a4de2cca1e2c463078a19323e2d2b3042a10aa1fcc9b908c60becb5d8b91027244442f6865d16ea09dc338823b247a0fe46a28ec10f8a08ec13b867108c617b432e8b752d76351480e8a45248e0b9424f82dd018a549c9598225100621d447388db095a231a760c1730f89351600a801d012e3abc0ea82c305d609848a447c584ee19c444b96e115ea0b0c153830b016d0fe623182fb2d7626e409c91110bda19745ba82770ce208ec91e91d92aca188c98f843b0e0a3b0456e96e105d604ec0b994f1018a08942438fc1238a25948dd824d0a3a5b8c81783f90f7a4dec6a243f9a05e29343de87c507f24dec0028d3d27d234eab71c87f205e1ef49bd8df29d83025c76056e195ba346ab5dc23b2d75346e1759247019a106cacd842a966702dc99b81dd017a08547f68b298856106a4dcc9b925fe26e468d806908c617b432e8b7504ee19c404c8add168e59a413b867108c617b432e8b7500d226e468d809915ba2d1c57a94d1247a08ec2668b7b0b12075400b885d15f7428c058805495832c9457d8ac116520cec599485d813209dc33882a7054221749d780bb0856520eaa5914e90bb1334231874110ba2b1c0b291cc96f7026456b8b7b1f8202f25a3c099047655945a34d1b8cba09940b59482968f337496f49b993722ffc68d4b2d83a2188a57ac213248e3dd21aacaf506aa2cb41a38b4686ab0d541a78b2695eb2bd4589834b15fd346e23185ed0cba2dd413b8671047648f4a688099024a346c5fd826502aa162496992ca986708ec4a396bb12960d5419d896110d625324dccc3308c617b432e8b7504ee19c411d94d113721524b7196e115ad5b8e231823b042a4a2c01b891f00d2026456e85ed0cba2dd413b86712dc6428a945c65d04ca4a2ab71d23d042a534413b867108c617b432e8b75047607742c492052d1e043c034860b0abe0264b7150a3a22e502c85156e38a622dd42438fc12d9e593c09d8b25032f28f46b896e3032d2c961d78b2515f55b8e3e9902e9ae335c491b8eb4ad1f0264b4780bc937301a404c8add1866118c2f6865d16ea09dc338823b247a5aecb71846304765aec91e89b8adc70b0c923880325be5b7e21592b2937310ac4dc4f999362264c1aa833b13fa21ac4dd49b9931e26bc1aa833b13c621ac4dc4d1b813209dc338823b15ae02f405b842b1fda106c00b803f1d5e) (q (ReplayFast.packedGroup 6 0xb6c0f94737954609b432947359dce3bbc29695528ca33b9c777852d13b1170e1588ee48927307c2e18339069626aa158c8d31dcd0a563ca873d23e907ce167873683bf3b9425d898d135a0cec4db411788c617b45ba94d1052a0ac416581df202a248408b84930132026c05286950e92194c1cd81b1006e44440f98057039a1044311931f0a361c542a4828a89270a5415884630bda2dd408b803723e6077c490901505860b2c06294d106ae129418381f301ca016c05c8487092611ec520865109462fcc3c98921036a151c3a1878d0e0a5222328c8db0ca236b443f8f3c8ca3194443f8a3d1e89194651e8db483e744440f944a58386073400f843b0c4907ce183803700b2015420880b32751045e0ef85ed08c6248414a82c305960ac45ba80c529a219440f981170136029434a81b11216309431041f38bda112c8f586210166242a08bd4d1052a0ac423185ed16ea077c49082cb06ae0314ac9865114b6405408b8415082e07cc0d880b30ab227544eb84a513c107ce17085ed16ea07cc5a341178bda0b0c165895d022e2e1c21d862112162cfc455411785860b2c2f686231216035c5538b3f0ab206dc56d851d022e1cd401281232ba23b949828e10921706cc0d887810ee22c92328c1df0bda118c490829505962dd4a68865101322492328c2b106ae24920efc2950562118c2f68b750586031446486511216077c92391628f271e4c772490b85860ac492382cb038656c40e680e12b66189421d8097236a5872464c4630bda2dd4a68844b23d6595c310848f119221761b686528ca30a5416182b108c617b45ba8651012e1a9e175842b14091946062829505620b0c35384630bda2dd4923885d05620b0c32884630bda2dd4139801b037a071cb70826d0c464b2c7be88d90375217645e801e8ca3118c2f68b7510ba025c17592770b4e194242ec06715ba3f24b7046a78bda118c062829505620b0c0ef861f98be242c11341df852a0b0c15884630bda2dd4a6885f90c5a187c04b8099015a0bac888895303be169c4ac895b0d4e3aac2b4461f85860ac492383c9038e2b5c49243c9923e007c8888896852b118c2f680c507920a5416c82d11242244c30f8bfb052a17b423180c507920b64489861f006e3b944dc885d00a6453c57580991c7a2542575c0bd1d061884311843b1ed9217677285ed017e489c5bb8fc11c7a1adcb6787bf929632cc4a6461f88c6296c575429588c617b45ba80c518660a545f38912852b031423185ed16ea30cc3df8c8718be05f41e48ee529a217e45f8827318722aa405b80bf0f26005400e809b2bf22e440ed829510ba187c35b920e990f118c2f68b752b8607644898273209530ce8f98c330412086469c95db0f8b00dc3e24c33ab86076400e81bd016e450c92447bf8792118c06287bf2b86244c575c1dd24a2076411495ab0856121cafc8adb1b5a40dc79e43c988c617b406285f9174a244c1e482d112422bacb188bfb81ca06c45f9c3cd077e2d1e1cf92ca965b3bbc46a885c964b0efc3294aeb88c60f2416882df05c203142fc8ba51226160c4dc8aeb0c46076c00e95ab016e3a0c0298a8c95d7118c06285f9174a244c1e482e105be0b442c180371372070455bc91f124929a64a5894d12c2253c42586eb057516ee2dd8eee9483118c490874b078926e62f6892103b256ac7e096cf28fe2496888895c92430eac1d386528b07089c0ec801d0b050f2606285f9174a244c23185ed16ea0f240ed801d037a02dc5fd9151040d244e23185ed16ea534422591eb2972595c310848f00362aa446481d915463f921e4c3c90bf22e9423185ed16ea09cc05b80bf002a007404b81d92b620a540d884630376586c594429596ea0a541ef905d12173de464348d582462ada469c7951dde14b454748c98d6e3fda42ec84b14d2299c535838914c90f262fc8ba508c617b45ba94d107922bacb2b43c98bf22e9423185ed16ea0f243df80372b621f1604b80cd01c2549c06a47bf818a2574888947d013202dc56e8fe4879317e45d284630bda2dd492881d9003a06f4ad58fc12d9e081ca3f9189021610ac17dca59229d081e88882fb040e346a17dd52705d6081e8a196dc818b118c32e823b040e03149458a411659031610380c517fe0bec23185ed0cba2dd413b8671047648f46a2827305960b0c92387bf016a232413b867108c617b432e8b750586491c91e823b2652476421d92bb038610ac1838adb07911efe13b867108c617b432e8b75040e0b0c923923d018a09cc11d8d4517fe4ca417d8ee529a22b5c05c95f90f261efc47188028f7f09dc33884630bda19745ba82c3248e08ec6a2923d23b210ec00f81c311b60f223c9c1232d0d0f26aef8dac840f031432e823b0792081a151d0211f31081e0628bff04760bec23185ed0cba2dd413b8671247a53446a28b33024a081c2c4827301760a8c0fd82131d5e2bd492389212bf25a54b0e87150de204ec0d089251b6639fc3df8d2c854702ec13b867103aa0a9c150801707b6067cb354273967e26e2103c0c5247a08ec23185ed0cba2dd45ff8b33024a043c13b86711a8a4ca417d8623266e07740fd82071d5e3b048a893b9090e1adcafc961d0342067ca3c82a30842093432587930f8a367c68f8e171e76008413947c59dca3e6443f88b0818b118c2f6865d16ea) (ReplayFast.packedGroup 6 0x1adc8108fed05764b440fc8eca82d70a2c06281170cb60fa42f683ab074605e409c903d00d205ac89e854b0c2e184c0ee84931f9a129615d8eee82f30a2c1d183ab0bda031415181170cb60fa401394d102f244442528fcd0a9a257c4a78a350b7512961d183ab05a2196c2fc81dd0a9a1b9c30a82bb14d105e61d183ab07d202641de816b017a1ac42a59021106e05e2145c5ed018a0a8c044803723e6045c32d83e9004e30cc087813900d2026448f8add214602c4252828b0a9612ec7b695b12c3a3f0435b83292a1e558a25dc48723e607747e090210c2a0ca44a98912894b045c01380890bda03141518c33027201a404c8add006e247c8518487021e196c1f488d7207a44f430b81dd2b62059449e42a388c655445e24089822e196c01380c529a2118c2f6808905960b0c80082a3002600f4020822721be2f1430b9247245e48147d981390b060e9c19942a3822e196c0449001059603141f4802729a20a8c1718a5b094a0ccc09c80a9016a01a4969964f170e0c94a83869524d212ea199c3e903be0cca252c0c50546296c17181170cb6022480082cb07d2009ca6885ed07560e8c1d38583027240f4054806902d644f45c3854b0c2612922c1c3e9077a44444a78959128a257c4a490e30b6609f475143bd8132481408542a381120b0c06281170cb60fa401394d10546317c0e181cd044e247c7e782e7011e04e40b89111040e253c4a690e3066a3a3a151c1170cb6022480082c3059603141f4802729a2118c2f682a3206a2f141de8139015202bc03492d315ba593c5c382eb10d6473425dc54d094b408415d831d1dc10ef61f4820728fe0cce888894f12b225144af90e30b663a5a151c65b20020b0c062802708c617b41518139207a02a4034921115ba53c459442a38586040c32d83e9004e534423185ed178a0a8c1998b9102e2444404b894f129a225c5c383351f9d0cce16182cb07d201a404c920515ba2e1c91f810b04da0bac85581650a960aec77084db063a49fc09188b0863b152cb5689cb04fe264a151c0271dca3bbc29b82a3222215344ab42a39dca3bbc29b82c305960fa40348099240a2b7408582eb215605942a595528207009c2318b5d011e190ca794089818a045c32d83e908c617b40818a5b01120054009803d266e01045e286171fca24249179351016e04e42a6924109a203fc6569021137205e6aa98eee811303140818a5b022e196c01394d108c617b40449035178a05e4087813900d202647b68add1fca4d44243828b0a960a8c48942bb8ec6274a145c54d267a3e6a0bcc3e9040e51fc888894f1296253425d833302f1081e1948b910cfa077e04c835682f33b4c1f4947f2222253c8718ddb19f63ab4a2b8d6c811303140818c5f14b6045c32d83e90bda02240bc817100d202647cd8add1eda184c7f2826d244e153446b849303be3b4c777853703e7272c4d0827b1325022623185ed00ce2d7432184210112172a081c0c5022e196c1f485ed03ba076492886170c2a007400d81bd245e040c1c381f3027203fc0778f9b0926152c6ef8ed31dde272c4dd89b113fa0ef41549477063907ce16882e10b05040e91780c50cb6009ca6884630bda07cc5e281030a9a081c21591eb09224c5c9028ba70272444414542078a9a03141f484630bda47c4103813901fe3e6c24986511dc9081e95b947f040d040e081903d2a4e29120f9c463011a5a845ae41178bda045c0f980370e36458c15d80a909490aee0f980370e36458c08b8463018a236c07285ed202a275c208892115860aec980950d1482189431088eb09962d245048941096627a215dc71b0bda118c46d892103e6039406282d117e606e401b9163022e2dd416c810f29a217e42a387570e86194c1d0874914421ab424989bf1366282c4e68a0d0dda0aea3a4c749013602ec24388bd1eda256a512cee51e661e946cd4749a79647d43c6471b88c617b446d9015022e07cc4eb841105b22484a688139013223243a4867d2d9e558cab884370a921884356871b2ab9275e23185ed05b2248401b94d12142015c02c8139014601a44648f6d0cfa4c7cb679562937340848e2895291b707cc01b81170bda236c05480af094a015246dc1f323e603142f688db137227562318b752c5e00dc8b190a104124a9c208959b2b62576c9a549b988c617b45ba81f311b658bc08b81251722039401b91f3021e03140cf916321da08249538a250176121c55d95db135b056c49ec93d12b7256c48989ab93560cec9cf49ab93560d1c4db495bad7e244a49ed2c71ab6244a46dc1f3006e045c23185ed16ea04e40348099123e233456e90a3127a236a4a9c953279a2cf24a9c95306960cfc598495396460ce459348db827201a4466809923e6118c2f68b7529a23f04b6788da927b045c0f9813900d2233423185ed16ea026456e8037123e428c058848723e6043c02a95b1258e05942a4893d1f3214c4778887f1b5614ac6b7493d8a92569c77249139dca28f477341f3822e07cc05a80af23d60c1c485c42b127923264908b752c9e0c94b6741f3818a23242f6846314b607cc5ba94d103b2006cb2b96308e9304e42f6892116ea1d2432983a111b7593cab186b72c7d1d262f6874321561d24ab191c52c7d1dc63b888d395460a6c329477191b21dc40dc48c9818a07cc464963083e7))) (q (ReplayFast.packedGroup 6 0x2252020c17b05860b2c04481170cb6031427f804123e600dcb4984fd0a8d010606281170cb602240bd82c309fe01041d644ff83662bdc0dd404185860b2c01394d10bda4bfc27e80150026010405c822721be0a8c30b922f174e3e9227ec65b004e534423185ed22fe0a1c231917f004e06c40f0835d074e1a521d6d6b9022d0c164c2830513050d564a6895f12c20e244a7428b96262c443b38afe840f00dc10342878dc605840ad83a705d61a5424d80f0840f118c3208fb908410786231849b09921084320851a82f7022408b865b02f647cc07281e10c2a4ee47e091c483c3081c08b865b02f63f3401b808921420d540fd81e101ca30e406291f309fa4ee47e0832d050e575c32d84630bda0a2c7c9819f0cae01b420884fe850f14740d081ad0a8e1d2c1d6824d09263b947698eef08ee274c4188cb7050d13f60bd80370112428410381170cb63f341aa81e101ca17b406282a323e6185c32d802708c617b427e95d705163e4c0cf83990cae1044b6684ff83f240849328ee6851706e446b83ab051513f661c817d29a217e40d6854709fa02ac7e08f6d065a230445388a50712230a27ec0bb0d8249a400c94e289e32c6c6c44355840e07ec0f0808902f6039461c85ed018a47cc08b865b155202dc05f801d03b608a430b913d1f9a3f04af68161036206cc1d7851d09fa0d5225dc0252a910ef673f89c31b650d5615d879320fa137a15dc93512be12b44aa420781122d940bd41e1811205ec0728c390bda03141518037022e196c0138c331722043c5b282192b620f94a05848703c226b40dc41e183422e2c2a3417b8112045c32d80c503c205ec52d820703524e9436f80c502f6296c0ec801b022e077430b922f0112078410381a9274a11ec24385ed073e196c82394d1054618540928fb304520b8401382bb09960d52103c0c502f6118c52d9251022e196c04485ed054607840ec81dd0c2e1854092801b245e3ecca8d810f09260ef47698207016206e41d586df0515081e77281dd045247ac298828c82f702240f08125021e17b406282a3022e196c0138463172205ec1038fd5206a128c0dc83bd266e076c9dc801b0dbe471c215841d229e190474184931dde274c65b89c6877b196c01382290c2a124c1de44a3816247ac13943bd818a3b4c77294d10bda147414691eb262e151c1d3c4cb2b8d0a3623b882b0f5a01cc6cd8cc51b2e5b5c6a1420782f602240f08125172217b406282a3022e196c01394d103ba076492882290c2e185400e801b037a48bc8a893a5090e11ec103904707ca0b54186828d05762e9c1aad31706aa13bc2988ef1206e35fa1aaceef24ca14c477890371b650cce81084ee857712848109418851b118c32084f10841081e0dc86df062a0bac8e6854682f702240f081251722045c32d80c50342067c0ce820718be0a340bd94730cb6118c15d933703b64ee400d82f90516184c37991c485f3118c32096b08577196c2f686170c2a0a2c249850d1dde05dc89e428d83c202240cf81a1022e196c062846300ce00f47df808f0c86191c484828d238e172a146c6150517124c2524207833a067c0d081251722196c23181dd03b24e9430b8615003648bc2498eef203e1b7c15d41e18bda03141518089022e196c01394d108c617e40f0820705c2296c0ee81d90452185c30a801d003656ac05b922f08f6518c1458fb3051a0e7c2a1839b0cae0be428a8411061e278c4f0875913c90c3e77788d50f7d0be6250902103f2128c4ab428d82fa06dc59684930a3a151c3a58ba7150a4c5c512428ba5fe2714a15420783c217b406282a30112045c32d802729a2118c103828b03b6076430a8fd521d206c47f282730b4e07a48f593170a8e195c37d95c6851700740de94bc83c3022408b865b018a078452d83ab07460e740b081dd03b2185400e95ab092602dc77281a528c61cd20f0d5270bda03141518089022e196c01380ff172205ac0ed81d90c2e18547ea9473004e549c07f817d0cb617e459681e102f63c6c917850d09fe0aea0f0c02708c600f45ae8643061e108405f961b037505ae00e93f481ff01a404c8add111d0226044803701fe05ac09c80af123e070c02a416782ce2b0a0b5c16b022e009c0448463006e45fc32d80ff20020b2c06283e929a207840ef91110666257c4a7854d039a438c4ab8fcf16060fec3b58d8883c3118c01b917f20020b2c1f483ab07460e9c1de911103c207342a6895712be25344a7896312923f3c3b582f90dda0cd47bf41e188c600dc8bf83a3074e160a0b5c117004e0224231803722fe03fc161816b027202bc48f81c3234105e653a828d17061d745a2416b88c6022401b917f022e196c07f900105860b2c8f98027018a53442f6816b02f2444419988972b62025cb7041798bda009c8f9816b22220b0c01b810302e2225c3ba81c3236905ae161806901322b7415182eb231256ca07fc089006e031408b865b07d2009ca6884630bda0a8c14582e105a205ac2a686e702f204e4034809903c23db425d90ab01fe44f428b861320420aec1aa8eee897704e42a695632ae21344267950f09424714aae41e180d200dc01394d103ba015430b8615016248bc360920482f315341f48179222225644a5894f12ae257c17786a9057a1dac0f041798a9a0fa404c947f03be28fc05b80bd2156) (q (ReplayFast.packedGroup 6 0xb0c05780b5008216242c586e51215067608b80c50baa118c2f68b7500821624a6882730c321b7c0d683ab008209cc30c8117018a1754076858929a2118c2f688bd0c16439437995ed29a201042c484630bda2dd430c86df0272043c30590e50de6396c77389132806121c23f80bb033a06ac251874303f109ce08b80ed08c617b41438ac104e604940d64273822e0a1c560932d0876556406280ed0bda09cc09c4287822e4cb421d9559018a1754076804108c617b415e80f9035a4cb421d95590bda09ce04c80fb206a0a1a07cc10f08c617b45ba804101f245dc4898487061e2b7405d81ab01be0d2a07ccee5021e118c2f68b750082162406295630272248407c8add04e6244c2a48487056215649a84273a40640b44b241d388c617b45ba85890b16534430c860b21ca1bccaf696950175045e076810f08c617b45ba80410b12162c2af80c529a217e411481c903a6187430d82910dbe04e40d681170352067c3cb903504e60a5c9178f9f051a118c3cb8b75003e2b7401f826d20ba5a1214bc8a511420cfc461427388c609cc2228f9f1226121c05d828d802a57b437d88d284e75af489e41178bda118ca6880410b122dd42fc855f0b1608a4148861d0dbe06b430d81d3092617b423194d1008216245ba85f90abe162c11482910c3a1b7c07681390c36074c0e4810f018a22f49178f9f1226121c08b95ed0df609cc77789cd230e282a139c10f0f2214749ff828c822f3b9400f8add017600fc0d58b3f06961942076c11708c617b402080c50baa09cc0768297035a0cde16185ed08c61e5c1f18aa716ea45e49238589066e23642528770866f17b4231879716ea4cb4aac843b058617b492383e510060c3e04d870328050a5e02080ed03a2045c06285d504e60c3c1b38297066b0cd419b834d068226da19bc98b066e263219ac94d128e0cd44a7430f808203b40e88117018a175413984630bda06b414b8359129a253c19c8960852f0a5c76940ed822e03142ea84630bda2dd4020858b29a203b40bd81d5002e5a9cad5417b94b60c2430f40ed8082045c06285d508c617b45ba858b02f6186417894030e2a1bcc378914923ee03b2178c09b017a10ac23d88ab0c1505ee0208117018a05ec15e83490b66253c1a3894a857b3b4c27e8311052f27344cb827f130105ee06281170082175413984630bda17e40bd427388c617b45ba85890b1653449028b7a822f534402085890bda18742fc855f0b1608a414880c5052e09cc5ea82bd245e3e7c08b9685007a2fb215ec42b1221045e14b80410b1209cc48a80c517aa074c30d94d108c617b45ba861d0bf2157c2c5822905221b7c0d68925245e3e7cb4288ff07360a6c0d38117061e292c3c9853716fe2cac19f8b3a84e70a5c2f6846329a201042c48b750c3a17e42af858b04520a4436f81ad0c36074c1398015017a02dca31849309f909ce02081d30c3653442c484630bda2dd430e85f90abe162c11482910dbe06b414b892502fa3eec5bb842b165a09cc06f841b083a2d2c482872d0e96128214bc5ed08c65344020858916ea18742fc855f0b1608a414886df035a186c0e981cf0eae0a5c15e83cd04e62dda15ec5f90082074c30d94d10b12118c2f68b750c3a157c2c5822905221b7c0bdc1ad0eae27344df89b302f6282a14bd111129625844a2894d05e21a9415e833f0dd61c4a08bceef052e045c5be86e38eb22e0236fc0692d810a465d28bdd17ae0a445d6454380a63dcc546410388c60234a8d81028713143477784f10a8626344cd83891315185e28686168c8b00dc23186410c8a1082360c9cd14121d8450646179dde13c42d9c98d2cb6266a28ac94f12c20d3c4a344fd9dde282c5048767139913664dd89cb067227f2259ceef052e13ba146cee5051a3b4a145ced31dde0a5caaa828a894b2a8c8168652875b121c4ad43ab93565afa1aaca052d6d0d2e3c887950e8642fa199c01b03ad0c9657e8af306962c1a143c46315ba043485596cf0ca60c9413641b988c62484ac941ada15650245c8417b8dd6326208bc29716fd02264258a6514d60ce45334041818a118c08b80270cb602240bd82cb0586400402080af154e02cc07291eb0856281453b9151044e06b430a86132016075c00d86f2835b05f4a6885ed0bf206b40db83ab0746055428684a511aa0d520d6c1a50a8e077c934874b0d2a14341d38ee11dde23541d08949129e09f44a24041822e196c0bd9001018a118c02086150c26402c37886f30036075c07691f31f8212ca076cfd5113a40a42784041822e196c0bd900105860b2c0448027018a534423185ed008202a405a812523d60eb40d684d901da543c56e822721be2ca40dc819f07ca0e7c43b833309f906e623182a322f206e414394790756145226cc17b008202a41d681ad016a022408b865b20020b0c01380c508c617b415184d9248e575c2dd839f0b6516eeaeb846303720eac2d9c6570b07105420bc417142d13660e38b8728ce22bc26c88c2875b00dc02a81c3039a03b400f41ad808202240d681a102f602d48f580a9022e196c80082c30596009c06294d108c617b41d69269239a10ac5028a7705d61a543a584cb0966143489e84f10c2e263a2a1c9c1141e0ce44e7451589fa14364e98cb713a2273a27ec4f11e2626644b785b3132912ce46088af0966) (ReplayFast.packedGroup 6 0xaf6183878c84f709ec4d342b984f2269a158c53909b90a5e5c08b7f0eba2d0a0d6c3d506fa0e9437e81ac84cb118c1328261248e034c20d41ad87aa53e207cc44b086e10ec02082450bda0b1c07c81ad004e1974307861325ae51d41518c5f14b606f41758fe506124ee4b03837c835b01040d68133058e112c12294d108c617b45ba82970e421c6430c92d72ace4cdc34a96cb08f22b84b014297889610ac02082450c46118c2f68b75035a04cc21d8437089603e41638a0504ea175414b879702f6505400b841b0562445c18580c905d50ac62318041048a17b421d8437089603e40d681330c4609d42ea829702f6505400b841b0b12552a14bc041035a04cc21d8437089603e4122862304ea2814163846306fa0a5c62f89091fca0ac400a809b23b90ac621d84630bda3dd42a487951252105c326429780820b1c122837d035a04cc21d8437089603e43118275140a118c2f6828d282a005c20d8287266a032451685490f2a24a434c8652850f1624225844f2a96089213aca050b12118c2f68b750896113c21d824504ee21d43388d4515ea505400b841b054e0f3c1aa82eb0192587411241ad808210ec21b844b01f20b1c122827507060e141cc81ad0cba183c96b9475065e317c18481bd1f5906b60208245058e09d41c1843b086e112c07c94d108c617b431181ad0b122a8c56e809b126109d602082c70896091423187210c3251d4463801d022d06b623185ed16ea010416382452a56188c1c28589035a05ec0e941ad80820914163838507060e64a95846316660f3c1ee81731a3503e6163846319f2026409689232a324a5456e842b2a52549c7f68a7706aa45149d88a6c80833f6c02040ed88c600dc8bf88cd003e3eac91740c588c600dc8bf805b229e071406995b0808303b401b804101f2031471f81d100a9031607680f908c600dc8bf80410b12162c06285ed035a196c2e383e901ca58bc8b190ed21422ddc81381c51f260f94823865708225b3481084a70156519a0d6c463006e16242c585ed0f2e06b407290ed16ee2cd44ea41ad87c64294a8e40f981da00dc02080f903a2072c02a9163015e02941e440f988c603b401b80410b12162c06294d104ea0a1c07c865b0c1e18349db819d027203940d680190176552c21086410c2d06b632d829681f303b4020803704ea0a1ca0685890b16534423185ed056204e407280f90c3206b480c86f31f82006405d41ad81da00dc13a85ed29a201042c48287281a0ac409c916301f23fbc30c85cf01ca043c4738715035a0064af6922e835b0eb405d40f981da00dc13a85ed29a201042c48287281a0ac409c91630b9e118c99695590876416c0d68ac101f213f2158c463006e45fc034891f013223340e288c915f50a1e0e781c922c64d0a13ac46301da00dc8bf80410b12162c06294d104ea009c32d86110c1e183436f8ad30dc20a1c8888897052f191430b42758082162c07687c508c600dc8bf858904ea3eec5bb80e501d2153414b82b10c3240643798fc1003202f2158d40d0bda4cb4aac905b2d1e0bac0d6892110ee291c2e1429783922ada145ca471dc90a1e0728b7684eb03b402085890b1653445bb855901ca06a430c819d124906a63ca90410f190676231803722fe01a446686de81db03b432d80c5033a1e7406280ed0cb606741f48fd50082171c306860f0c22009c2c4858b29a2118c2f686df04ea411c14681a9050e0b0c1f283bf073e195c0c585831005062e44e818b113609e444f42878b16534423181d50176005c00d9695245e1c045d386fb09660a44278875f06760d0c4da42759faa074c161835d07ca0efc1cf82751da63bbc26d8305057207fcae88cc484eb0d6451141d3ab3e045a0cec0c50bda0a8c062804101da0674306860f0c22196c013858929a21b7c09c81d3058602bc054900104ea229c44e88c311821d9c2784275818a03b4013865b200201040be94d10b12183c36f860d0c2217b42fc922f10063ecc92383890e96151c2dd41d3a9a201042c480ed0c1e009c36f860d0c2217b40e98ac10b663ecc89e88fd114d074e02080ed0c1a184432d8eef03a6006c43781d5062223020e9c0c5033a04e40be804101da183430786110cb6009c2c494d10bf248bc0e9801703aa296c1888fb3071209d488041d3808203b4307922f033a04e40be80c50c1a184432d858b0bf23ecc9db846307121904a80419d808203b4306865b018a067436586cd2aa214347708bb7195232e45f294571809067602080ed0c1a183c308865b004e162406294d10bf21b7c0e98019013648bca0187010df60a1c800819d02fa0e22143d59f0622185a0e9d4d100821624076860f004e1b7c30686110cb6162c06281172002074c19a85152156143446a41d38c1a196c7778f1b0c1a196c777850d03a2183c30880270b12534491782750a8e0a2a0ced1110a2a25844a7878712bd045e05e842b016e28147f281d5002e520a06ac49d01a903b606280ed033a17b42318797156a045c02085d502f60a1c1b1833703aa005c00d81d2850f03b408b85ed08c603140ce85d502f60a343cb8b7500824cb421d966901da045c2f68463018a06742ea817b051a1e5c55a8b750082162ca6882868523266c4c4833f13150a36054959e850f075405d80172d4d09ce4e689bf0672282a0cec0ed033a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140424d82650ca6500c1d083a683171864307803f002e010412284630bda0b4415f82ed0e82062ca7690350e6d062e0208245057e00fc16986190316118c00b82ed0e82183c0d489092b3e162c21585890ab20b442f6828727621cda176c18b0a9a034a151c937133212b44c842759392273c256893a8317010430c8245057e045e099838481a700fc00b8041048a53442f680d3022e189431480270e421c64009817b85461a52009c46309361324289913d0a22004c17c41178082091406994ff007e005c15a811702f6062c13a83eb05c60e7415b887684eb010400b803f01a60ad408b817b031617b418e418b8c1a0bc4920824508c617b416b83d10612407415b8517227a191c0c5417b8b120914a6884630bda05ec3138f9f06e2402208bc335002e034c9208041048a53fc01f82b505da045c17891810c1a0bc42c585ed056e44f413a8177113a229c16f88771dc240b481543358082091406994ff007e005c2f682b505da045c18ec2a30b160adcb36827485e355445b54117a9a2045a176d4d10bda0b5c16982d116d6045c306826d056f13245b3426da27a05dc44e88a703a709b48158ee0822f16242f680f9917a3e7a069c03f002e010421b80d32792045c07c817107d60e7443b4171861253f207cc11701a6010401f82b5002e41dc2258437048a03e4309817104ea296c96b417188c60b5416882bf266e5404321864116ba13b4a76817081f300fc020824501a60ad400b9077086e534423185ed0c461c8438c86950936144c49080f90c3e4b5a07cc01708c641dc020803f056a034c12286230e42534438c86950936112c07c4117808200fc06982b5002e41dc2258437022e184cb36827507a2074a13ac463248e099428982f90a21099624f86a683a705f412283310bf20bb4a7e82bf1f8a4cdc17c842b13ca278c4ed86a1138d06b68008fcd03b9045e02080d3007e0ad400b9077089610dc12294d108c6188c39087190d2a126c07885132d9a056c17580f9857e4cdc59440d38c1e112cb1840cb857e072c8db40bb8c1e10dc23185ed154613b432991d5205900fe00b804129a2118c2f682770cba48f43388b75007e42b48ec94030b12126c7cf8013165100fe00b82770ce200fc23185ed0cba2dd491e8041048a534405d93c90c4654c439087190d2a126c2a693010856447205dc43b007e010430c80bb01960f5c2a640cb90ea118c2f6865d16ea09dc33882451a8a0cfa05dc2770ce248f432e824508c610ac05d92cb054207440d640bb87aa118c2f6865d16ea09141539285038a099201fc041002e118c2f6865d16ea09dc338923d29a200fc85691d92806162424d8f9f00265b2a01fc041002e09dc338887508c617b432e8b75247a0914a68803f0c4654c43908719248e1a5424d96ca807f010400b82770ce221d421d84630bda19745ba824529a2162405d83cf007e032c3a38695056e126c57a8aad0c960a82065cb7515463374276403f802e197402082770ce200fc91e842b04e902ee13b867110ea10dc21d84630bda19745ba8245054e0cfc0e28eaf0196034c289403f886e118c2f6865d16ea0914a68803f0c4654c439087190d2a126c07885132d9a457201fc619294d005e020824501f253fc2a380bb007e010412280f929fe118c2f682b5002e18a438c837105fa0c740ee4017808202ec15a803f048a03e4a7f94d108c617b42c58589022e1c64306837105fa2dd40bd81d50c9a1a5400b801b0e5a2ca208bc041048a03e4a7f803f0b12162c05d82b508c617b41788117245e23fc16381d3063b0c2419a42f18082091407c94ff007e162448a83310c5a0d8445a922f11fe4084167c9ff137613bc32a411780320b1c08b40bb807e010407c94d108c617b413b865d247a42b48ec938f0ce22dd42c4837706e20bc434a403f8082091407c94ff0a8e03e41a082cf008209142f680bb0c4a18a40138719007e0ae62f6913d0036298a05dc3410082091407c94ff059e0ae423185ed0b16162419d83370e3218342699625090611ec2d38ee1058e045c05d81331fca0c741a1d27f28a63b0a19bc0410492010412280f906820b3c15c833b29fe162c2af8343058e0df43808337065d0d0e163838506fa043c0998701125205cc269847f03f235c47ad8dbb11263d2a19dc041048a03e4a7f83411dc217b489e8fa30036229c44e9415202e40aa167c041048a53442f68069245e0a8c26784d1056a4814a0196da856b091415a82cf05b6089ca0a42b98682010412280f929fe17b415c86250c52009c390871906760d0c917803f89a61a1c23f847b23d610ac8a79337007e437c15f8a5b200d0d0e00d87f503ae296c99542b98682010412280f929fe118c2f6858b068e1c6430685d516ea0d0ca01922f08fe58944bb860d048a17b415c8ffd05a20c3ea75873685731b04995864b14b60ae418789f8868f162c21589e313b21da44e34343a3ee240a0bbc01b0c5605da1a0c4630bda19745ba82770ce203e48ec8041215a500c04d84630bda19745ba82770ce248f41228875054e0cfc7578013093a5b2a19fc4630bda19745ba82770ce2091443a8af5054d0cee800904d03b90ce65b98b7d095a289a19bc3a32b250cd652d8c5f044e3de40f48656861f148c29b8f26860b1cf43a19403248e007c04f84812d490ae64c082b9132d) (ReplayFast.packedGroup 6 0x24542a5833108c617b431680cb01d70e641cf87970c1a0b3a071c34324fe148c29d8eba81a7034c70c8eb5027e39b2069cbfd1bc2050c6e640cb8082091400b87dd007e53fc2c4809b122a01642a58463006e45fc8f980cb14fa0faca2d830b003648bc069940308fe11ec25340d38d163f049c940cb8082091401f94ff002e1f742c4809b00b253440ce8463006e45fc8f985ed0cba286c1e790ad271e05cc17e837707f1026e0208245007e53fc02c854b002e00dc04d81d1038a0c4406580d301da006482a94671132229c46081890ed649fc76140d38e320c841be40cb848a08540e294ff0a96118c2f6902101961c6430694eb10ba03b2065c24529fe0c440e2820903a208541be892901d6241c033890103a623da05dc027117a233204dc041048a00fca7f80590a96408404d860d13f1026e2318041048a005c01f805929fe3eec04d928b2042152c99680cb2b0e118c0208245007e53fc9178017265a19147dd87dd00b2152c01b917f29a217b41d083210cae500c396847b2ab9026e04d82450fba118c01b917f0bda02ec38c860d29d6500c551865305d6027c153873706da3e8c401847b2815026e15f80d280b3534400b8589007e0674020824529fe47cc2fc80590136038c1e3811702ee2e943bb8bdd182e32942998bc282ef118c01b917f0bda014415b95b1227a056c00c91cc81c72ffc1228463006e45fc0bb80e101c60acc78c40e38412118c01b917f2c5e17b415b913d0032038c38c860d2806126c1438ff50a0e1cda071c5ed08c600dc8bf82b7227a00640e88245265a0e141be81ab034247340f080e282f70c84a014177848a53442c48463006e45fc2f680e103a208240bb80270c1a004c15b837d280659b449888e1093e3eb20bbc463006e45fca688589033a091407081c50bda189c38c80ed088a59b41978f1881c309142f687dd056e44f400d941481370104122803f29fe162400b80590dc2026c2a3846317fe00dc8bf962f078e038412294ff022e071481081770c8a0064a334177848a53fc81081d108c600dc8bf83c717fe58bc070802700a21834198862d059e16248f9836116ed045e1e38463006e45fc12287dd00a22dc2070c2450bda0c3c313409b8082091401f94ff0a8e038404d40eba45e1c0407640e18c1a010412282c7022d02eea688589033a0b1c05d40cb91ee2404478817704c902ee12281d506fa006c1978701245d026e0208245007e53fc00b90210bda189c38c809b038a246c076409b808205ec00b40599f7602ea01fc58908c6005c01b917f008217b421d84370c1e186482d803f013601644b3854d0e822a8c06586e503521e5c1eb8ac7018a0f14939902c80b31624231803722fe0914a6885ed00b21e5c02881a700ae01541e28f752b621d1c802405988c600dc8bf805903a23dd41be83850356068402b83c514824dac498405988c600dc8bf805900aa29040d28f87078a140407840bb84320afc1e880eb0629026e00b803f0c32183c2c4804108c617b405d80cb0dca026c3cb80e120720faa070c5ed0c1e010400b803f019600dc82d8437048a0854070409b806e416c30c860f086e10ec231917f048a17b407081d11eea0df404d809701c7500c19095b081c3118c01b917f00b2015452094ef093e4eea065c041002e00dc82d861908c645fc8f9824505a60b4410c945b057e032c185805481970df41c290a3025a581a05dc03720b610dc21d846322fe29e45ff966d01763eec3a39403093603c42898f870196056cad882eb07a20c5201fc041007e0384b4e854881c3162412c80170dca17b4231860f007e1e5c1d7803720b6186422784370876157c8bf91f301c603841f5878b060a1cf400e81bd0396500c175849d090a121c3e2959b021e04ec0cb853111a23acc2958f3a832f065c4688eb31e7620fc8e740e181c609642f684630c1e00fc3cb8017006e416c2c4917f23e601041228a1b042a0b1c6a29415281a0bac85180e12c3a33e40b940e38082183c01f83d9204227e2028c0e300a250347c342598c1e00fc2c4801723e60104122945b057e0c341e983d10616152c81091172a960ce20c5cb7d0dc62dfa01fc041007e151c54b8548807f162401f8041002e1b9401b905b0c32183c21d846322fe09142f68795031608540e882091eea0df44948653012e49dc34c418b8b1200fc02080170dca183c30c8795006e416c231917f048a17b40c582c701c250341be82eb125250220c5c259002d05ee0728b70807f005c01b803f21da152201fc0170082186412282bf06fa0b4416982d5006e416c307846322fe00fc00b8041057e08647dd80d381d20c5201fc79106961bf467c832e802f010412294d10bda005c01f818b01a6189431480270e421c6413f817b09361324078913d044e0cca13fc5ed048a18a438c87210c4a009ca6882d70d2a132415c40d381a601040c5803f089610ac502822725ad034e020818b2792034c2a68041031600fc16994fd1fca5a0a0c5c03f002e01040c582b50b16118c2158a7711560adc917426584fe3b820c5c58b01a600fc00b804108c617b43078619056a2dd40c5879705f2099417642f98082034c1e883d30a99062e23185ed0c1e2dd4020803f056a186421b858b01a6005c0c58265050e0bb69238b28850f24843a5851a84cb118c2f68b750b16)) (q (ReplayFast.packedGroup 6 0x4dbc772811926fa33b218ec4bf2b950c6e2f288bf24f50c4692d9192860b1c14aaf40e381c627e2173c0370852173c2e285df27c109d62df80e52a7109ce1178d7e833f1164b0c415d9db20b9c77e827504e605747b38f47062234ba0aec27304ea0c14173831b1e0e05747798d0f142237da0aec0f5204a32546908b5d206a57ec73681ff02b20574773811b130225740f4819f11ae0c0c57742739e123bf4182831b04e61aac7738df7063a4de4298848710564aa484a91271c950c766fb93790a6220ac84a818525dd09ce3558ee7089a01948cf8fcb08ca40d41b4819f051e09ca18dcd811dfa09d415b8d0e861742e453942759dfa0c14173827506163c2478395fb1dce08b4608803f0636116477987110b790c6e70c853109164c3c3888a4c86173c2413a8efd05ce0c2c6c0949b1de500fe232929f007e265a13ac305235e3bf418282e71e123c1c571831b08b200dc2128471106220a46c08c6318ce1fa44268f89045e00bc5828f0b04ea092a18dcd49045e00dc2128b0512220c6c497801f1eda0724a9c8adb28c6102a18dc22f229e106c7168435264e1024415855f19450c4607a8023289a38aa187c13f2b2d0c367ba953886173d146da80f5004a08bcb228e28860b56b477e42fd8a723b1217cc42513bd0bc6126915a85db039410f42e9a1fe3b9a173c29b1dfa0acc16ecd0f27fa20ac40a92cd1de50b66a6082cf80025922164c4230b3e118c5b48a9485731a4c2c2840b08f2128416a82e102b24a6455542b7acea454a15ac2532c110ace21389de854708bc864945c8537108c4ef41e3a076078a14ac22f272d078e211960e809b4204a2e402f845e1794129845f10be01347ce863725423cd431a81e3267200bc1cb91e081db1ef4076428f8de60a1e3958adf227d09fea2e87650f6210c47d38535211909ee1168711163109d68a7892f04db0394ac84265889652e407c8b2084b3151c587421b8df21d3437d84488413119401e873108aa14b441482090c72208c1268591220a13ec21042198232540a104c465007a14b422d8731106220a431c884d1046164489c842108625aba103c123274d07e63ab93d683e7004c78141e584e2269a0f0c7570355074e29b96a283a30094a894109825204220e5c021004a347a0d6d0210a8e359a028c051234106ae81093d683535b6485a8b90834f10d4a1641a3812e56420d0c13301ca59f20cec06b1955065e08f954c83133eec0d6417b9dbe13ca01ac429006905e63688d5281d70b6c075417788c20b720b8c1a3187d045e2bc9464801b01840064103845615c2080c4572afd03e6201921c81db01843c240eb85ca0402070c069258103562988fae819719fc3448726818f0b5c1738226813f2b2c58e8ad0813702b49d1406d837a428a020c219225e4b1a01fc031011a546c03382d505d2031c8da81c12341004e2fc8013007e1d6c231859f153e1bc432c85ed202a2dd42bf94d100820b743a0911f0bb2482c356925112d61a52020c65908c617b42cf9015153e2dd42bf915929a24cac7c7876f0ee6582c14a821b223e1274556403f802619648eb8a7f0bf2403401f8ba517ba31ac5eb403f802619642f6857f0c4210ec231859f153e40545ba94d1007e0b743a08747223e176490593a324a2108424d8add0db500fe00986590bda15fc310843b27b2118c2cf8a9f2a6640545ba94d1007e1cf402092a700b303c44978adc8083167c231803d041610844978f6d0bb21b7436c82eb093a1a5201fc4630b3e40543a8868b0cfa5b1c231859f202a00f41058421271224bc16a8f6d28d1005e01e81028027534423185ed0082091400b803722fe004c9e49567019600fc2a681ad00b205c496b821507d60e7c1ce8797013601b40f096d480b34f242a682452ace118c01b917f29a201643a5809b013e1a5424d944e813f0914164872106fa0e8c036405984924f242a692d70432085412295670322118c01b917f23e65344175849f05ba00e420d805300b21c8438c86950992027c06a92670a2240b42438207058e2ddc087941901c23b8413a827b05450386284853d10fe15046b74059aa1e5a44311403f8196010400993c9002e0cc423185ed0c5a152c071803f02e212bc96b8215051e29f41f58a57070e0e641cf89bb0cae27fc376831b1002222c39d81f90822276201fc04100264f2406580e30a96005c070803f05c203ac4fd80ed00a6523c250847900b103b602080132792032c071854b13b100fe070804100264f2406580e30a96005c12295670322118c01b917f29a217b42fc862d01d6085410c95b101da106c2108053007e1c8438c8695013e035482a80f9227a184c4fc40f9899e4c7c0818172807f188c01f864303e63b82076c0370192034402b8411053627dc4fd89f5134207942d6869b0ad103ae020801325ad0386020824500264f240d640cb802e0104009958e813717b438c8321074d01664fd89e7127d00fe311864102f1004e2318017006e45fc0208245007e53fc02c809b0a9a038410a81d10432082400983eb05b20e7c1ce82b70a2d004e12294ff0b12118c01b917f29a217b405d82f1056e03e4306801306fa05ec136409b80b2005c2c4803f00820914a7f833108c617b4316854b0136245407180cb042a086407583ea81970104122803f29fe016407185890136) (q (ReplayFast.packedGroup 6 0x15720aec0ed01be3cac6c983c51d4a057422a83c9261a34621e4c0df01da364c1e28ea502ba15241e484251d4a3cac29789d887933cac0f381991e450f1606f80ed1e5619c40ae83c50a42364c22a8c7f23de3464010846f10561eb48b28c850246397c775806916190f167958d9308aa52bc79143bf839253921c4c44d2892019409580992552587ca9f926c81bf037c1c443ab800e2d3a06fc0df235e0eaa1d6c4751056061484a8521097e1394a44810f090e24cca72822922590eae0ae80ed1dae57ac76a43a7890e0c821c4d5ad0711037e1c480df2b590e5e08f852f08aa52cca8193a70bfe000a06fc0ed01be35e2177c70106fd037e1cb838902ba037c0768ee107b205f46838521097e115423a882b10521eb4411916505de27321cbc15d0712037c07683971af10e9648e8b011b290e8618386e518723dba1cbd1ef2bce074470194fb10a6395a1c4c0ed1dad037e076815d0712037a1c7c6cf083d037e76980df072e11541c791131ad5037e1d0867108aa3b4c1c78bcf1b1612fc388852108e64e9c415810f09be4254270848721b6037c07f925b25290e3e1c78ed2874336347f98ed3097e147c1a0433788aa0cda1cbced31b1a3a7c25f8ff30a4a0d021c4c0ed02ba0e2476b438f9fe612fc2908340871335e47f99628840f1c44103437d8e224e9a1b8c22d1dc506f69b381bd123d00be3f4884d1f1200ba1b6d14319690d9e2558a9886c708a40878e2286c3009453d435d8276290a139d29529aa33e20e5c21d043d03b613980ed03963bda1a2d5252339072e07a80ed02ba072c22a834506c20d7423a882b102a4b3452481471a010d861a2815d0396115407a80ed04e60d846f49349091600140128a3d2346353408781211baa48ec7754361868a05740e580ed20a63a621a2c15d039603b41a28475105620549668d1286bb526466f434582ba072c07a80ed04e60d74afd8eeb068a122c51e9693023637521a2d5fb1dd6148422a84bf07de018423892e9105642542458fd704220d444f48345139a3f0451889be86bb05740e5845501ea03b4139835d08aa52bc52481492d26358a1aed4af1a990a6e836811b107a52a20e5cf0101db03b4ad6815d01da148414d8273039611d4415909506ba0d841b190252bf63b8c8938e4686c737cc23a88291f1212fc22a800d1a163be401487e322ae0214723813b049a049c824915a86c309ccb18435d88ea20ac84a85212bf63b8c893830c86b339cc8938f36868f118c8c543379616491214dc34701db09cc77880f51bea057425f83ef066e11741ac8d0d005203b478192cd10263e2448b829b010903b61f780ed23390d6619b8d0d14223bfa19bc2731de2072c139815d066e597cafd8ee50e223bfc2b28a01141642bc35a42f188fe120408541cb85e2072c1a3d5eb02b90bc61398d7d05e2072c0ae8273045e11d441587ad00e60464ad6830dad26391a178c1cb02ba57ac1398d7d02ba072c13984550a4223b40108d0a8397072c01b94db039609cc0ae8ef1066e35fc0728eff045e4e0c3d988670aca0ff4afb8487068d072e13981cb1afd0a6e2f182f083973bc40e593df0f5e205c9668d0c84e70a6c19f827285f300dc05580b1061909ce14d827305f2108c8d796d085f30a6c17c815d04e60d642a48527089a0d7469a8ecd01b6289c9d694491dd642941da8b4286bb149c2a4844d28923bac1ae8d0108ea04844198aa10fa604ac7f58cf286bb593474c4359a35e0a6a1aac933259e539219ac03d08ca4d9c0b6914115b90a6e139835505360574290833486ab47bc14dc29b05f209cc1ac835502ba1154239882b0f5a3baca188d8485df0cc416389b305de0aa43f7880b071a0e3c27c435986aa09cc17c815d08aa11cc415882d0f5a221c7878d851a2607fca22804b16be393a1aac2730a4e05721a6c5fb2569000e001800725690d2e24395e086935994a72433babee218c97742f984e656b48d782f904e656b414d833a86874a5497d433b84e6057419d851d0686330c28e834313be1154239882b105a221c4148f8910621fa40c290950a3a360c0ff804b01ae0d246bd92ef224e121c86d8d548693564409982c719f2005400e80bf1aaa100c3f194751a7e08a4232927086871154239882b0f5a08bc039907f286204646738d0900d22e8c5d08b0c867709cc0ae852113f10c6e01b847d08f22a3400f427384e63c0213ac12302323baca7d8e7a84e70cec8d7831b067609d41398ee5045a427a139c2731dfe34340ff833102fa265c4c081cd039e26cc50085631afe43f47db82ef07163ffa05ec92f2bca02f21a0c123068509d619d833f084a00dc1398275081652e421a843b083624bc7f695391eda2c1213ac425006e0d049c5914f04e90d0601b892f068245ca1a3d5ef1dc90d0ea038e6e86833dd40e7827311f104260aa831f02110cfe22694b91f96073c8b9408b81162ad219dc33702b90ce606d8e54866f147c69143358a9210945ab43339eda43e2145c37b05150c6e961831a864312fc28f871109c10c6e7c6815d0846161420582c90636331c6d8845b0bca12fc28f8d230572351c45d88bf2592467218dcc23087215d4211843514ee161420582c9090e017c19091530f560c6c78142b98846308c21a8a770b0a102c16482b927610c861178bad1a56179425f851f0eca) (ReplayFast.packedGroup 6 0x9b20f5cd830aca585c13c91468367056c05e822f2cc100feb2f81b302b602f401f8d971b460edc385829a807f06cc771815b036607ac05e83b70e16097c14d8e1b192e00fa14dc53d0daa49d4843425f88b214f4239882b0f5a50c20d9d65f257e056c05e81b3045a3fcc6a18d9b210e585c2b286d5106209e42dc41b3acc2097c6a58d430a7a159436a83b70e1606cc3b6425f9af61164385825e84db116412fc471105620540c2909525e618120adced71e02056cafd815b026201dc0728fe1017a1d5c7728729076e1c2c55c8b4d2d2644ac7e0832d16820cf459782cb06020dbcaa5825f09fd056e7808d7f02b63bc411788812c72157c13682c72746087477f41b3a53622420adc0bd1dca1c2c05e87570e52282a05ec15b235e02f41ef81b3244237fa0d9c3df02b606cc05e8fe125fe113c77d95fb0e523bbc22c827b2ab63a2a13dd1c31415056e0d980bd02b60f7c8f992211dc2004c13d8da91aa20b646e2427b8026488413d8e212a1238da13dc4591dc209ec9bc82532c9220ac64980010f5a20541148b1b00de043c7118efa84f752bc7a9415b817a0a6c13d8ee1074a03942a283d9026606d40b0815b2caa312420943a5853609ec6248ee1017a03941d28c7f006e1184212906b2a720f9420d85bf093e52e421b93f92b610e9613d80bd03660a6c77092ff09be151462480e524420ef45e78d411aae0f9403084c50a620e921deced30e2231247f980730f661ec44338fa7224a00dc230917f07ca424c730429b817a09ec770829b01ca151409983d9036a0584b2a8c4908661e5438e82c716ed0a6e13d81b3017a488414d8d931e46530c704429b84f602f40d992ff09be488414d8d8b1a82355c24588f485373b4c7f980730f623e9c2989521224e395a13dc1b3017a09ec14d841d25fe107c6e18e8b023210941de441f826621e4072803708c21094835953922fe106c0f6849f07a2362409992ff2442107c81f8dd8883f08bc099887925fe039422c90dd036a1474239882b0f5a466472943d187a20f1c175441d81ca151409983d9036a05840ad965510f2104e01b8461084a54e496a841b0a1e2d8214dc1b3017a488413d829b083a488414d92ff082510766e18e3529863d42209cd89045e104c22c95211c41104ea578e7507f304649e2427b81ca46f41ef827b1b863d4458d952084f71ca413d8eee87bf02f42a280e5128227e425a84ab0962277c50489f113d2175c209916286cf10bc55841b39e0a02f41b385451fc2039409886b3086a10dc83b81bb03664fe41ef90dd23410d9e76b83671afd0f4e2ce8c3686cf10741b380bd07f204641e943f987d6043c2a2871f07b21e443ca873f0e8a111491583f9083d11161f5871f0a8a0f643c887450f2a043c4278a6f0867118407281b502b64b5418380bf0d622dda20ecf05017a107414dc5450535107e1838a52883b02f477283670026039420e844b08c241aca9c85bf29711076778822b091612ea20bc1192ce10d9e1b38ed687fb0fbc245843287f315140ab80e52c410d9e1b38d7e87d74bfc3c943e5a6661d0401b8545084a54e48a78a0516c2127c82e429b87b20a6a1e9d2ff1cfd0ef60998a8886cf3c1478083bd017a48841f58e2507ca0f4c77283d9045e151403987b310ce4dcc382879101ca04cc0da8a151542143c1b343eb87d6046497f8e4887d70f9477283d908c208bc2a280730f66219c42683eb07f24dccb28863687f30f9477283d90a8a0fe473e42e785ce2d8a1fcc22f01ca04cc0da813b125a0254ac843eb909a13340ab85170e5e18dc78143e588c208bc091871100e61ecc3d888671f4e563497f8e7d098a139c243848b1e820394212906b081616fca9c43d38232373a1dec0bd22521d042a29333077a0f64473917716c21c742ac953907a639ec9e88f3e87a708bcb0843bd9e023b94388822b017a44a43c9933300e61ec47d3824b077a3bc4212898e877b122c91c8e0f09cd0a6e072941a817b037c91980df23e602f20d5c44b090e100c40740bdaca606ac06f8013017a3b846c68d8b1b2a363c29393f110564254b498a970916137c8d540bd835635f4af381ab017a037c009904f053636e41678d488537037c0d580bd0026413c14d852726920004a9b8d3e859f0b3c9a4429b9a9e29241f281491ac902f60d580df002636cc05e8dab1a8e367cb498a971aba0a6c77241e98062109caa885a28357579c0d541d188b232ba0d5d653035607a406f801303a23cbca848f1e83a306ac0f480df002607447018f25264e20a46f180e5077a395a0d5c1e901be004c0d58ef3004a5814a608e2c835707a406f83eb002611542938475105620a43d68f8903565a4c54b83dd07a6540c039800104563e7470643eb83a207a21f2c0e5077b049415780991872488c183954b292107a60f4945507c907a606f83e5002607a405e8f4283d3037c1f281e92042122c2328b15077907a600980bd8062019c07290f920b255442328b5d206a546c0f481590606417469b93ff017e02f45c494f687cb037c7828ed71bea3bf400983e504a65a4c54b8ee50f2608ac43895211cd50f967ac8f410916147c4e196931cf90f760918bd087a74fec70f8e731e92553c0a48bb308e9037e07680df1db90f2641e9584878b1344221809900ca31fc95493170af6587c0df8b8d082a)))) (q (q (ReplayFast.packedGroup 6 0x11941e1955707b6084c07382c323a60a9a1eec45714762eea1e3d4331df10ec61d88d7c850320cc3e9882b0f82425408a958527d206542438280876319c468583b1077b432498443b19afa0ec4748823707aa3c641e38d0b077a115c9b2882b0f5a511472343bda94e08dc1ea8f190dee51ac1de8217143a58b42cb8722878f01a4a8c809919f20c7c56e8c5b22a10ef6a53870502660ef400985fd03f60f1a1e6d16d0f550f1e01094231be50ef60108e73076f131408c869087633a4411b94a707aa3c6437b93d528d62d721ccc70108910e0e16382452a3204b41ae91891712481418f872107050d76163968e84e709cc49140e383e6152c071408b80622acc0458054867b563412988690fd643aa195c757061b197c06f4169806205a4901891f226e465a176c22b045a36ba159c399073a55c20f7c4690062019c22792a5213601e413790c321f207bc7bd42af8a6208620f4d1ef003107463b284310681033638885310341010638887b30f62219c7d38b9d21fd00fead880548033006400980cd007d006600c803f257e3b5201fd65300323b540209233008200fc0f98a9703a2006415980410026209c6a08ed3055e556c6ab404183a2006401f82b303e6009c17680411c1231fc01b81e88083074401f801905660bb433781f3004e00dc231917f03d20102176cd411b22364c22c948d08e10ace15980191da90ace00c8ed7298637ba13ad64525b207ae22b8e0a83a3006476b400b898e052400541b188aa0742044c22b221100660d88019011200c401f80271fb643b462c921f04ea19ba0d8c019011248cc07a4089803248cc1768df32cbe00dc01f866f08c645fc00c81eb05da07cc88c8041abf601940138fe101ca04c48b19693086e0acc03b8041225607341e693f91f8206c4195830d067a046c044430dabd63742176d65f007e19bc23181f305da07ac00c80272bf600dc8bf845900ca3f840989163086e01dc020847127f220a41868ee320da3bca176d65f03d6006401b803f004e07cc337846322fe07a622c806501ca04c48b18077008244ac1e6848706ba06c200cc019007e009c5ae81e9206a0bb400980cc85db1194018806708a219bc321863f0842296489e40cd80621194a8d8b5d2186550a00cc0191afa07ac00c82ed0762387c06680e5039600fc0f9932710561eb454b94311c19033670f803f1dee19bc2f287651c1a04cc06643b187620bb400c80e5039607ac22c803f03e62a5cb4983dd076e592429880012a050edea078f3687630bb401f96530cdd0bb60f5801900263bdc176822f0a6211dc41596930f5a46646e642ed8032004c77b81eb08b20fe418642d989162d42136c22f005e01c2066c0e5006e0bb421385c101990066136813301ca00fc0139591058e006400e80bf16ee316c35b86bb28ea4e8c02083c706fe0e8cb0940cda84a4e2c23080cd125e233c05c426d84da004c0f583b1104e5a4c16c8d432ab634ea16cc3b705b236721dbc8272a2e556c00096491ac90abe15792eb090e0d721d8d62b03d50e961298d8684db594c136433dabd63b9a136c36f03d65a4c13695211af509b61d28711067a09b469f433d82461d94218833c874b54846a6969f1ac50dbe44493871b090cf6388848b09ce21144238867213a57dca18856504da352a13dd223159a02e20f5c1eb04f600fc9198275257e19bc648962e84f707ac919827a85671df4a1f427b84f600fc072803728b109ee0f595fb1dca00fc33781f300ca009c7f081312d2610d421c8077178a44ac01b8fc115be458c1968041039a0f34044811b1c9109d601880e528b107ce33a80130ce500be3d9802f0f5507ae77896531afe07ac01f86730cde2a5cb008ee483d7004cb1a8275110502f62308552807f07cc01f923303d635e40f58ed52c5607ac6c680bd03c207ac20b88831e3907ae0f581f3a3e600fa0f5c03f246602f40f9803f03c2488400981eb056635f413d8d3e856702f401f801303c248840f981eb056637cca30882b10521eb47c48f9d0002321418642b383e602f401f801303c254240f5427ba8c220a47c492291f3907ae91081eb04f6387a0f5c45903d6369c9b2882b01ca5a4c40a8d65257a556c6ce41eb88b21d5c159932310560394b4987ad039639cc7a691990daa07aa159c02508b24d1c96c937929be121c415855f0f5a4d140878a912ad909eeb158d4e83e700fc91980bd03c207cc6bf803f244231a405e875704f60acc6cc8427043a482c54042b3848a004c3ab818904e23bfc36a8b1e84f73b941f583b704bf08ac87d807283e707cc01f41e7a86e3baa01fd1ef007d06867339091086250d4236415b88b211546a4403f82b602f401f87572bf61ca4775870d1415056e01f80bd0eae57ec394827a807f056c01f81a11b263c8ca6181e6834300fc76a815b017a00fc95f81a11a821164991882b102a03940e581b3a61e36420d0d2bf02b602f40d9821d034259820d9c0bd036614f40128e070aca0ec20d9c19f043a591c0d0c22903423fca0cfc19f1db500fe01f81b31ded07ae1148189141106ce01f815b2c56361201fc1b31afa056c0d9803f017a08bc843882b03d61eb48cc41eba9f6391a0d9c2b30366056c95f803f017a07ac6a58565210e20ac0728133058e2054a8841eb817a056c0d9845908e220c43cc81eb0e12) (q (ReplayFast.packedGroup 6 0x3e24041813b105642543388d81179a36243f18a5d1aaa121c18843239b021f8c6aa41e7802600a422c80bd00fa19c4191853126f220a47c492ff2702020c6b1824d027611ec6e182e303cd0c8e05e807d08fd02860ab84cd296a41e419180a122fa11f223fc671166e093422c802908e220a47c48083027611ec4159095002614c497f8d5525ea0b8e1ea8237294e3c6422286f705c60cba23ec237099a04244b694b488f7198c8d3429b825e01f414d44458266529c11b82c71e321bdc39186810cfe1244ad589bc85370a6c69f434184620d0214dc53108ee20ac3d6944522ca048c077c0ef1b8d065e11b967c817b01f433880bd05361164014844508f635d4010853126f24efc477882b105a035c11487ad110e4594024810f032e07ecb3e447b805211640098d73004214c49bc93bf11de20ac414882d01ae08a43d68f89110e4594b19914b010601240878e270132093409d81fb016e25cc0824445888a45340148be31b82112c50f92451aca36e403494ab08c247ac9709318888b4534009802917c2118c9bc80db143e46e49228829105a20cc6b1813b1b6e3e2444387d3013255c42669381009628fc220824d03f6043c85591210a2e0ebc8c1854c853711f429c83491a9e38cc984811f213a40bc0bfc48723d502f603e80bd08b205fc14d8d7518860084298937911de20ac11887ad1d6210ce2209632883f02640878356853745346c3417f80fa02f40bf914d05363a5c10bc6610846085a152c45920c6074c08c8e8f1c72309c220429b804200a422c9379166e2eeca10882b105207c4126822903f608040fe87ad1f120a8414e94450106198c1d783930182096c3ef87e10f92053c298829b097e1b2462287f882ff35a40bf92f10a7200a420f937901b646e4414882d106604ec7c488870fa64e04025824d03f610cc92282a1054a08dc1d79121021e0484b459110886719843318dbe883f17e43ab87090a9a27e44fe86610e522f7c2208d6082ff2cdc8dc824d1f2a20b4443813b083e043c090817f0302012c0fd829b0866198c40d95ad21064442219cb5917ca1104777429b8e120a6a20fcf9510661f4c41688870a72448406d83af009607ec152829d0cc608a411b854d019a406c88a8eee842f167c2c282170bb502f603e80bd1a7e0656b3a9444817b371c0ca841f1a7a048405e441f99fe047c5f58440832b06541dc80cc87830d0421688ee877308c469f4195817a59d48b240ef9be22fbc22040bd977e11046a1407d889a3f840328671083e13140ca83b908fa03bc7688c43048201f40878fd71fa6121c76494e524d202f2077c4c501de1134032801318824aac46e8fd31fae3b1c2438ba724d249621dcca1f089a0d247198c0114fe09041248e311c2a09cc71b866913d50d260098dfa84e71c341dc829a832b107c2628671032a4bc41a492ab04e63ac21a4c53126f220ac4149095224e11640148f8901064bc426280ef089a01949558e3b18624c945d3810f276a0d24243926922f906566fe8ddb0ce211ec6fc81150a723e54219882b105a20cc84a87c1110e20943e9958523d20aac86a80db224212240258195040207f40a0813d0782203441a87f909321b0c25c441f8ce2107c2228e3908fe1204744824100fa520406d882d110e120e02591eb0b16476a240ce390a72113403280131842118c95588dd290249344158e81212a2e9c99d857b2d6645f223fcdd70026375223ecde9002637aa20fc4451c72371c030844d1f2a2cdc219882b105a093484a8887264a107c087843101b61b1c0258e531ca239140fd8663040911ee2118b8d0ae64ef42268065152a0b245d38178888b113491a44338a723e544159095030a495220fc41f005211642269325021e08e471c853900ca3e5459b91b9248a20b4419824d0276221c3e993ef01b64484003804b075e4ba40fd829f097a4aac7348ee708c6198c31e87d0883f4aac6e543f3899a443a1d8c44d18763b3c954848f090e124492794891d8904be68583b12c8204ba1d5d3cf1de504be09783b126fe3a449488e471dee115c1d5810087e31794262845727e22c04415882907e60fc484a916d09ca3fc438787070cf104be0978d0a878f12fcb3c427382363f0a097c3b1078e04bcb208433083e004c70e8eb71ce2004c1398e1c88670ec41e39641025e107c219844508f619842cf84cd08ce03842ca84392156193223dc5f90472133403280990256459c2ca929515ba0594194867d0d123eb42c79564888b08e48ff44339be63a449788e4686970d2cac2441f9d72387c20f8273899a59ec8dc412f878e04bcb208273002638747a396d31d6d09ce7a48eb91c3e3d3cb469230825f0f1cb208433025e3bcc1398029248a3a42139c4551c1a444c6f0412f825e485c21b82728867034c2198e3923723732219cdf325e23a4220fceb91c3e4bc4739441d8cc2167cb58864e87bb596483f43b1876219c41ee8d7c882f17943b243dd9a160f7422b83e51dc50f761ee83f9147641fc3d6882b082e10749bc8e1c883b41fc3d6882b00424d943889064882f4de4706441382460faeb2c916487bb0f745cd83dd07f24c243d88fa7212e047c2288539007a0fac01e8f371e9e4f9c1ac8f49123e480c2ad94aa87f3004c77c43eb84ce55047bb43e5824652121eec3c72aa20f7474883df8476) (ReplayFast.packedGroup 6 0x20a484a81851f1249540418ee72cfe3912077d325021e04ac71c85e50052018422b9327265e20ac4188257212a1f0442682ab0c6614c489383f0819746bc22691ed264a3a6450f931a8093115c07786710092032c09e8cff290904f6338804901de032c0108457027a415c96e8e8e827b19c402480ef019604f41f58a7f1c4d032e22b80cb1a7a350c0a28d4d077245520a2cd431a7a048429c845726ca20ac84a814e8197032c10794b1030a42540148d7b1ad22f2c5e38d83264e4cbc8dc853914be036c416825504ae051484691610ac2221c261943d009608043cd40ef809219c407781d303ce008482b8df083cf00a4010905708ae14c49bc9451277e508ca8188290452035c0fd810f02323e24041813b18a2391404c90db2326488c1ab848f09a215ec6f641d39a7e35ec0148457264e2f3441588290a6242547c491270106355409d92ff2326081c6c04157891e49a2077c0490ce203bc0658d3e829f47ac2438b8509d235443829252819736146bd844b0052115c2c5823b23d6121c5e693270a6220ac41490951f1227ac2478491010619a490d813b1b1218a4a1b8b850196107c6aa40ef8092115c33880ef027a0f946f8413d882600a40108457189e312c774853126f22eec9df8829284608cc06e8f8903fa1f648a585af010503be0778a7f1bf503be211802108ae055c0da846114ee03bc0a7813c836b47c47844157884647c41568eeb090e048c51e414f94fe08140ab81e6827b47c478b40ef83a629fc775404981de053c11a820f036a352c69e85e5264e20ac0c28601105a221c5de88290a722efc22082c71a7613140808281027a002400388a302821fdc02441b59ad24bc40da420f8846083a11ac45700424b746ed802908ae008496e8b37046e0a94a10824d1d3a07ec1eb829c841f14c44ef89d90cd615320a7c0ef029e083c6a68bbf02f5083e19884570c5a0184014820f047e4c9c4148f89010a093412b8cd90a9a35a429c9245143e50bc4c988b713b208d43ed87d9106a1ffc18c89bb0e9e27fc318862f13ee4ba420884c1093227ba107c0291ae649145278a1f1b6e04ecadc8d62829f03bc22b8021029e4b746ed414f81de083c010845725ba053c11f829b08e2508c41481fb1f123fe48a5854d049a0a7474e8fd128250a6e01092dd1d2d053e077814e841f115c53f814f261a37a20a7c02127de3a62077c14f257203bc69f85e508ae00a4997932704ae20c44268633036a57cc003942303e207ec06b806106622f1c298823707e2043cb3e41b59aaa2f3422040ef8662115c07780210bf20f5422b862d00524de459b8bbb284207c44158829049a08a40fd80d70f5a3e2414f9165010619b4087813b036a1df4a53414f829e36145e6817a829f0cc422b814f01df11c441587ad288a03ba0a7c02107aa05f41988457005211c45dd942303e220ac4148229046607ec06b87ad1f121f64a2291652296020c3e3810f049a095c09d80c1029e0a7c0da84eb0a8e1df4a144205a90e393a01dc46902be024401d826329d1028690d928e80fb04bc03e8205014252ec6c340a18142083a12dc2310781083e1de8e9a840b50cc03e41e184620742050d433014246bc6c340a1a79e4f5405087ad105611d478540bd88aa1484a6540a1a88a394203ec12f0ce201f405e829b08b200a40508c7703c217e41028be30a624de44158829212a3e24041813b041e36e497f8d65224e36741ea8133088a15140db420f97c61f8c6b2844123263674103c3a724b508160f0817d040a0534103937910564bfc3d694451d0d0536010802908b24de459b8311105250840f88521097e3e240fe820101b21b24041814d1231081e01080291ed214c425f8da5277e0d0474380d719f23ce2102d2b907ba08c477641e78a8a11843358423099a4d6c9fc8517093e126c107873f0b0217841e985da83c300a422c867103c22f8c6e0844b23d6162c11d853126f220a40bd848f092227ac7c48d9d243619a404186291b8a1c9c09d94370dea41a20f0c02908b219c40f091eb0b1608ec9bc882b105220b43d68f89110e51148b2808320e2043c091813b03f6495c9f692070d7e06fc1638c8906ae39a20f0ccbb26f220ac3d6944522ca3a2409182068297078477740a183ce02f4338814b0026081423180a0840b004c01484590cc64de44158829105a1eb47c4888722ca452c8388123049a07ec1028eea840f110477540a1805211642989379277e20ac41480d70f5a3e248b28083021e048c09d8eeb07aa06d417180a10a8d052e05e81e702fa19c40a582170042004c014820704b63c1c29084bf1b4a0d046388e4d08823ba212dc79f22521c141db8e4c840f0f749c68c7107aa11120a5c021005211649bc8b37062220a4a1182070a4212fc6d28f8903fa08043648083029a052c12d87df0ff2301c6258b9508810c46010802908b24de459b882b105207c4a1187ad1f1207f4a228083072603045fb41e7802602f403e81e7062236dc290801308c62f8401484590ce211d44158829212a3e249c080830fc6093409d8d6308820c8c41d91931dd61c34855844320de370a191d193097a2d4ca9e925a86230c44331832308c611ea191c45908e220a47c4832288f72cdc1268fa108b200a423888291f12020c09d84411076464c85590ca8623116401484711052))) (q (ReplayFast.packedGroup 6 0x8c4558414b8026345200dc01b2556006c22b91ed029646bc29881a79902069c0d2c473105642540c281a4834f4db467d8a1f19d1069692a81a48297006c8f6814b08c211341f9414ba26a052c66b8cdb19a2337c388811b274d052e89a91af2b12115c239882b105242540a590d911ba33ec0d2d1271c71052eac48cef09ca3204388800919f64914773410b828e042c1e3401b8ce2330c00d814b034e06ac0d28b9919ca115ca818473000e20a40e98cd12b06337a0e9cce7143e33da0d2c01b034a052a0d5c4cd08c2248c0b2844119f20b5c5578a76834f052c00d92ff0a62115c239882b294e4254382955f19cd0696230823f02ff05ec163858b03a5052e00d80cb19aa14c422b814b08e600044148f890106343c0a48ce6829711cc41587ad190a339a065cba30881028611f871f0cd20af41c2401b8036032c09c9111198602842f2841719ae33a48b78cfa8143028422b8cd719d233ec71794ac81430284689889708ae052c25e943912ba19a49b28cf51a0a38bc67140cb9986032c00d8cc31a1201a405084cd1a26052e2308ba30401028609184570142337c68096ab1a5d0286687812302fe28f200dc01b0142052c20b95d119d21314298815580be115c58080072a05052e6628cbf0a624fc486691268143006c05080cb882e3422050c12501324bfc0348b97198a332423a882b212a0c84243925b15ba0d0a00dc0a11a2647c42258457198657440a580cb23d6124424780b508064c9c558882b04521eb40378007003605541f085450cd2595490c401b8452006c0ed414ba3d6052c23095d108ae123c20181a5264e2ac447288e3105608a40fe931f02aa151483a41a58806574422b8669264e2ac441582290f5a01bc003889702ab118422592e1238a543c31482010bc6433c5cf414baba2032e677817f147a3f5c66d40a1824a4bfc22b80a119be332c77580cb1a5d042e9c8937a819714840918bb5273a28f45d984870276496c8b340a1824a18b42258a7f23d6124424780cb081215dc66181ab0142049497f81a70216052a050ca770141042e0aa8125013247ac24892ff087a042c8f3886b0349052e69985470296048c4ab41a587c2592c3c681a5074106ae04c916706ae10f453b41a78cd2041669995f48197049404c91eb091e1244243844b25fe100c08281550196069c0d5926d0886188438294891a1d06ae21f9698834f19a42e88d330a8e255c0918eef28263472065c069172e331466481ab2436522490887050e1a032c0d34105824a47ac20192ff22ce06ac02f862d25fe0264092810523ce459c25e820f04764c7a107c4570cd234cc2a388b7036e27fc97482930c5e26820d5c443087a112c5cb8cbd198a33249bc928f105646a4a459095291206ac38680cb8cd2333a024c12f2976012203ed03508ca00f40338256809304bc03e80490ce2083c065429da06202f214cc6ff0731083e14c8049282219c4107829d001e38e403184c50a6240d49f88b01106222dc42685030d450a76298803d0ce2554494082c1079e40d409d84652a365044107806708ae0a7415282ab80421ed4b1942a59ae6358c1409364853b112c11f92e1130e08041978487097a0dec08793b4853755440bd4207840e108211ac23520690a663388049041e18b4119425783ce28b2119c465007a546c81a80672b9a007c11a8a2d01a208ca11ac12d0469083e9e783c30c5a4f545ae803d2a8e0b4c16a8465007a554403381330582454412a80bf276210841ff8423041d09568a8813c8483115c351884d2731083e99f86492bc504f649784a1003e123c1619116819704f400785e508ae18b481a813b01964d9441588290f5a083c0879111046b058c232803d1042247c0a78233a762108421183ec841f04ec8b29023186a38e49d39598819718b41e180cb08ea20c4414884d10461a8c24a80bc81974f3c0658ee6840f16a42ab868f2421028622585870141079e17280d1035310842d485572bc5051619486ff035104f609e814503ce081c74c8457261a3612103c06722221194aa88457130e080424384bd1405081605c84d52b923ec2100c44b25c2261c6bb931683fb112c4c3855325c5079e88881390a62568a0a7ca29091e12820a2c13d0c5a0514087814f14fe3bac71381211ae5053e4108099007a247c23283ed284e108451483ff091e12841708163256e04120a2c03d08ca55440a2842327620ab4247951f29b212820a2c03d2a3e00f4316846508ae14c4aa89523123e0fb4210809905aa0b4416182130942495c34584cf26220fb4210846f092a20ac41487ad10464594a658db6827b18b41e1955101960f7c77540cb81ce4f5401e954717220f6c16a8b5d279e119410982c3062a495c24986ad0e5242bc39586dd267e1a2c57c404980924aac065410188ae376c29c92e5105620a44169095030a221c92a8dcb098a43d408040cb8ce20124065813d08ae46bc6ed853925ca20ac84a818526b904f609e91af1bb637ec14c814f08c2113499282390b1647ac0a280b503a74cdc8bf414fa3d6121c51e8df6828b0904226806508c24b844c38491091e486c94686290c4a19a48e2413da35e11341a9812b01324aa46f48eeb090e048451e8e2b08c2133488340ef947a3792065c0492556012406591af0052113422b80ef0a724bc497292451056) (q (ReplayFast.packedGroup 6 0x4a1a0f3c0131d31071e0248790837b07ec06b967c82b3115c7b5412f8da20e3a024d1e70ea61c7c1c0400f801e012468340bd897e1154232803d206a510409d842b017a167ca1d408f8412423a024c049001e3b52024c00f009204bc3389551011e11340ac81a9975202b60ab80a9a4b245f4248830b262d02960d480a9014a02b41aa41a9970e200c6d0418b88ca00f4aa88167071105660ac8549011e05340978671089a01e481a8fcb06d200f4232951b2aa2019c89a95cd289228b400f8ed301a23dc464181c9038e254c3799102811f05640a6812f0026119401e95510ce22d7481a808f027606a4a8f927303160b049fe882b0f5a06f40ce9164837b35ac1408d56835305342a493fd1052208c0d484950357108432189f8835302f475083bd1b1d069649784a1003e11e41df4159a79e05620c5d673212a1eb476984df22ca364c8498d5682b32d74097826904d640ec0098465007a55440338671206a477c0ac825516aa10849a0816d81be1d5c29b93d6829f0b0405f83ff091e124498b90bb0de60bba097c12f0846422c097818b14fe108c61e859127622d7481a824d01a2053c0a68c0a829f053c9fe810f02d9062e097803d25f20ae20b6c82b10621eb442691651b2a58246c9414b8242046c71c412f825e052c0a68465007a40d40ab818b0cde27e455f816c831740d4232803d2aa2019c338820114b205b60b68420829704bc158846500ce15240d4844d029619bc06f87570436062c7e8946f052d062e06f87570a9206b40c583e906ea0ddc499414b834a04bc0d48671089a119401e955100ce06f40a59299242206ac34793aa837b119401e8067220a079c0ba82df040e06ae250848f23d506a609785490562069411984df29b901f694c8465007a5544033826f05a607d403e41a5807a06f2097c671279e04ba0d0c09b2c3d065652d90c282ff24bc4ba84a0829717c42f7931723d504be232803d2aa2019c5ae90352a3605649b3816d05a601f6210892f1c010126007807d1bde0124097817f002606547e58229089a1164a24814a832b3a9450f8e5e82ff44d4024412f809204bc868822902fe1aac76980cd0236390a0bfc46300261134032867118fe397c9768f2d174e055c298937910564254355917d1da6046c99d412f80923f2c1148013089a04bc0bf912929563b842f190a7210d05fe009812f0d563b647698711075904be09792ff1e5904be014845908ea20a47c48083027619c41e2919280fb003c6f7800f00fa04ba0a6c5391605052e769915516060692097c049089a3a3450f810ba896390a03ec00f0092042c097807d08e220ac84a814b1cc23cc429886ab2661052e238882b030a43441148edd224a1c443558ed2825f003c0858049089a3f2c97f8c23045219bc0978f2d1e5e218406f412f8cde13ac06f812f1e621c241d6412f8452218476e410b9fb60126024810b1af204bc1de8ddc825f04bc22c82aa825f116498680290042118c009862d0ce23a946158c29029a3a8c2118a950b3e16c424a812f1d421334581825b13b23b4c2818922825f116429084bf0295042e6bc804900fa4c347464049821601240978d7902fe06546e4417f802618b40be817f062206844088015004214c49df825b01ae564476941a1a90e3972097c4550a4204bc01081a1043237220d0c12f004200a46d28e42825f35049768d568093042c03e8d790042012409782af1b9105fea438e5e825f00a46bc802100fa4de413a942103e220ac0fd80d70f5a51148b28e5f021e5692085c10b025e118c316817d0ce2115429084bf1af237bc014817f08462a542cf8a77092a16c40a5c14b2bd105fe623814d1db5052e7c48823010a13d412695ce82170124085812fa5fe3b62085c07d0ce213ac29084bf0216108c09780212a06043c1388c23183a10d421b8a77068504be6a08d951b2601844568b00821719bc0fc815c809329fc6bc853100fa162c010948511de048c024407d88b207aa024ced30452478c0bf401b9f12042a007c049025e006c0078fcb089a47b4114823d00f230b408785311a261c440d0400f825e012403e800e827b1eb43e095bd260d01f6a19801a801f04bc024814b0ce2006c68a807d027a1194aa8806708ae06a429881ab034e339400784c503f9003e71c800f19e507f6033955108ca115c0d581551a2506ae0ab8201047e261c2a984bd2a1e121c3828326835301f409e829b034e3394677958902aa34bc6798d01028643cc00293710f8620bca5641a79996003c660407d827a01f468a853122221194aa88067034e344c0078cf6834f115c1008987097a599203ec13d1a2a444403e8d13001e33ec6608cfd20ae017c0d3407d889629fc03e414b8ce204bc024801b027a08d468a803d2a3e04f40a5800f19f6330467e805f0246415c0d3c00727c9052e689803d08ca5544a91844b08ca554411d858b13d60b0ca9a413d878604f468a40cb81ce032a09ec2d527aa4f3c232803d00ce039c0658d13027a0902065ca7f05a60b54225813d0351006e00d80cb19aa4aac22c91af0a6234540099135034d032e00d814b0356335406581d28357006c0a58cc319aa06ac97f8ce70a624de441594a7212a0c120d5cd0f08ea20a46f180cb19cd052e0a581ab197a335c66f81230eca08c41b341ab9a12330c09184591a26) (ReplayFast.packedGroup 6 0x3c05081590352071c104853103561134611847710661f4c7668f671726062c74241ab807a1194aa8806723be467c5ae8fcb05aa4ffc0d281aa841309dc0d6c067066906a60508159089a55445d281a9038e02840ac844d18464f3c008800f04ee19bc78781ff27fa20cc3e9949528923bac46e8981032a441409d8e13216e3a620aec7412992193c2218411237505660508011001e071c13b8159007a2d74107881104d20864232806701c61d5c0768643084224bc78785310a92007c0ff89f712f6071448494cc82b302840e3803d02b22044008800f0432119403382770a6201641048a5b044e2424184823302ba1d5c2a381ad26562a3a104c011001e071c050803d02b2204410c8f0f03fe14c42328277041208ce7df8f0f0a6211dc41887e903fe00f4232955100ce2e9413b824d04d60a0c1b78643084224bca5f420982ba5b0c5724159838e00440078219046609dc337815d02b214dc2398f1504123c22119c0a104320044007827705710866008800f038e028401e821910224f3c5d28f0f011b07fcaa88011001e09dc5ae826908ca00f4046927300725654408806704660b0c11a851912120c2411e8c3d0842140c28782410c7e07cc89e878f08020ffc9dc91fb06f24d42120c941141212d44fc423d8c86277c4a08a09095a10444f84235807a1194033898112f2190c31f8421227a10041ff86b9266a4e92119c157086e132c05442198022003c5ae80a1038e083e01e846504ee546cb0790c3084619bc4c081ff1e1d071e0e38ba50022003c13b8013007a11945ae951b00f9074e9d98ece838f119403380a108964b840098011001e2e9413b8b5d0b1647ac6118195007a554403381a1262d04a634a8747046902860088ef71fb6004477b8011001e02840098ef926c637ca050c0111dee00440098ef90252004c2e58b5d1f7a0282094c01300223be42bf80a18026004400782771afa0084a2882290141018eb3a907e8023083c03184590252071c00895f119ee55e4941406380c6071c094820f08b257c410c958908de20ac40a82331a2215941fb94d703a5086610784590a6211bc41582190467083c22c853108de20ac40a806300223f6411e41c78252071caf895fc8437119c1194219902a42540948011041e1164af883ef14924bcc987813b219e4c5467841c78252083c22c84711056205484a95f107de4bfc97990cf19cd04a6af881c680230044094820f08b257c4238882b0f5a2a4c6614129841e57c409494c31995083e094820f04ee57c496242138a62523423b420f847a018c86b8010840f14fc11787a4838f04a468941a7853a11d2094cfdb002657c468a81292be2330a094c0250252115c99394df268e20ac2af84870f5a4d140878a9082530044af88cc304ee0094ae2945081ab086491840a1807a1194a8d8b5d26ce430ca82408f876a505a008c2071986003c103823d00c60284008808f04ea224c007408f8026023c06a8cc1197a33240a3821281ab152429883f5030627642d5842a811f152406a8cc1091633240098ccd047e023ca448a3d199e1c1408783d70cd2071a06ac025002604a401292dd023e115c06a4129ac0a340a008c2070142003c11e867100c604a429883f508a200440d382f5198232f46018a49202232fa0d3c461047a003c1fa8067007a099c7bb820f0856172c9d8850b09362afc224863b16ad004610d824100fe40d40d3813b002234049568cf28253004c094821b899a5044491813b0427084c5248cbc8427009412d811f2982334a094c0130252339c2628213022a3394660421384b63f7c65e4129847e004c23083f52aa200f45ae90350072546c43683cf043610ac2e5841b267e126c55f8b8905b1042611f80490e3e19a4a9d8cb0820b116408240a180c608f486b80a0820b115466d40a180c608f4103800f0ce2084c050801327aa095a050c0a127aa04a41f782f5172e32f46668ccb00c255f425e8151021203fa050ccc327aa04a497f823f07aa01240c185ab07ea10ac0508104842708f4103800f04aa018c11e8207001e19c4137824100ce5544232803d0786546c11b8213057e567ca5f42818266039c16093572c3602fa137c063047a081c0078ce70266330c11f8025190a40cc711424187de0bd46738ccd2be6332a031c24100c64dfc11e42418482081c007826f19f6224c662426f8482081c67b8cc3001e04844414063840e339c0078207047a0904137806319ee287c66a4063a52250cc67b8ce71a2a1314031853907de2c04689426f801e081c11e824104de0956009825484eb0044680426f84de33dc29c8d1508ae11bc41587ad268a330a137c14b21b233ea12dd4e719c206646814241847a5904120425785ea330a120c20719860904103800f047a17dc689425598de330a120c23d245a003c103824125fe330cae888828483330c00995d3268a539c3d6950b1a610356666802501a908f61038d06846b119c24d859f2235033e032812b289601dc21b80ce84671d0432f864c8437199ca514219821e0352107c46b04ce00f420e9104840f57c4007420189a202a20fec62d0b56108c54a859f184616142cd849b13ba276c2a8859310ae21242b686970d361aa434a89e1135e1d1c833920a834f32f40d38ccc83eb04440d741f19f66577489e40ad974e02b20f5c13f2496))))) (q (q (q (ReplayFast.packedGroup 6 0x113403185f90022003c13b866f011e4ff47e595ad289207fc418822908c226043f4828914b607340ac83af028a2bbc75840bd80c617e403e8011001e09dc33796310022003c13b81ad279e113405e818b27664c9c4158829105a221c0318011001e0614ac6807d03423c34004c45700c61794008800f098a433c004800721650686a248eac831701f4008800f00c6074ca4a944902b23ac4116814b01990566008964d001d02f69e7844d0022003c03181ff27fa20ac0c2808f2b1a004400781ff00fa113493c408f80c60044007807d27fa20ac0c290951d9e14c4aea920c80fb023c05e807d02b2032e21182c9055901f605e81590846018c065807d0bca22b445492b480fb02f40ac80cb08460ab4243858500fa045c0318d4f00c25224456834d13b5032e03e80bd011e045c008800f1a924d8c6dc40a981522bb205ed2c3017a032c094808f017a4b0c16e84550b360044007827700c617e419581a108e620ac41490951f121f8c9b4813b03e2315477d8c591c8e2974093848703be0b2c87040cba586071c05ec08f00fa0044007827700c617e4961862d0342032c4148823017a3bca03ec465007a0044047800f04ee2d74a8d936705b601f2047c08f02b200440c58461084629dc4ef802703f9062e008800f011e056413b818b0846045c138899f074a34fa0c5c08f031507b683d93fc811f082404792c303da07c42cf801100c614c49fe882b105220b484a8f89110e4bfc9b48e4702761314893919b1dc63becaf087092a79082604792c3025107c60f884590022003c0318e912b824d620f8c011001e018c6f0853127fa20ac84a81852b82575470641eda586023c0e3c011001e09dc54d8b37025300446f9408f807a4f3caa8868d2586071c2cf90432b2a0d1c0bb820b223e0bac094808e83c755e40909090811f0044007806306e214c49fe883110661fa43e98e91011e3b8a094c59b0936090cab982c50b9204a20e3d2c3279e071c008800f00c64c9c415882d212a0614443958d1dc64f3c0088e910a7252548e441c78022018c75c853127fa20ac4169095110e52541ac834b1ce506c60318011001e11cc41581a9a12a061419d41a18022003c13b80630bf214cc186902083170044007827703c605660088d7d022f018c00882b7001d03fe0318011052a003a065c0cb0656408423b40cb88ea3d22050c02f22a5018e0658fdb00c602840098d1519860044007932710561eb4a188ba302f63422065c0631a2502a65648afe814300446854063814203fc03181590022003c6fd80cb089a308c0328ba518ea3c3c0ff93792c9a14c4415882d1d32425444386ab0262012c775893301ae08a41aa907d090e123c2488351015242ec2658f08819700a400880cb001d03fe008800f02b2018c0508dfb01fe00440078f0f28ae3612063c27704e219bc4d380c728ae0e9207fc423184610d453b82ad1bf62e9407f81fd059103fe01480cbac923c52031cfdb00c5031e6fc82531e21018e008800f04ee056400980a1089606842c591eb23e2308c0c5820f18be2e3c03180e30a321524298875713ea08244fd85ad13ee1044a4740638142112c61191eb0022003c0ac82770342004c2c591f10316083c52d8c5f018e06c45d280ff03e206a42388831105a1e64443804b01ae071c33980cb022e004c0d88011001e11c441590950a6247ac243858b089605ec2478491262e486c38a86290452018c83e8d4906a2350a065d1f10896308c2c582770b220fb40f68b790b6a16dc181905d0a9e1a2434d8c3903b615bc3aa817b1722032c7e38851118a124c1c888a481ff02842258c2323d62e3c008800f04ee05640098271134e19cc3ab8011001e09dc0ac801304e2227c050844b1846296c62f80c723e247ac2c58ba501fe032c10c8fe5014e4642065c40f082a032c7bc420f8026112c61191f123d6162c13b8271113626044b8867303e214c44bd87830d720fb420a809b003d0686008800f04ee056400982710142112c5d2820f0b1647ac611818b0342317c28c8b8f046608d43398757043207c40d4964d1bb508664d189a9134a086449c869b05fe15442b3423584ee09c44d38a011412281c2d681f08467112c61191eb171e0044007827718be146406391f1002610440f68557295605ec09c9111057506862258c2304ee004c1388971034207c2107c4610022003c13b81590142112c0098ba50b1647ac8f88c230316071c33987570a8a08240d08a97171e0044007827714b6071c0a2820f0a6227eca7089f48433268c4d485ad1349083e008800f04ee296c62f80c7002619cc13883ed03da10545bc8fe5060641740dd81db015608a430a961f00c6124c44f83a51a8506862c5889b03421b3c36586b88343118422592e123e247ac2c59317022e10540d042098022003c13b827103e2268c4b889a10ad62e3c42489a910f6221425a899d016624e20f8c1a91bf1071e008800f04ee004c1388981134e28045c78a090352524c6fc41a988b200a4a1083a4831709dc13881fb03fe062c4d189a70ad619cc42888490eae215443d933928f626944d483ed18d9062e0ff82791bf2018c1d241598022003c05081c702b206a4104844d184600f42328067174a09dc29880590356152410781ff0316512477580a503e225ec1138309051e254a107cba50022) (q (ReplayFast.packedGroup 6 0x46f48b995af27e203a4b0a90070812102c41488bf086e02c4ac1929512ba06746ab4011802209dc2fc802b8012469433780e30eae037a00ecae300110046004800f0022115c6c382a31d350046004800f08c241ac2c88037002208bc6b48d8725ca1794418884d056a18d469f824d232e4a4c09d890d1aa900460048425006e118483582770bf246f48b995af2c2a102c05388bd1eda265a007c425006e11848358065171a4ef42df805b01624e540e489328013003c00880091a15003e298802b08aa00b400e8009009a012c0828bb1001e0234ae8404b809a0074004804b001f0044007801d00c608bc45c404d80561154229842d005a0044007801d00c608bc035800904ee17e402681050182152467e803d206a005c4c995cb2a360b5412584872a3205d2026c02b08b20044007801d00c608bc004808f009a334a047c01d0022003c031822f001200f4a8f8ce5117100ae298802a80fb02c4203402b80fa0044007806308e609dc2fc808f25fe030401380630022003c00e822f08e6023c0e88069001200ac5d18b0c811f00440078063003a08bc41587ad00124664673408daaa200f45ae816704d230bcae9407d80c60044007801d045e0024a598cf680970464b5a402d8a620044007801d00c608bc23b882b0f5a0614039804b0022003c031822f001211dc41587ad00e2001c02f802c809710c426b8604805b2c0468a402b8012342200ec009198614c423b882b0022003c03180090a6242540c2833b089a51246844009811a00440078063001208bc01091530f5e1eb4443882b00fa00740ff90fd28ae3edc859932700960bdc5fc8bf5071600ac016825c80fb023c008800f00c60024117808d00fa02b435e8f4c815b03fc004408f811a01f45ae85cb0c8658c2004c08d001200446be408d8022003c03182b700c617e403e8011001e09dc004808d011e14c4060866f0c5a009c056801d03fe056c238882d110e012c4148f8910621e64415909501b203740668061166e5134128824f26d209340038d81178e2f2c166813b02924ad442c8d550bce166419185fb0b69023e008800f00c60adc05e808d003a023c31684eb00120044007827703fe01f406381f30eae1d042a2853108ee27fc41686c5110e012c06e80d9019a2cdc128824f178e45c439c40cd801234fa063c011001e07fc03e89df1302031c3a0854502ba409c5b040c78012004400781ff130201f47e68a090daa362205ec08d022e0024008800f00fa018c2fc80c71a7d023600e8011001e018c046822f0d79023605e808d0a6211dc418882d0fd2221c056801d0022003c0ff804b01ae019c02c88df2aa2002403e827700c617e40808229111204ccb3e81a314b6089c1e880cc82030074008800f03fe562a066c06700b2237caa88465007a05fc0b591fb05864ec45aa8403029e092c0ed40ad803a023e008800f03fe00249d98d68811b02f40048011001e565446f955100ce00740ff8063011a023c114888927fa20b444381330096035c0d180ad058e05ac05f840503b5023e008800f16ba0934047801c811b02f40048011001e237c046801c817b0044007807d00c609dc2fc866f017a05b2060c1f901bd02f65ae801d00c60044007824d017a08b42fc807d04ee19bc0ff80091b0e065447991f8817b0044007808f83fe07b200ec0630022003c15b800900fa360a004c0cd0022003c0ff80bd08b2018c238882d110e012c06b88291f124da409d80c10012316413b882b212a023c2fc807d0c0610ac8d88a050a62391c00e91271dc5023e05e8459018200440078063011e11c441887e91d2257049cd8ee2819b0304047401d8262090c0d19591058e57841e8801d070a2e2435a9474817b02f409480c182961164066810117820044007800900c6052c0ff845908e220c43f48145105a221c02580d710523e249b480c11056425459b8251049e11340328c4f1896314462680dd0ff204c40568355101a24cc7738487045228f452e838d0511052e05e8bc10022003c03193fd0a6220ac84a8185067637c20a2c011001e59340a24101817a01f45e08ee91bf21164066c531036102f606680bd0022003c0ff806302020dc40a593cf16ba093414195bb0fca10bc22a818505d1052e05e80cd02b200447484101826e033405e8011001e07fc004807d00c617e412182c727fa20b4443804b2bc2035c2e580b70b4a00747f39474819b03340808bc1028b018c008800f0a624ff44159095030a0cec747410182b202f603e8011017a3bd2070c2432af604dc16381bf2b6a077205ec0bd019b5544004803d17b6477c16a8fcb16ba4f3c231806500fa0044007806304ee17e40d581a50a662d54210934101bd02f60318011001e01f40048bc101c200f45ed862d019a02f475640cd80c60044007807d17820334070c22d1dd103365e0807d0a7e018c008800f03c63ba205ec711019a0ec40a5408f802201f477a400980120044007807d00c609dc2fc866f2c61002605e80630bf201f4008800f04ee19bc04780e10d56115c03e8011001e018c13b85f90a624ff41a281b1105620a44168e11110e00249f584eb075a1c2406f40e1811e02f422680630bf201f4008800f04ee19bcad6944908c209c44d3825301c20402047c08f0022003c35580630a624ff44159095030a0cec776408f80fa) (ReplayFast.packedGroup 6 0x2b62b293c680675904019406d88c200dc8bf82770b9a02b202ec0a500120314b208873086e10d48e0823900ca00ceb31805d042a09dc2e68a1b235a27b414685c9054e0a841cd803322d23dec40180b100d9031611c96410186598c0048a1b21ae000c7548e0d143e398a061c2392cc602f6004800304724704198803722d221cc21a917f2c82085403282770b9a27b4057828d1ef602c42aa940d2146163c35a867d065a2b041e5839d073e153427640b380063b8a056c0e5026246cc60740a5809e029429880091436118499981870396209c24a80d70fad029e24584b6814b02342988009042a013c052939d1056205405392b12c75029e40a90950012286c0018d6909164c3c8b08a70814b0024001821311d1026e096835c811b55d4004402b84ee1734015406380063a4202fc0031da9014617082e502ee0fb48f281d6809f000c6be402d806e09dc2e6821521da45ecb21401f842a09dc2e6940504420142001c0630006004c004802d03d2007c02f809b006210948a7849527e604bc046804f0d1a11540d394b3028602249be8e4e80c700242128063009e06d204dc0030012004c016804f011f07a474c408d8012007c018802d00be018c02781e90d1a000c0098c7f1d4a3cb4212914f08aa4fcc24a81a72966050c72f937d270d018e0048425006e00b40f4868d0006453c24f812f140a018c00fc003009e007c1a44063ab0255ba02fc00915c6013c00f8009005a07a434680030026020c6a64057801207a4746404f80122b8c0048037084a015c027805f045e002401b842522e622ac4c781cf1eda029c205405f803e002401681e900061a340418d3d0a722ee45de93331a9600dc212812f22e6453c02b80c92b620e1c0fd80d708c641ac2c884950c5a11dc17389d913be20c441689e10a9a1524280877d0f32209436a84eb13ca278c2da84b70e721ba42b088071119013e0168def003f0024212802d03d200dc001868d00c614fc8b981fb009e017c231906b0b4a04bc00f8459002611cc0818eeb26fa07dc0d78e4e8107118c83585a5006e10948a7933300ca11345c693bd02f20c6c5d38fed28be0312027c06300060024231906b0b4a00dc212812f229e00b40f49333003e1164346801325ca287c41492a3009e01942268b8d277a16340bc831b174e3564740404f8012109401681e90006118c031845925ca20a49518a1f0a7e017c83585a5006e04bc8a7801f0d1a004c02b8d631b6e45cc06480692b6227644ef937d01320acc2a6877d1dd63db4027836f0649018e00f8009005a07a40f3800280bf002401b8425000600b40f4801f00263a94061805f1b26015c8b9811f12a23dec05881c50815017e016800903d2007c00180131d4a030c231906b0b4a00dc212812f229e4ccc346844d171a4ef42c68179090e0c6c5d38d5905623cb472f92a30791007e004801f22e607ec02f84590a7e018c11788ed08e60004415883110521eb43f48f8900e60a240c0808280c7002401681e9003e00dc21280030d1a04bc231906b0b4a017c22c806326fa017c0168a1f1c85018e0168ff317923b4a00fc0030012118c83585a5006e1094097805f005a07a4346801f17824df450f8d54803f000c004846320d6169401b8425229e00b40f4868d00c6017c29f8459003e55e46bd401f8006002401681e9084a004c769871113c6007c4ec877d13bd017e02f8009005a07a4001846320d6169401b8425025e1164346937d1c72023408c847110561eb403983fb1d19023602f8bc1001200b40f48d6880bf002401681e9006e1094097868d0006453c02f806b00ae03248b995b11fe64ccc22c847110561eb4039911100e2247c26684cf0a8501c608792952221018e032844d171a4ef40bc8ba705f224bc7f680a5016d017e298802d001207a421289d913be0cfc2a6877d186a278a025c00903d23a52015c3d52c2604cc0728161005646ca00dc66307aa1e7c473801b0e3a156201ac13f2c6d006e00d83d50f3e15143bf402b802a4d3a00fc7290a9a2d6a00ec0350cc615147c18ae922e9006e33183e10e8215149ed4011a8263bba007c1090a8d000e00d8003002200b40154003803600440018e990022000c00d8f15005a002400d800f08ae1094230906b003a509ca5982292a2a4e1a00ec4570012161410e81cb009608a4a59400f801e006e1328008801f0044004800f00063612008d1ef0011000e00885f9005600440018e9b00360e5c785401b801201346c340038022006c00e801f003a105c00485e5084a00dc09793f110561eb47478e95000610ca00ec4170012109401b812f023e0e5c29c81551dce13142208e4a80370024008801d009a35a483093f1003620a2026c425171a03e49de401f8a423a5200dcd81003634fa008c04d003e0024212803708c241ac00885f900ae00b475391732b5e047cb0a840b01622572026c009001e007c0088c091b2900b66048008803f007c016804d00be14c49f8882b10521eb40c2807300e2449426b90a8803f00b400f804d84520024212803708c2085402b804b0b0a509c0ea80b3294a10ec973404b884a44ec205401f801214c49f8882b030a4494578855f0e2200b421284090876102c01b846120d6003c10a809b003e49741f6402d8012109401b84610836127c835868d001e00442fc812f029a))) (q (ReplayFast.packedGroup 6 0x14402b805f0a7e023c01293850abe3814a81810f023a01c2047c05100ae14fc02f8457002200cc004808f2cba48c4245810f276a1314b4d408f80ae35e2046cfdb0065017e02f805780a214fc02b93f11056425440a88930066002450d92910022000c474823b042a004c24583f70abe51c496b81dd07da350c1838ae70cee19a46a8405d80220172031c0111a7d015e0018009143600446f9405180ae023400880091436376a008c01100c6066402840118022029a043c09f0151014602880110066004c0439231011e287c912408f8066091c00180130022002413b81e908b23ae412496c91d62556c71c40878012014413b81e90022116401980130006369c6ba8f9510523e241d28087010901460048033011e15fc10e80bd2462091c02881dc817b023c0088033002600247c88d94811f00cc7ed80030066004c00885f9174a00246ca8da717c636f410a823b006e122c0468d752902287c4158d65212a205448f838307ee0fb46ce855f0cee07746e283070cd22b9a028c0af03950046031801103320142038c487292e00ca008c05100e20044b24800101aa00ca008c033048e00440318a1f2d92390a038c05108b20b3c038408780024d22038c0111af10146008807100c61164028811f011e4de2038c07f0066004c0018a9a80a30044031845900fe00cc009800300a23e544148f89009e5b2454d8087027e391a028c0330006091c6be401180fe01c400885ab0306018c004803300e2004408f823b0afe199c98f821525fa437c0c885a1261654cc0be807f0bf22e940018a1d2aca109c0e580c30bc2534c0578e3f0ef2400c14f88fb2d2e14fc0698a2e802301c4028807f030601c40288025006608ec004821500c605f400994cf29ce157c08e947103ba0fb41838ae70cd21534b1d801080a3000c77a8063001200cc038811f0476085422c85f9174a004c001937903ea023c5d9824d028e31647798e4700a201a404c838315ba3b8c1398efb0cd2531a047c82b10521eb47c490c700dd01c6031808f006608ec2bf8667263e54cc004821525fa0644985929102fa14c450e84270396030c54080af00e21de4541408f80664a446c1808f0a621164237882b102a4ac400480332522018c11d8215002651c40ee963b07da0c1c57386691b1209cc6bd4063818a530c0318009000602f400c40c5801203140f480331fb635a2062c033252202346b4408f8006023a061c009084e00dc01985f9174a3fec924821e814f000c1fc8032811f439c019c0090066033404780a7018a00949bc882b0f5a20549a283632705023e22c808f018a029c06180890ff903160198009014e4afc6fd808f0192570406c80331dd600cc78481210189036600480331dd62e9403280c30a7e520441987d3061e0362032c03708c245fc032812b262a0264266929502ca0db206cc0331c9d03360019118818b030c29793a1028e42f485b408f818600240198277011d030e0198edd0012029c95f82f50012029c95f80331bf60024b2f8009042a031401980030186287c0708d63025a17f2061c009006e031422c817d014e00cc7758539024252044158833212a1f4c0618549019a08e48b4899301ae066c245834f25b50336a548db6818700cc77580c30191031600480a7257e031417a80c500660324b208e98819300cc6c240c5806600240f48ea4814f000c77b8033814e032401982070189029e004965f006603240628009257e029c012800328862c5a064c033018a032400492bf014e03346ee949b2cbe379a066c009006657fc06240c9800600242fb8018818b0314066908100660314064822f28b9033629f80c8818b0024001912300ba029e0198459014e0d8401980a708b208bca5980c8814f00cc00480a72cbe067c02f80a7806601fc17a80091eca029c019845908e2031441587ad19190316004821500063b8c2fe812d0189029e001808d1d21012e3a1820c80670024b2f8033014e0334af58f0700124afc06c804b1bee0374ae08ee681bb1164238882b030a42542b29579001207a41588a5e81b3002495f964101b2037400491c104723a5c4f6855f0fe637e206ec00923820bf401b91690a9202c4ad440d9ac82002495f80d901ba435c74783371be103768e0810f06f903660678e951c96287c6fb40cd8012029c95f803302b614c4236882b102a57ac9878db4817b08545b28008814f029c02780bd01930024052c2770149029e019804f00be59042988549116622dc8e08239021e264c05392b50bfe4e9a053c0091436000c75a8e19143e033c73640338066597c00440338066029c06480cd01ea0364ace85391f2a20ac84a81852baa000c004848b2b0a03746e980c71c210376524813b2b824c5473240d9800656747908c03149259fc72e40cd8066029c06485390012000c7ca882b212a061440a81b32baa122c98795851b36031c6b040c9801207a41098e96814f00cc053805f017a013a063c4cd013502f6ae080bc818b287c72340bd8a6211dc4159095030a575405940a7801202960f4806280bb000c6f94033814a01740048873086e10d411c91c100ca00cc0048873087210d48e0810f0472085403282770b9a00dc8bf916901ae435cb31828d1ef602bc05880bd13da2b74851855f0a62122c1fb93c710321c2441c8eef014e2ce424a91e50841) (q (ReplayFast.packedGroup 6 0x6608a813f21de5612006c007013e18b4026800480030284245806d001a009400c800108be07a40a1806b021e048c0c88007259a205454b8547010901ae8e591aa8033003400c8021005201fc035806f00da02849668883103a043c09187a90322011ca5382c701ae56da050c0a10019006603f800d00d601bc00c8006801b04d40368005028a4214006414580da576400682291466023453f809e826b071c036922d0009028603f806b03c50216010913280db021409a806d014205ac842815c814300040a183ef00c2179493d8813259a001a036c06d026a02142458001278247043e581ad021e0644050816702d6147c0119354828703e4842814c826b01b4b2081e88143117c03085e50e220ff2042c06d235e027a036c07f00de01b413b81e9010a060c0ed4085828201440a181450142052a036c06d014a02141f7807f00de000409a82f502aa061c25f92cd0bca245c4094135838a0602042c3ef00fe000403081e9010a05540c384bf0a3e122c2f2891714aa204c3848711261e05dc0c887d50065021617a81e880db01fc037815b036a0142000c0011fb60562006d22d014900060ac81dd07de01b422f820704a642140b585e50412064409a824325fe032426290cf001a1ee440980850002388a104c159210a0fbc036845f00c246fc25e84c51fd20322103c16902b2077422f806107de179410392cd10261fec26292ff02624704062420780da0174b20815883fb56340b441dd813e46bc0acc07f00de01b40ac809f210a001a0c1c02504a609dc22f81dd0399056603f800503fa05643bd960d1105056600281fd004a122c8af881d213a056464292ff0189056603f806f00da19c421581590c5a08ec0c18461284e29dca53951528ea1c649378418830707f4002848b22be207484e819102464d120acc1fd00fe0014036818300fe0bd40ac805c830716ac0c180a483fb01fc0f1c06f013d01b603f81e300da07a2045c373011507be94881ee83f32b149fb4065982201920fbc0130655002e22e800a8107304404141f5884a0b9a076c27701d907c613b836e816b1a0c05a40eb85a603aa0f6c3ef103d04960928342801b117c00641db83b601420f1c06f003355d400c40b58cf61a0433e84a880df001422f80b503d2001c01081e30b1606ac8a587b70f72035c3d6968300de048c0c841e383d2001c22f81e30149056622f815903c7094c0eec08103af08bc0b441598c5a19bc010867102b2057482b8191117a04cc4ae8119161a031205ac005016a29fc22f81d70052008495c8191024601bc7c587af0f6204ec4438fa702d2308c0e58437232603620ebcf97000d02d600281e30b1608ec8f5921503a655943728007016a048c08c819383ce064205ac62d24d607ec0eb81dd07da02d40c9808c83c70014604816908be1794003802129ea064411b83d51e320c5c0f181e781c2110406c41e382320f3464241dfa5fe03520edd0851985075613889a083a7161c248948a83a32824a378a0a839b017402b81a104da05aa0e5c7110dae011a0e3c1e9000d07160b585f7029506d60b485f7013d06ce118807481a7051c069400380060bb20d8c003051506be0018792835b000ca9741ab800631a20d3c00318f506960018c188347000c60a41a180062eaa0cfc0031ec1066e0018f5e8333000c60d4195800632820c8c0031dc9062e0018db0830f000c6d74185800631720c0c003198d05fe0018d6e82f3000c6ae4177800636ca0bac003195105b60018f5c82d7000c694416980063c020b3c0031ead05960018f6282c3000c75f415d80063caa0adc0031e3905660018c7c82ab000c6d5414f80063aea0a6c0031a49052e0018d1e828b000c64541438006323a0a0c0031e7d04a60018f3a822f000c7a1410580063aca081c003192104060018f4081ff000c69540f980063c9a077c0031d3d03a60018e7881cb000c76140e18006318206ec0031cd503660018e4881ab000c73d40d3800639da066c0031cfd03260018cec818b000c72c40c380063ca205ec0031a4d02ce0018f548153000c75e40a780063272052c0031dad027e0018ef0811f000c77e408d80063bfa038c0031e09018e0018df480bf000c781405d8006345a02bc003175d01460018d9e809f000c6c64033800636b2008c00317b100260018e92800f000c68640059afe000e004965f0006004400380050012286c449800903d200cc0098ea72cea357a008c0030066004c0038009000a59746c340078006004401980131bf90016053800388ae01440028003004a4b74012800904ee07a41fd92d8800700140048051006617e45d28003000e013cb2e85312aa24c9c415909500ae01741c192611aa90176004965d1af5015e22b800904ee5974993882b212a00cc009848b2ab604848d58d5502d23602027c007000a115c00880330a7e11cc415909500c648c4087812b255e371a003c0050012014413b81e9000e115c0288277000a00240f48011006617e45d285311a7a48c4245810f01de4ed40328e40800f59746b4400580a2115c01985f9174a000c004804f00ae0174aa8853908e620ac3d690950f82047c02f806f066200140038c5318ae0e0c723813d2b0a557c8e890cf028212342448ff10dde17ac33c405f8f5a02cc1158c0c80af00240528050809f0234027405188ae) (ReplayFast.packedGroup 6 0x133c100409580da3024003406d813e001403681692c6a0292041c133032d01b600281b500310196010915303fe03da00cc019001100d68228448803300340098018805f497c42340198002006402f4025a05a193a00cc019006a01940128191005e44d47e581a7045214d403687cd02d201f684a87112486181a036c535288e0c3c064402f80320254012c0351782019429a806d023a01b4085853500ca0064050807d027e1314002802f004901f6064833902f101b600c80350a6a01fc000812d231a568419882c72a321244247806d023e00448be830b26f901b64ab809b0a91019601a806500fa020c0d38191003201fc09c800300da250c09f80d504fe05e203ec0350106019401a853501a6042c000807c805f24b401795ca814308bc002409b89d6252c4ab854d0eae1d044b1809b129e0eec1d982a90fe21ce204dc78912b901f6233906b006e45cc8de842502ae1b3c2d281f50836026c03e80a3016210ec7ba840a81370b1c2758331112e252c4ab895f119a1534280869f0eae1c5c4b187ed12c24144399406580ca44d401a40658032019404ac53502d2064400183b504ee1c4404a8277049502564c689930ba6266a032c03500fe04b48c6806480ef047c002406581c2014e04c806926fa0b1c67c857b037e31940ec403580a6019401a95c1034e01dc0a0818d02d501de29a819100df027c4f98006806b14d403780350916270c0c680c8806b052c01a80dc80cb019400c827700fe014c04c807703220ed404d80cf289610e404a85352aed026e00c83b500de02840b5814b0e224d7a03bc09900ca16ac00c827700fe0cc4096809b019e4c54a258077088e10e41b5836506be025487080b70a6a153418989b1022a0bcc4fd409b825a0194029853500de047c4ab854d0cbe2572032c01900a603b404d80652b8206440d380ac80cb019429a8c03029600d402840ed803209dc029807f0c0610ac04c80ed03220ed44e38c8318e603cc09580cf262a08140898fc1146103ce0c8827700065272076c42b025a57044a8811f00df01bc0c0405380a60364601809e815b14d438880ad224e403c18740ad81ba02b4074409b82220502036c2770322069c55283b5129d019606a817901ba526c074405380a601940364095899a119c3a0865f29922a8c04a406d80a600640348451174e119c13b8535013603b4096854d03221ca41f4806d15b21362076c06908a22e9c13b809b025a06440f8824b076a264c4c682b30f0228c41f183010521026e23384cd0136442a029c05300fe033a029c01900a64ccc13b80e280a7114400c82770eae07dc07680f3006e118c2a480690a56051c4b4812f00a60bec2244053828e25a401b8463013201a413b807f025e112407e8a5904f603c40298171205a04344bd412f916e11740a3846300c2178c31d9213084104760c380d5006a05aa08ac50d17d22a1a086c9a104fa272a079c16702aa04a4a4d80b2812b40b434c810c80d7036c0644019814a01ac04a8019001a03cc9bf811198060352079c48b0a6a435c0c891611082205c9878c0326664dfc07440c78e121b540e84095831a001a035c06b01490206386816480d70064a5d809e809b10e42fa85f3262e103200cc019000900d608880db00420f9c01a402f81ae02542438224804b404c0394019803201fc17a80a4803305a400c809f014a009429a82152a72035c06c813f027a1f3401a4025884a00dc0978441032208c40128fa928b9009608e8535153a33ac8b04019a1ee001a006c05f00030134006802f091614d400080a501e60362000c019004a0034000862d00fe09c40d58535025609242278191024229842a493150a0a0452012c135000900660b4801901020cf4ae0819080330034035802f028600042f2808104a60fd422f862d00fe14d4245833d00320644063817903460694012826c818f075406385488287060401281cc826b527c017411584920fca017c02f013e01ac3168265000d03ce09f958525124a82017c09f005e020429a844d04a644d4a248191076a0cf407980d4805f020404f800d00d600bc03f82530c5a3e3433781e48217045408f817881a701fc2a4817312d204fc069402f82d606040d08057045e00bca2e4105889a51240958099157225f4143406b820a42140354105800204140068e8c820b0634035c06b001a0004085817f01de04147e5822914664b0c054410b801a01ac085805102b63f6cae08141067a0642085c10b233a1eec84b8005233e2f040878191076a4482085c0db001a117c02787a1089a042a040c00d014901ae006800108be43dc077825307f60202006c06b009a43dc00640a181b614d4101406b800e01ac006804d010b527c04f406b80d647cc0b4406b801a01342f2916f0eca064a006c0a1000a0214006804d01b6117c29a818d00d60d4c06e40a1810a003400080a102c206340a040a1810a0034050818d013d02862f28085000a0034000845f00c204141f792cd10263e243fd84bd098a38e494b9312810b0014226800d08be013406d853500d64c9409580d880df01440c6817e80db1334858957080d704540f5400d801a0014026806b00da0d4c60180c880db013403585350916117c0b585e500324dfc064406b8a6a08e494891c1021e300c09590d701aa27b40c887110abe4f1a026c0010011)))) (q (q (ReplayFast.packedGroup 6 0x1406c89c30a3a147c97b808e802306d4002400b942606bc04f8a1b000e4b3440c8fa729524f3c0474003814a007402f80110016000c00d8bc1001214d4ab4803100ce008ca08854902d2028403b891f013204b45288aa11eda19bc02981c908521772011cbc10a6a042c0b480a1000a01cc3d987b110ce3e9c93e855f01b25614243801f884a102a005c00300362f0400180090a6a002ca08812d0a9201dc4ab400b8012042c00280070a6a002a00dc0250023000c004802304920214002400b81b64c243d890972941000e0528011003e06440048535076a000c0058025089a02d48cf90c51f9619bc0458b43218a1134ab4803100ce15342a4818f08d24a9401c9401051e00fc28385590f19002e0c8801f0022002429a8003032203d404f844d076a048429a806708ca4b0c147866f001603fc0cf819b03fe08b403e90f0801706441da81210a6a05a4388822d2122249c4958b4d16fe04149908c830e4a13140358a2a800704840c3818b000656342f2886520be20147d381550016449c18b920302f10046052819100120ed429a801f00220014227807b03de01e42a4808b13950046004801f004e004400380db0322511c3e78887013e48c41238482802306441da81210a6a329c0c0801100a2511c06d81d32aee1f343e79095110e4434019857d00364c74a4540278322001ca2390c12599007e05281910246002411580730f62425c29a903502765aa200ec01d003e009c07a809f0d560012013c01f003a07a4003805f014a2b1401388cb02a633e4900809910760c7c073843d01c2019cadf402781b255440108133058e046464287b310ce1fa45ae824d02d208bc93e9373283e0a142af870503f60ebca368a8b03f1009607a809e803f007400f93e30009007e00e801f004703840bd401f826607a45f88007058e2b1454b824500ce007c07080d902a633e4900809901ce10f4a5b95be803f008409984c50232321444187b1022e3e9c299955f09c61c142438385017e3f7481a401d803a0644011805f014a06440f4801f082e05aa00fc1910112007a011c023235e0012011c0f5020201440ad8141204a563438880dd10ca131408d8fa709ca147c1d5401f8246008403a87b310ce07f200ec01d1fb6001200ec1e9000e064400e8a7f014a08ac35e808c803b048c441809e803715f4332948b211247f200cc465007a4f3c5ae90350d1e29649d5401588520ab2006c22d0511002e1da871106b50006006801302d20054005801d0002006497f801b013e064438880d9098a046c421401b802a007404f801b0031007600c801d04ee071a00ec019002a009402c4001802a002c000401b8262008c1218e23103a1ea48b581bd16d9000600d80150002009c0fb801f003a064200fc01f0029009e86b8191013e122c96688191f4e0c84047401b8002006c00a8025ac82006200fd5fb0031006e04f80a514220232000c001002a002e8d78018800300540008007003207a4111866122623f8421a843916ea08e400f40018036000403080250296053402b81a1019202f4245845d097e147c0a4930f0aca07b440988190bce17a47c48f8510463e9c27b84f90422297489384970caa1c3c1ca800a804b005400c81e908c600dc8bf8239042a59bc016401d8a8e4084394890e8037006400a800708c6049c0f4918f182200dc21b843922fe2b540a882610036151ca6282eb0b4e03c4b62865712520bc200dc663230a012c3294015804e01b400c801b030e009400e81e902d6008497f80d5190a1ec47d38119098a327c0ca8467084620442cf85b1140a086c0b285332c464f4c27181910e0a121c0998015232a1d2c80a93b71011009600d8187004e00640b6801d03d205740b581ff0052008483887a30f5a32140ef401d8036061c013806d003200748f7816a803b0064014802125fe035408c8c8524d61ebc3d881fb110e3e9c02380d70dae020c38281910f3e020200dc00500da009c00d801d003201fc02e80210846167c50292ff004a00ac8a987b11f4e036434e8070805703140158ee0804b197c3a080252335005600a934d248d007600d821700d9006e013801d00360014022808d03e601940638ee0808b008401480190a8a44a403480c301d2454c08c87ab0f5e1ec47c488871f4e072c0c883d9026606ec0db894f01ae04ec0224069804200a400c8065018a32143d787b1110e3e9c02381cb01ae50740c8402b82321c242998b6e803700740028069003600840158191035e08c40d98e550f621c447d387650dae10c406685331cdd00ae00e8029003201b4002802103ce321408c87af24d6221c0fd804701ae020a00dc01d004e006400d879f0cc60f8447386ad225200840c881af0e5606cc2fa84cb0f564dd443e8f891431006e013801b0031007600c81c7000a001c013806d00320074034802b032201c429981e08057006404a80a70055025600c802b026619ec34286cb033205d439181190e121b5455e406980324bfc013401d84ee19c400e4027804e05a202ec1c7003101660f4805c804f01b4065801900d207a4002802701f202cc032814c804f01a401381f301be14a406040278eae0064036806903d2001406f8027000e00a40108da501c2016406c4069811e147c25f8005012a0d040c8806d005200846d281e680b301a402c8125086e) (q (ReplayFast.packedGroup 5 0x1261358022808f09a401140458072092a021c039014901062328022807f30f4011403d96ba008a019c2d524c5009e0198027015100ee29a851f029d00e601194330001008628f84bf004100de81a8022804300845e940318086000e0018008805b54b4011402b807a008a014c0670045009e08f800e804b0a64197401da79e008a00ac01d0029007e0f48a1b00450046ac2900f1725000e0018007004600440c8800100264afc04f8bc10009000e00380231436000c0008013003b075c05240038a6a000400380230022064400e94110006121c9e184c501b10076003817d0046004c95f809f0a92000c248848f004611ac00980670062286c212906b193640ec9bb84a11ee641cc06895390dca024c0e086430c962c3c06f4011800e008c03380310006007c008919f1f9602ac0588332802300140118a1b0036007400881210006121ca2e831d004a1ec47d383b50006121c011803104be010412692930a6a4c0c06a40258006121c02081668023004400240038006007e011801f0001007600e8022803f004c95f809e8007008c01880670006467ca728fcb0392073c7bd80548007000c2af801e802b013c05081868007008c000846b002a47ac01295690062326c973906b084a554450284390816009c00181b92add000e2d28a050046286c0f4803103e64d047bb80030a061522001c0232aa200c4ab78023143607a4018806702de0e741d183a9125e4ddc3828f75100607240d8810f014a021c014800302fe14940aa402982c214940b34003845e3e0430440018002000a013cb630d5e156402d402580464b9c21b802502c62b3c04e81072816070c0579538804b008c50d81e925ce11349b081392b65008e0008062803b286c052400fa6121ec484b800e803700040098002803302e405f80972d01004611580a4801719bc06f400380c6000c00590d703224dfc008903502764a4450d94bb024214d40378141255a0352008d6410011002e00180050022551400580088023286c003400f8a6a434a005d3d50016003c00882770ce204cc033803d08ca0f0c81a8b5d0582039c14080bf2762108421183ff0c9200642244011942606bc9e780050322286c0038021035a40d409d808f00be116c28f801112fe0352008c1690bca589c0d9400f801e004409982770ce211a4048815f007203ac609826301c20baa008c13307aa09dc33881090a8e4d5c1e1400f9426002c13b867101c2019c2328a7f003228da005c011001604cc1ea801b02a64bfc00781b68037002c09983d504ee19c400d810300a2037408c803b020208fc08480490a8e04a48109353022d006e09983d50916) (ReplayFast.packedGroup 4 0x46163837e800f00f40c880090036005400f8007000a093401181af00223edc0214011803e001c00e816d01661c44010400d830a0024000801b002a0074070803f00c200f449780490c86192c02d806d008a1d5c0c48258800b0014004c01b001a002409b8b0900d1003602f80e1017600e404f400980be027c0c88185000e03848d7844d00020024a729667009a121c2478057097a004401480a902c231e40ff802f0fca216c000802b008203843f380e5001a0a0c1d7824d00ba29642108b550b224c5c2db805900ca1cf436985490f1d00be0c88711089a42540d484e7007652ac0d3402980e21c44090802f09cd0046070848f0002015c25e84870056064402780530e22048427380db0a6a210441284b7092a2d5498b920500ca012c00880508013010c2af8191235e0024003802900e31e9c0b640298052001a034c05f013d00e60348000805314d411681210e22511c30387cc804b00a4012401580720052005c039001500d60148034804728e4011406f8072038a036c03901bd005e00b802280d759dc01140699f6a008a033c039033901965d4802280c740ec0114061a762008a02fc023007203d202ed1050045016e01494be80b300a43794057805242ea02ac46b0045014e01c815c80a300e407c404f807203ba025c0390189))) (q (ReplayFast.packedGroup 2 0x1d5c005806d002e190c00a82d5006610849ee8a29094204b407d86810d160644022872b05860a42003c01b00be027c000805501c206140068007026600f4024804722a200641ff801119f20092008c0e1030a000401e80470092454400381330032123c00683ff092242e402a801d00d600d40088ac507a1) (q (ReplayFast.packedGroup 1 0xb4001803d006e093409d8015001a003c7db8026801f019c007400d809e3edc0544003800e000a005c007006200ac020801b000e002401b803d00de) (ReplayFast.packedGroup 0 0x180010026018c03440038016006c00380050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38752 : (runProg 6 (evenMask 217) (s38752,get4 s38752 0) p38752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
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
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h56 h72 h74 h82 h85 h99 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s38752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,(R (R (R Z4890 u8 8) u56 56) u72 72),Z1009,Z1009⟩,⟨Z1750,Z6164,Z1750,Z1750⟩,⟨(R (R Z2774 u38 38) u56 56),Z7107,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3868,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1223 u56 56),(R Z5148 u36 36),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u121 Z2106 121),Z6496,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2933 121),Z7389,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z656,Z4526,Z656,Z656⟩,⟨(R u91 Z1421 91),Z5462,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2414,Z6790,Z2414,Z2414⟩,⟨(R u121 Z3150 121),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z780,(R (R (R Z4795 u8 8) u56 56) u72 72),Z780,Z780⟩,⟨Z1550,(R Z5849 u56 56),Z1550,Z1550⟩,⟨Z2581,(R (R Z6966 u21 21) u85 85),Z2581,Z2581⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1033,Z5026,Z1033,Z1033⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6284,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2800,Z7136,Z2800,Z2800⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3998 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1250 u72 72),(R Z5174 u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2219 u108 108),(R Z6620 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2951 57),Z7429,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u46 Z687 46),Z4666,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1477,Z5587,Z1477,Z1477⟩,⟨(R u46 Z2437 46),Z6843,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3202,Z7648,Z3202,Z3202⟩⟩,⟨⟨Z807,(R (R Z4819 u8 8) u72 72),Z807,Z807⟩,⟨(R u91 Z1590 91),(R (R Z5978 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2627,Z6996,Z2627,Z2627⟩,Z3351⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3745,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1137,(R Z5084 u56 56),Z1137,Z1137⟩,⟨(R u101 Z1897 101),Z6340,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2837,Z7304,Z2837,Z2837⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4038 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u74 Z1345 74),Z5215,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6716,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z2998,(R Z7466 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z727,(R (R (R Z4747 u8 8) u56 56) u72 72),Z727,Z727⟩,⟨Z1508,(R Z5703 u56 56),Z1508,Z1508⟩,⟨(R u44 Z2454 44),Z6889,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3245,(R Z7746 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u82 Z910 82),(R (R Z4846 u8 8) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1628,Z6038,Z1628,Z1628⟩,⟨Z2680,Z7034,Z2680,Z2680⟩,Z3443⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3811,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1181,Z5108,Z1181,Z1181⟩,⟨(R u101 (R u99 Z1995 99) 101),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,⟨Z2892,Z7341,Z2892,Z2892⟩⟩,⟨⟨(R u74 Z593 74),Z4170,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1388 91),Z5383,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6746,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3100,(R (R Z7577 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z760,(R (R Z4766 u8 8) u72 72),Z760,Z760⟩,⟨Z1529,(R Z5776 u36 36),Z1529,Z1529⟩,⟨Z2542,Z6928,Z2542,Z2542⟩,⟨Z3271,(R Z7815 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u27 Z941 27),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1652,Z6092,Z1652,Z1652⟩,⟨Z2699,Z7072,Z2699,Z2699⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z1018 82),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6242 u21 21) u85 85),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7115,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z326,Z3881,Z326,Z326⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5153 u36 36) u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u46 (R u44 Z2118 44) 46),Z6528,(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,⟨(R u121 Z2939 121),Z7395,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z668,Z4550,Z668,Z668⟩,⟨(R u91 Z1425 91),Z5476,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2420,(R (R Z6807 u21 21) u85 85),Z2420,Z2420⟩,⟨(R u46 Z3172 46),(R (R Z7624 u21 21) u85 85),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z787,(R (R Z4800 u8 8) u72 72),Z787,Z787⟩,⟨(R u27 Z1554 27),(R Z5853 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u82 Z2585 82),(R (R Z6970 u21 21) u85 85),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z5039,Z1095,Z1095⟩,⟨Z1860,Z6301,Z1860,Z1860⟩,⟨Z2804,Z7163,Z2804,Z2804⟩⟩,⟨⟨(R u74 Z491 74),(R (R (R Z4009 u8 8) u36 36) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5178,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2229 44),(R Z6628 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2955 57),Z7434,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z700,(R Z4714 u56 56),Z700,Z700⟩,⟨(R Z1495 u85 85),Z5606,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2441 44),(R Z6860 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3208 u110 110),(R Z7663 u104 104),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z815,(R (R Z4823 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1597 91),Z5990,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2642,Z7000,Z2642,Z2642⟩,Z3359⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3750,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1141,Z5090,Z1141,Z1141⟩,⟨(R u101 (R Z1904 u97 97) 101),(R (R Z6402 u21 21) u85 85),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2845,(R (R (R Z7324 u21 21) u85 85) u104 104),Z2845,Z2845⟩⟩,⟨⟨(R u91 Z548 91),(R Z4082 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u82 Z1351 82),Z5320,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u101 Z2313 101),Z6726,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7481,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z739,(R (R Z4754 u8 8) u72 72),Z739,Z739⟩,⟨Z1512,Z5737,Z1512,Z1512⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),Z6896,(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,⟨Z3252,Z7761,Z3252,Z3252⟩⟩,⟨⟨(R u82 Z916 82),(R (R Z4851 u8 8) u72 72),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1640,(R (R Z6050 u21 21) u85 85),Z1640,Z1640⟩,⟨Z2685,Z7056,Z2685,Z2685⟩,Z3465⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3817,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1193,Z5124,Z1193,Z1193⟩,⟨(R u101 Z1999 101),(R (R Z6432 u21 21) u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2900,Z7351,Z2900,Z2900⟩⟩,⟨⟨(R u74 Z605 74),Z4182,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1392 91),(R Z5408 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6768,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R u57 Z3106 57),(R (R Z7584 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z765,(R (R Z4777 u8 8) u72 72),Z765,Z765⟩,⟨Z1534,Z5789,Z1534,Z1534⟩,⟨(R Z2563 u18 18),(R (R Z6933 u21 21) u85 85),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3280,Z7844,Z3280,Z3280⟩⟩,⟨⟨(R u91 Z967 91),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1656,Z6110,Z1656,Z1656⟩,⟨(R u37 Z2708 37),Z7079,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R (R Z4902 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u99 Z1799 99),Z6254,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2792,Z7124,Z2792,Z2792⟩⟩,⟨⟨(R Z350 u72 72),Z3888,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1234,Z5160,Z1234,Z1234⟩,⟨(R u74 Z2163 74),(R Z6540 u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2943 121),(R (R Z7413 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z673,(R (R Z4574 u36 36) u56 56),Z673,Z673⟩,⟨(R u91 Z1429 91),Z5491,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2429,(R (R Z6814 u21 21) u85 85),Z2429,Z2429⟩,⟨(R u46 Z3178 46),(R (R Z7628 u21 21) u85 85),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z796,(R (R Z4805 u8 8) u72 72),Z796,Z796⟩,⟨(R u27 Z1566 27),(R Z5870 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z6978,Z2594,Z2594⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3694,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1115,Z5072,Z1115,Z1115⟩,⟨(R u37 Z1885 37),Z6308,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2824,Z7168,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4018 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5183 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2236 44),Z6691,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2975 121),Z7442,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4726,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1500,Z5656,Z1500,Z1500⟩,⟨(R u46 (R u44 Z2446 44) 46),Z6876,(R u46 (R u44 Z2446 44) 46),(R u46 (R u44 Z2446 44) 46)⟩,⟨Z3219,Z7685,Z3219,Z3219⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4831 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1609,Z6010,Z1609,Z1609⟩,⟨Z2656,(R Z7014 u104 104),Z2656,Z2656⟩,Z3376⟩⟩,⟨⟨⟨Z176,Z3775,Z176,Z176⟩,⟨Z1156,Z5095,Z1156,Z1156⟩,⟨(R (R Z1957 u104 104) u110 110),(R (R Z6408 u21 21) u85 85),(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨Z2855,(R (R Z7330 u21 21) u85 85),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z557 91),Z4130,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),Z5366,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),Z6732,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7486,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z751,(R (R (R Z4758 u8 8) u36 36) u72 72),Z751,Z751⟩,⟨Z1516,(R Z5754 u36 36),Z1516,Z1516⟩,⟨(R u57 Z2490 57),Z6900,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3260,Z7767,Z3260,Z3260⟩⟩,⟨⟨(R u82 Z924 82),(R (R Z4857 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1644,Z6058,Z1644,Z1644⟩,⟨Z2690,Z7063,Z2690,Z2690⟩,Z3472⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3835,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1197 u85 85),Z5129,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6436 u21 21) u85 85),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2909 u104 104),Z7359,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z621,Z4286,Z621,Z621⟩,⟨(R u27 Z1396 27),Z5432,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2392,Z6775,Z2392,Z2392⟩,⟨(R u121 Z3132 121),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z771,(R (R Z4785 u8 8) u72 72),Z771,Z771⟩,⟨Z1539,Z5809,Z1539,Z1539⟩,⟨(R Z2567 u18 18),Z6941,(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3293⟩,⟨⟨(R u91 Z977 91),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6126,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2734 101),(R (R Z7096 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1029 82),(R Z5014 u36 36),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z6263 u104 104),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2796,Z7132,Z2796,Z2796⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z3982 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1242,(R Z5168 u56 56),Z1242,Z1242⟩,⟨(R Z2196 u35 35),Z6562,(R Z2196 u35 35),(R Z2196 u35 35)⟩,⟨(R u57 Z2947 57),(R (R Z7420 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u46 Z680 46),Z4614,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R Z1468 u21 21),(R Z5504 u56 56),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2433,Z6826,Z2433,Z2433⟩,⟨Z3193,(R (R Z7632 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4810 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1580 91),Z5958,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2620 u35 35),Z6987,(R Z2620 u35 35),(R Z2620 u35 35)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3727,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z1133 82),Z5079,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1892 101),Z6335,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2831 u56 56),(R (R Z7294 u21 21) u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z4026 u8 8) u72 72),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R (R Z1328 u10 10) u18 18),(R Z5188 u56 56),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6700,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2979 121),Z7451,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4737 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1504,Z5688,Z1504,Z1504⟩,⟨(R u46 Z2450 46),Z6882,(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3236,Z7728,Z3236,Z3236⟩⟩,⟨⟨(R Z828 u72 72),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1622,Z6029,Z1622,Z1622⟩,⟨(R (R Z2673 u36 36) u56 56),Z7029,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3384⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3789,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R Z1169 u21 21),Z5099,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1962 37),(R (R Z6412 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2886,(R Z7335 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u44 Z574 44),Z4154,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1383 91),(R Z5377 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 Z2341 46),(R Z6740 u104 104),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3089,(R (R Z7573 u21 21) u85 85),Z3089,Z3089⟩⟩,⟨⟨Z755,(R (R Z4762 u8 8) u72 72),Z755,Z755⟩,⟨Z1520,(R Z5771 u36 36),Z1520,Z1520⟩,⟨(R u121 Z2529 121),Z6921,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3265,(R Z7810 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨Z1648,(R Z6072 u104 104),Z1648,Z1648⟩,⟨Z2695,Z7067,Z2695,Z2695⟩,Z3527⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3858,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1202,(R Z5134 u56 56),Z1202,Z1202⟩,⟨(R u121 Z2093 121),(R (R Z6442 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2929 57),(R Z7373 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z645,(R Z4354 u56 56),Z645,Z645⟩,⟨(R u27 Z1401 27),Z5443,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2406,Z6781,Z2406,Z2406⟩,⟨(R u121 Z3142 121),(R (R Z7595 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z775,(R (R (R Z4789 u8 8) u36 36) u72 72),Z775,Z775⟩,⟨Z1546,(R Z5843 u56 56),Z1546,Z1546⟩,⟨(R u82 Z2574 82),(R (R Z6959 u21 21) u85 85),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3302⟩,⟨⟨Z985,(R (R (R Z4885 u8 8) u56 56) u72 72),Z985,Z985⟩,⟨(R (R Z1734 u36 36) u38 38),Z6131,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2753,(R (R Z7103 u21 21) u85 85),Z2753,Z2753⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1010 u18 18),(R (R Z4891 u8 8) u72 72),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1752,Z6166,Z1752,Z1752⟩,⟨(R (R Z2776 u38 38) u56 56),Z7108,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3875,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5150 u36 36),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u121 Z2109 121),Z6520,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2934 121),Z7391,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z660,(R Z4538 u56 56),Z660,Z660⟩,⟨(R u91 Z1422 91),(R Z5468 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2415,Z6791,Z2415,Z2415⟩,⟨Z3155,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3155,Z3155⟩⟩,⟨⟨Z781,(R (R Z4796 u8 8) u72 72),Z781,Z781⟩,⟨Z1551,Z5850,Z1551,Z1551⟩,⟨(R u82 Z2582 82),(R (R Z6967 u21 21) u85 85),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3307⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1034,Z5029,Z1034,Z1034⟩,⟨(R u99 Z1847 99),(R (R Z6298 u21 21) u85 85),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2801,(R Z7149 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z3999 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1251 u72 72),Z5175,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2224 44),(R Z6625 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2952 57),Z7430,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u46 Z691 46),Z4670,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1483,Z5591,Z1483,Z1483⟩,⟨(R u46 Z2438 46),Z6844,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨(R Z3205 u110 110),Z7649,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z809,(R (R Z4820 u8 8) u72 72),Z809,Z809⟩,⟨(R u91 Z1591 91),(R (R Z5980 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u99 Z2630 99),Z6997,(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3352⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,⟨(R u82 Z1138 82),Z5085,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1901 101),Z6344,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2839,(R (R Z7320 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4042 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5221,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z6718 u21 21) u85 85),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7467 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z728,(R (R Z4751 u8 8) u72 72),Z728,Z728⟩,⟨Z1509,(R Z5734 u56 56),Z1509,Z1509⟩,⟨Z2455,Z6890,Z2455,Z2455⟩,⟨Z3246,(R Z7747 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u82 Z911 82),(R (R Z4847 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1629,Z6040,Z1629,Z1629⟩,⟨Z2681,Z7035,Z2681,Z2681⟩,Z3446⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3813,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1182,Z5109,Z1182,Z1182⟩,⟨(R u101 (R u99 Z1996 99) 101),(R (R Z6429 u21 21) u85 85),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨Z2894,Z7343,Z2894,Z2894⟩⟩,⟨⟨Z596,(R Z4174 u56 56),Z596,Z596⟩,⟨(R u91 Z1389 91),Z5390,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6747,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R Z3101 u108 108),(R (R Z7578 u21 21) u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z761,(R (R Z4767 u8 8) u72 72),Z761,Z761⟩,⟨Z1530,(R Z5780 u36 36),Z1530,Z1530⟩,⟨Z2552,Z6929,Z2552,Z2552⟩,⟨Z3274,(R Z7816 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u27 Z945 27),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1653,Z6096,Z1653,Z1653⟩,⟨Z2700,(R Z7074 u104 104),Z2700,Z2700⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1019 82),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6244 u21 21) u85 85),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2784,Z7116,Z2784,Z2784⟩⟩,⟨⟨(R Z347 u72 72),Z3882,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1229,(R Z5154 u36 36),Z1229,Z1229⟩,⟨(R u46 (R u44 Z2128 44) 46),(R Z6537 u104 104),(R u46 (R u44 Z2128 44) 46),(R u46 (R u44 Z2128 44) 46)⟩,⟨(R u121 Z2940 121),Z7396,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z669,(R Z4554 u36 36),Z669,Z669⟩,⟨(R u91 Z1426 91),Z5481,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2421,(R (R Z6808 u21 21) u85 85),Z2421,Z2421⟩,⟨Z3173,(R (R Z7625 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨Z789,(R (R Z4801 u8 8) u72 72),Z789,Z789⟩,⟨(R u27 Z1558 27),(R Z5857 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u82 Z2586 82),Z6972,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3311⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1109,(R Z5052 u56 56),Z1109,Z1109⟩,⟨(R (R Z1870 u104 104) u108 108),Z6304,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2805,Z7164,Z2805,Z2805⟩⟩,⟨⟨(R u74 Z492 74),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5179 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2230 44),Z6676,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2956 57),Z7439,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4715 u56 56),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1496,(R Z5634 u56 56),Z1496,Z1496⟩,⟨(R u44 Z2442 44),(R Z6861 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3209 u110 110),(R Z7664 u104 104),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z816,(R (R Z4826 u8 8) u72 72),Z816,Z816⟩,⟨(R u91 Z1598 91),(R Z5997 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2647,(R Z7011 u104 104),Z2647,Z2647⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3752,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1145 u85 85),Z5091,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1937 101),(R (R Z6405 u21 21) u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2850,(R (R Z7327 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z550 91),Z4093,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z5333,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u101 Z2316 101),Z6728,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7482,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z742,(R (R Z4755 u8 8) u72 72),Z742,Z742⟩,⟨Z1513,(R Z5747 u56 56),Z1513,Z1513⟩,⟨(R (R Z2485 u104 104) u110 110),Z6897,(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,⟨Z3257,Z7762,Z3257,Z3257⟩⟩,⟨⟨(R u82 Z918 82),(R (R Z4852 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1641,(R (R Z6051 u21 21) u85 85),Z1641,Z1641⟩,⟨Z2686,Z7057,Z2686,Z2686⟩,Z3469⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,⟨Z1194,Z5125,Z1194,Z1194⟩,⟨(R u101 Z2000 101),(R (R Z6433 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2903,(R Z7354 u104 104),Z2903,Z2903⟩⟩,⟨⟨Z608,Z4242,Z608,Z608⟩,⟨(R u91 Z1393 91),(R Z5412 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,Z6769,Z2382,Z2382⟩,⟨(R u57 Z3112 57),(R (R Z7585 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z766,(R (R Z4781 u8 8) u72 72),Z766,Z766⟩,⟨Z1535,Z5793,Z1535,Z1535⟩,⟨(R Z2564 u18 18),Z6934,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3283,Z7846,Z3283,Z3283⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4874 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1657,Z6112,Z1657,Z1657⟩,⟨(R u37 Z2712 37),Z7080,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1026 82),(R (R Z4903 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u99 Z1800 99),Z6256,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2793,Z7125,Z2793,Z2793⟩⟩,⟨⟨Z352,Z3890,Z352,Z352⟩,⟨Z1236,Z5162,Z1236,Z1236⟩,⟨(R (R Z2164 u108 108) u110 110),Z6550,(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,⟨(R u121 Z2944 121),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z674,(R Z4578 u36 36),Z674,Z674⟩,⟨(R u91 Z1430 91),Z5492,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2430,(R (R Z6815 u21 21) u85 85),Z2430,Z2430⟩,⟨Z3180,(R (R Z7629 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4806 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1570 27),(R Z5871 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2615 u35 35),Z6979,(R Z2615 u35 35),(R Z2615 u35 35)⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1117 u18 18) u21 21),Z5073,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6317 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2827 u56 56),Z7170,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4021 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5184,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2239 44),Z6692,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2976 121),(R Z7445 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4730,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1501,Z5661,Z1501,Z1501⟩,⟨(R u46 (R u44 Z2447 44) 46),Z6877,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,⟨Z3232,Z7693,Z3232,Z3232⟩⟩,⟨⟨(R Z825 u72 72),(R (R (R Z4834 u8 8) u56 56) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1614,Z6018,Z1614,Z1614⟩,⟨Z2662,(R Z7015 u104 104),Z2662,Z2662⟩,Z3378⟩⟩,⟨⟨⟨Z187,Z3776,Z187,Z187⟩,⟨Z1158,Z5096,Z1158,Z1158⟩,⟨Z1958,(R (R Z6409 u21 21) u85 85),Z1958,Z1958⟩,⟨Z2856,(R (R Z7331 u21 21) u85 85),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z558 91),Z4142,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),(R Z5373 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2325 u110 110),Z6733,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3052,(R (R Z7567 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z752,(R (R Z4759 u8 8) u72 72),Z752,Z752⟩,⟨Z1517,(R Z5761 u36 36),Z1517,Z1517⟩,⟨(R u121 Z2516 121),Z6917,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3262,Z7768,Z3262,Z3262⟩⟩,⟨⟨(R u82 Z927 82),(R (R Z4858 u8 8) u72 72),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1645,Z6060,Z1645,Z1645⟩,⟨Z2691,Z7064,Z2691,Z2691⟩,Z3475⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3837,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1198 u85 85),Z5131,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6438 u21 21) u85 85),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2910 u104 104),Z7360,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z640,(R Z4299 u56 56),Z640,Z640⟩,⟨(R u27 Z1398 27),(R Z5433 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2401,Z6776,Z2401,Z2401⟩,⟨(R u121 Z3136 121),(R (R Z7592 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z772,(R (R Z4786 u8 8) u72 72),Z772,Z772⟩,⟨Z1540,(R Z5819 u56 56),Z1540,Z1540⟩,⟨Z2570,Z6943,Z2570,Z2570⟩,Z3294⟩,⟨⟨(R u91 Z979 91),(R (R Z4882 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6128,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2738 101),(R (R Z7097 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z1030 82),(R Z5018 u36 36),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z6264 u104 104),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2797,Z7133,Z2797,Z2797⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z3986 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1245,Z5169,Z1245,Z1245⟩,⟨(R u99 Z2207 99),Z6566,(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u57 Z2948 57),(R (R Z7421 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u46 Z681 46),(R Z4658 u56 56),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R Z1469 u21 21),(R Z5505 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2434,Z6829,Z2434,Z2434⟩,⟨Z3195,Z7638,Z3195,Z3195⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4811 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1584 91),Z5960,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2621,Z6988,Z2621,Z2621⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3729,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1134 82),Z5081,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1893 101),Z6336,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2833,Z7296,Z2833,Z2833⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R (R (R Z4033 u8 8) u56 56) u72 72),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R Z1330 u10 10),(R Z5189 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6704,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2980 121),(R Z7463 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z724,(R (R Z4740 u8 8) u72 72),Z724,Z724⟩,⟨Z1505,(R Z5689 u56 56),Z1505,Z1505⟩,⟨(R u46 Z2451 46),Z6885,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨Z3237,(R Z7743 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4842 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1623,Z6030,Z1623,Z1623⟩,⟨Z2674,Z7030,Z2674,Z2674⟩,Z3386⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3794,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1170 u21 21),Z5100,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1972 37),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2887,Z7338,Z2887,Z2887⟩⟩,⟨⟨(R u44 Z583 44),Z4158,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1384 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 Z2342 46),Z6743,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3093,(R (R Z7574 u21 21) u85 85),Z3093,Z3093⟩⟩,⟨⟨Z757,(R (R Z4763 u8 8) u72 72),Z757,Z757⟩,⟨Z1524,(R Z5772 u36 36),Z1524,Z1524⟩,⟨(R u121 Z2532 121),Z6922,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3267,(R Z7811 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨Z1649,Z6082,Z1649,Z1649⟩,⟨Z2696,(R (R Z7069 u21 21) u85 85),Z2696,Z2696⟩,Z3530⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3859,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1203,Z5135,Z1203,Z1203⟩,⟨(R u121 Z2096 121),Z6454,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2930 121),(R Z7374 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z647,Z4362,Z647,Z647⟩,⟨(R u27 Z1402 27),Z5452,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2407,Z6782,Z2407,Z2407⟩,⟨(R u121 Z3143 121),(R (R Z7596 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z776,(R (R Z4792 u8 8) u72 72),Z776,Z776⟩,⟨Z1547,Z5845,Z1547,Z1547⟩,⟨(R u82 Z2577 82),(R (R Z6960 u21 21) u85 85),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3303⟩,⟨⟨Z989,(R (R Z4886 u8 8) u72 72),Z989,Z989⟩,⟨(R (R Z1735 u36 36) u38 38),Z6156,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2758,(R (R Z7104 u21 21) u85 85),Z2758,Z2758⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3602,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1011 u18 18),(R (R Z4893 u8 8) u72 72),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1755,Z6168,Z1755,Z1755⟩,⟨(R (R Z2777 u38 38) u56 56),Z7113,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3879,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5151 u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2112 u97 97),Z6526,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2935 121),Z7392,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z665,Z4542,Z665,Z665⟩,⟨(R u91 Z1423 91),(R (R Z5469 u36 36) u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2417,Z6792,Z2417,Z2417⟩,⟨Z3158,(R (R (R Z7611 u21 21) u85 85) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z783,(R (R Z4797 u8 8) u72 72),Z783,Z783⟩,⟨Z1552,Z5851,Z1552,Z1552⟩,⟨(R u82 Z2583 82),(R (R Z6968 u21 21) u85 85),(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1035,Z5033,Z1035,Z1035⟩,⟨(R u99 Z1848 99),(R (R Z6299 u21 21) u85 85),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2802,(R Z7150 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4002 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1252 u72 72),Z5176,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2226 44),(R Z6626 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2953 57),Z7431,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z698 74),(R Z4710 u56 56),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1489,Z5596,Z1489,Z1489⟩,⟨(R u46 Z2439 46),(R Z6858 u104 104),(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3206,Z7650,Z3206,Z3206⟩⟩,⟨⟨Z810,(R (R Z4821 u8 8) u72 72),Z810,Z810⟩,⟨(R u91 Z1592 91),Z5986,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u99 Z2632 99),Z6998,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3353⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3747,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u82 Z1139 82),Z5086,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1902 101),Z6345,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2840,(R (R Z7321 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4046 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u82 Z1348 82),(R (R Z5273 u36 36) u56 56),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6720,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7479,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z729,(R (R Z4752 u8 8) u72 72),Z729,Z729⟩,⟨Z1510,Z5735,Z1510,Z1510⟩,⟨Z2471,Z6891,Z2471,Z2471⟩,⟨Z3247,Z7759,Z3247,Z3247⟩⟩,⟨⟨(R u82 Z913 82),(R (R Z4848 u8 8) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1631,Z6044,Z1631,Z1631⟩,⟨Z2682,Z7036,Z2682,Z2682⟩,Z3449⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3814,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1183,Z5115,Z1183,Z1183⟩,⟨(R u101 (R u99 Z1997 99) 101),(R (R Z6430 u21 21) u85 85),(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨Z2896,Z7349,Z2896,Z2896⟩⟩,⟨⟨(R u74 Z602 74),(R Z4175 u56 56),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1390 91),(R Z5399 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6764,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R Z3102 u108 108),(R (R (R Z7580 u21 21) u85 85) u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z763,(R (R Z4775 u8 8) u72 72),Z763,Z763⟩,⟨Z1531,(R (R Z5783 u36 36) u56 56),Z1531,Z1531⟩,⟨Z2553,Z6930,Z2553,Z2553⟩,⟨Z3276,(R Z7817 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R u27 Z954 27),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1654,Z6100,Z1654,Z1654⟩,⟨(R u37 Z2703 37),Z7077,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3616,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1021,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1021,Z1021⟩,⟨(R (R Z1763 u66 66) u97 97),Z6250,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2790,Z7118,Z2790,Z2790⟩⟩,⟨⟨(R Z348 u72 72),Z3883,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1231,(R Z5155 u36 36),Z1231,Z1231⟩,⟨(R u46 (R u44 Z2129 44) 46),(R Z6538 u104 104),(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,⟨(R u121 Z2941 121),(R (R Z7411 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z670,(R Z4561 u36 36),Z670,Z670⟩,⟨(R u91 Z1427 91),Z5487,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2424,(R (R (R Z6810 u21 21) u85 85) u104 104),Z2424,Z2424⟩,⟨(R u46 Z3174 46),(R (R Z7626 u21 21) u85 85),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z790,(R (R Z4802 u8 8) u72 72),Z790,Z790⟩,⟨(R u27 Z1559 27),(R Z5863 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2587 82),(R Z6974 u104 104),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3312⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1110,Z5065,Z1110,Z1110⟩,⟨(R u37 Z1879 37),Z6305,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2806,Z7165,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z495 74),(R (R (R Z4011 u8 8) u36 36) u72 72),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5180,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2233 44),Z6680,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2973 121),Z7440,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4718 u56 56),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1498 u85 85),Z5636,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2443,(R Z6862 u104 104),Z2443,Z2443⟩,⟨(R Z3210 u110 110),Z7679,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z819,(R (R Z4827 u8 8) u72 72),Z819,Z819⟩,⟨Z1603,(R Z5998 u104 104),Z1603,Z1603⟩,⟨Z2649,(R Z7012 u104 104),Z2649,Z2649⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3756,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1148,(R Z5092 u36 36),Z1148,Z1148⟩,⟨(R u101 Z1938 101),(R (R Z6406 u21 21) u85 85),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2853,(R (R Z7328 u21 21) u85 85),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z554 91),Z4095,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),(R Z5353 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),Z6729,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7483,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z744,(R (R Z4756 u8 8) u72 72),Z744,Z744⟩,⟨Z1514,(R Z5748 u56 56),Z1514,Z1514⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),Z6898,(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,⟨Z3258,Z7764,Z3258,Z3258⟩⟩,⟨⟨(R u82 Z920 82),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1642,(R (R Z6052 u21 21) u85 85),Z1642,Z1642⟩,⟨Z2687,Z7058,Z2687,Z2687⟩,Z3470⟩⟩,⟨⟨⟨Z264,Z3824,Z264,Z264⟩,⟨(R Z1195 u85 85),Z5127,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6434 u21 21) u85 85),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2906 u104 104),Z7357,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z616 u108 108),Z4246,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1394,Z5424,Z1394,Z1394⟩,⟨Z2388,(R Z6771 u104 104),Z2388,Z2388⟩,⟨(R u57 Z3118 57),(R (R Z7586 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z768,(R (R Z4783 u8 8) u72 72),Z768,Z768⟩,⟨Z1536,Z5799,Z1536,Z1536⟩,⟨(R Z2565 u18 18),Z6935,(R Z2565 u18 18),(R Z2565 u18 18)⟩,(R Z3290 u56 56)⟩,⟨⟨(R u91 Z971 91),(R (R Z4875 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1658,(R (R Z6118 u21 21) u85 85),Z1658,Z1658⟩,⟨(R u101 Z2729 101),Z7081,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1027 82),(R Z4917 u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u99 Z1801 99),(R Z6261 u104 104),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2794,Z7126,Z2794,Z2794⟩⟩,⟨⟨Z406,(R (R Z3974 u8 8) u72 72),Z406,Z406⟩,⟨Z1238,Z5163,Z1238,Z1238⟩,⟨Z2170,Z6552,Z2170,Z2170⟩,⟨(R u121 Z2945 121),(R (R Z7418 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u46 Z675 46),(R Z4582 u36 36),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1446,Z5493,Z1446,Z1446⟩,⟨Z2431,(R (R Z6816 u21 21) u85 85),Z2431,Z2431⟩,⟨Z3186,(R (R Z7630 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4807 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1571 27),(R (R Z5902 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2616,Z6980,Z2616,Z2616⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1119 u21 21),Z5076,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u101 Z1889 101),(R Z6319 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2829 u56 56),Z7171,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4022 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5185,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2242 44),Z6695,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2977 121),Z7448,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z711,(R (R Z4733 u8 8) u72 72),Z711,Z711⟩,⟨Z1502,(R Z5667 u36 36),Z1502,Z1502⟩,⟨(R u46 (R u44 Z2448 44) 46),Z6878,(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,⟨Z3233,Z7694,Z3233,Z3233⟩⟩,⟨⟨Z826,(R (R Z4836 u8 8) u72 72),Z826,Z826⟩,⟨Z1620,Z6020,Z1620,Z1620⟩,⟨(R (R Z2670 u36 36) u56 56),Z7027,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3784,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1167,Z5097,Z1167,Z1167⟩,⟨(R u37 Z1960 37),(R (R Z6410 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2857,Z7332,Z2857,Z2857⟩⟩,⟨⟨Z560,Z4146,Z560,Z560⟩,⟨(R u91 Z1381 91),(R Z5375 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2336 46),(R (R Z6735 u21 21) u85 85),(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R u44 Z3069 44),(R (R Z7568 u21 21) u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z753,(R (R Z4760 u8 8) u72 72),Z753,Z753⟩,⟨Z1518,(R Z5765 u36 36),Z1518,Z1518⟩,⟨(R u121 Z2523 121),(R (R Z6919 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3263,(R Z7808 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨Z1646,Z6062,Z1646,Z1646⟩,⟨Z2692,Z7065,Z2692,Z2692⟩,Z3508⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3841,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1200 u85 85),Z5132,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z6440 u21 21) u85 85),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R Z2911 u104 104),Z7361,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z643,Z4322,Z643,Z643⟩,⟨(R u27 Z1399 27),Z5436,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2403,Z6778,Z2403,Z2403⟩,⟨(R u121 Z3137 121),(R (R Z7593 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z773,(R (R Z4787 u8 8) u72 72),Z773,Z773⟩,⟨Z1541,Z5820,Z1541,Z1541⟩,⟨(R u82 Z2571 82),Z6944,(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3297⟩,⟨⟨(R u91 Z980 91),(R (R Z4883 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,Z6129,Z1712,Z1712⟩,⟨(R u101 Z2740 101),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1031 82),Z5021,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6280,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2798,Z7134,Z2798,Z2798⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z3990 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1248 u72 72),Z5171,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u99 Z2211 99),(R Z6616 u104 104),(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u57 Z2949 57),(R (R Z7422 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z685,(R Z4659 u56 56),Z685,Z685⟩,⟨Z1470,Z5535,Z1470,Z1470⟩,⟨Z2435,Z6835,Z2435,Z2435⟩,⟨Z3197,(R Z7644 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z804,(R (R Z4813 u8 8) u72 72),Z804,Z804⟩,⟨(R u91 Z1585 91),Z5966,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u99 Z2623 99),Z6990,(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3339⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3742,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1135,Z5082,Z1135,Z1135⟩,⟨(R u101 Z1895 101),Z6337,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2834,(R Z7299 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R (R Z4034 u8 8) u56 56) u72 72),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R (R Z1331 u10 10) u18 18),Z5190,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2276,Z6713,Z2276,Z2276⟩,⟨(R u121 Z2981 121),(R Z7464 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z725,(R (R (R Z4741 u8 8) u36 36) u72 72),Z725,Z725⟩,⟨Z1506,Z5691,Z1506,Z1506⟩,⟨(R u44 Z2452 44),Z6886,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3239,(R Z7744 u104 104),Z3239,Z3239⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z4843 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1624,Z6031,Z1624,Z1624⟩,⟨Z2676,Z7032,Z2676,Z2676⟩,Z3390⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z3799,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R Z1174 u21 21),Z5101,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1973 37),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2889,Z7339,Z2889,Z2889⟩⟩,⟨⟨(R u44 Z585 44),Z4162,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1385 91),(R Z5379 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 Z2345 46),Z6744,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3096,(R (R Z7575 u21 21) u85 85),Z3096,Z3096⟩⟩,⟨⟨Z758,(R (R (R Z4764 u8 8) u56 56) u72 72),Z758,Z758⟩,⟨Z1527,(R Z5774 u36 36),Z1527,Z1527⟩,⟨(R Z2537 u97 97),(R Z6924 u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3268,(R Z7812 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1650,Z6084,Z1650,Z1650⟩,⟨Z2697,Z7070,Z2697,Z2697⟩,Z3536⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3861,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1206,Z5136,Z1206,Z1206⟩,⟨(R u121 Z2100 121),(R Z6464 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2931 121),(R Z7375 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z648,Z4462,Z648,Z648⟩,⟨(R u27 Z1403 27),(R Z5454 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2409,Z6788,Z2409,Z2409⟩,⟨(R u121 Z3144 121),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z777,(R (R Z4793 u8 8) u72 72),Z777,Z777⟩,⟨Z1548,(R Z5847 u56 56),Z1548,Z1548⟩,⟨Z2579,(R (R Z6961 u21 21) u85 85),Z2579,Z2579⟩,Z3304⟩,⟨⟨Z999,(R (R Z4887 u8 8) u72 72),Z999,Z999⟩,⟨(R Z1737 u38 38),Z6158,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2760,(R (R Z7105 u21 21) u85 85),Z2760,Z2760⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1016 82),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6241 u21 21) u85 85),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R Z2778 u38 38),Z7114,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3880,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5152 u36 36),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2117,Z6527,Z2117,Z2117⟩,⟨(R u121 Z2937 121),Z7393,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z666,Z4546,Z666,Z666⟩,⟨(R u91 Z1424 91),(R Z5471 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,(R (R Z6806 u21 21) u85 85),Z2418,Z2418⟩,⟨(R u46 Z3166 46),(R (R Z7623 u21 21) u85 85),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z784,(R (R Z4798 u8 8) u72 72),Z784,Z784⟩,⟨Z1553,Z5852,Z1553,Z1553⟩,⟨Z2584,(R (R Z6969 u21 21) u85 85),Z2584,Z2584⟩,Z3309⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,⟨Z1040,(R Z5038 u56 56),Z1040,Z1040⟩,⟨(R u99 Z1854 99),(R (R Z6300 u21 21) u85 85),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2803,(R Z7151 u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4006 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R Z1253 u72 72),Z5177,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2227 44),(R Z6627 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2954 57),Z7432,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z699,(R Z4713 u56 56),Z699,Z699⟩,⟨(R Z1494 u85 85),Z5601,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2440 44),(R Z6859 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R Z3207 u110 110),(R Z7662 u104 104),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z813,(R (R (R Z4822 u8 8) u56 56) u72 72),Z813,Z813⟩,⟨(R u91 Z1596 91),Z5988,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u99 Z2639 99),Z6999,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3355⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3749,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u82 Z1140 82),Z5089,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z1903 101),(R (R Z6401 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2841,(R (R Z7322 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z546 91),Z4050,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z5317 u36 36),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u37 Z2291 37),(R Z6723 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7480,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z733,(R (R Z4753 u8 8) u72 72),Z733,Z733⟩,⟨Z1511,Z5736,Z1511,Z1511⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),(R Z6893 u104 104),(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,⟨Z3251,Z7760,Z3251,Z3251⟩⟩,⟨⟨(R u82 Z914 82),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1635,(R (R Z6049 u21 21) u85 85),Z1635,Z1635⟩,⟨Z2684,(R (R Z7055 u21 21) u85 85),Z2684,Z2684⟩,Z3460⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3816,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1184,Z5116,Z1184,Z1184⟩,⟨(R u101 Z1998 101),(R (R Z6431 u21 21) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2898,Z7350,Z2898,Z2898⟩⟩,⟨⟨(R u74 Z603 74),Z4178,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1391 91),(R Z5404 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z6766 u21 21) u85 85),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R Z3103 u108 108),(R (R Z7583 u21 21) u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z764,(R (R Z4776 u8 8) u72 72),Z764,Z764⟩,⟨Z1533,(R Z5786 u36 36),Z1533,Z1533⟩,⟨Z2562,Z6931,Z2562,Z2562⟩,⟨Z3277,Z7843,Z3277,Z3277⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4869 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1655,Z6106,Z1655,Z1655⟩,⟨(R u37 Z2706 37),Z7078,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1022,(R (R Z4901 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u99 Z1797 99),Z6252,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2791,Z7123,Z2791,Z2791⟩⟩,⟨⟨(R Z349 u72 72),Z3886,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1232,Z5159,Z1232,Z1232⟩,⟨(R u74 Z2152 74),(R Z6539 u104 104),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2942 121),(R (R Z7412 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z671,(R Z4563 u36 36),Z671,Z671⟩,⟨(R u91 Z1428 91),(R Z5490 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2427,(R (R Z6813 u21 21) u85 85),Z2427,Z2427⟩,⟨(R u46 Z3175 46),(R (R Z7627 u21 21) u85 85),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z793,(R (R (R Z4803 u8 8) u36 36) u72 72),Z793,Z793⟩,⟨(R u27 Z1560 27),(R Z5869 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2588,Z6977,Z2588,Z2588⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3692,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1111,Z5066,Z1111,Z1111⟩,⟨(R u37 Z1880 37),Z6307,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2821,Z7167,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4014 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5181,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2235 44),Z6689,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2974 121),Z7441,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z705,Z4722,Z705,Z705⟩,⟨(R Z1499 u85 85),(R Z5648 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2444,Z6875,Z2444,Z2444⟩,⟨Z3211,Z7680,Z3211,Z3211⟩⟩,⟨⟨Z822,(R (R (R Z4828 u8 8) u36 36) u72 72),Z822,Z822⟩,⟨Z1606,(R Z5999 u104 104),Z1606,Z1606⟩,⟨Z2651,(R Z7013 u104 104),Z2651,Z2651⟩,Z3375⟩⟩,⟨⟨⟨Z175,Z3763,Z175,Z175⟩,⟨Z1154,Z5093,Z1154,Z1154⟩,⟨(R u101 Z1941 101),(R (R Z6407 u21 21) u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2854,(R (R Z7329 u21 21) u85 85),Z2854,Z2854⟩⟩,⟨⟨(R u91 Z555 91),Z4126,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),Z5361,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),Z6730,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7484,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z747,(R (R Z4757 u8 8) u72 72),Z747,Z747⟩,⟨Z1515,(R Z5749 u56 56),Z1515,Z1515⟩,⟨Z2488,Z6899,Z2488,Z2488⟩,⟨Z3259,Z7766,Z3259,Z3259⟩⟩,⟨⟨(R u82 Z922 82),(R (R Z4856 u8 8) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1643,Z6056,Z1643,Z1643⟩,⟨Z2688,(R Z7060 u104 104),Z2688,Z2688⟩,Z3471⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3830,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1196 u85 85),(R Z5128 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6435 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2908 u104 104),Z7358,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z618,Z4250,Z618,Z618⟩,⟨(R u27 Z1395 27),Z5431,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,Z6774,Z2389,Z2389⟩,⟨(R u57 Z3123 57),(R (R Z7587 u21 21) u85 85),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z770,(R (R Z4784 u8 8) u72 72),Z770,Z770⟩,⟨Z1537,(R Z5807 u56 56),Z1537,Z1537⟩,⟨(R Z2566 u18 18),(R Z6938 u104 104),(R Z2566 u18 18),(R Z2566 u18 18)⟩,Z3291⟩,⟨⟨(R u91 Z973 91),(R (R Z4876 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6120 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2732 101),(R (R Z7095 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z1028 82),(R Z5013 u36 36),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u99 Z1811 99),(R Z6262 u104 104),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2795,(R Z7129 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z3978 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1240,Z5165,Z1240,Z1240⟩,⟨(R u44 Z2171 44),Z6554,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2946,(R (R Z7419 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z679,Z4594,Z679,Z679⟩,⟨Z1447,(R Z5503 u56 56),Z1447,Z1447⟩,⟨Z2432,(R Z6821 u104 104),Z2432,Z2432⟩,⟨Z3188,(R (R Z7631 u21 21) u85 85),Z3188,Z3188⟩⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4809 u8 8) u56 56) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1572 27),Z5956,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2618 u35 35),Z6982,(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3322⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3726,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u82 Z1132 82),(R Z5078 u36 36),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1891 101),Z6333,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2830 u56 56),Z7172,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R (R Z4023 u8 8) u72 72),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5187 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6696,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2978 121),Z7450,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4736 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1503,(R (R Z5668 u36 36) u56 56),Z1503,Z1503⟩,⟨(R u46 Z2449 46),Z6879,(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3234,Z7695,Z3234,Z3234⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4838 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1621,Z6028,Z1621,Z1621⟩,⟨(R (R Z2672 u36 36) u56 56),Z7028,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3786,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1168,(R Z5098 u56 56),Z1168,Z1168⟩,⟨(R u37 Z1961 37),(R (R Z6411 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2858,Z7333,Z2858,Z2858⟩⟩,⟨⟨Z565,(R Z4150 u36 36),Z565,Z565⟩,⟨(R u91 Z1382 91),(R Z5376 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 Z2339 46),Z6737,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3074,(R (R (R Z7570 u21 21) u85 85) u104 104),Z3074,Z3074⟩⟩,⟨⟨Z754,(R (R Z4761 u8 8) u72 72),Z754,Z754⟩,⟨Z1519,(R (R Z5770 u36 36) u56 56),Z1519,Z1519⟩,⟨(R u121 Z2525 121),Z6920,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3264,(R Z7809 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨Z1647,(R Z6070 u104 104),Z1647,Z1647⟩,⟨Z2693,Z7066,Z2693,Z2693⟩,Z3512⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z3854,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1201,Z5133,Z1201,Z1201⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6441 u21 21) u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2916 57),(R Z7372 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z644,Z4342,Z644,Z644⟩,⟨(R u27 Z1400 27),Z5441,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2404,(R (R Z6780 u21 21) u85 85),Z2404,Z2404⟩,⟨(R u121 Z3138 121),(R (R Z7594 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z774,(R (R Z4788 u8 8) u72 72),Z774,Z774⟩,⟨Z1542,(R Z5839 u56 56),Z1542,Z1542⟩,⟨Z2573,Z6945,Z2573,Z2573⟩,Z3299⟩,⟨⟨(R u91 Z982 91),(R (R Z4884 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6130,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2748 u85 85),(R (R Z7102 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3661,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1032,Z5022,Z1032,Z1032⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6282,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2799,Z7135,Z2799,Z2799⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3994 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1249,Z5173,Z1249,Z1249⟩,⟨(R u99 Z2214 99),(R Z6618 u104 104),(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u57 Z2950 57),(R Z7426 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u46 Z686 46),Z4662,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1476,(R Z5581 u56 56),Z1476,Z1476⟩,⟨(R u46 (R u44 Z2436 44) 46),(R Z6840 u104 104),(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,⟨Z3199,Z7647,Z3199,Z3199⟩⟩,⟨⟨Z806,(R (R (R Z4816 u8 8) u36 36) u72 72),Z806,Z806⟩,⟨(R u91 Z1586 91),Z5968,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u99 Z2626 99),(R Z6993 u104 104),(R u99 Z2626 99),(R u99 Z2626 99)⟩,Z3341⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3743,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1136,Z5083,Z1136,Z1136⟩,⟨(R u101 Z1896 101),Z6339,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2836,Z7303,Z2836,Z2836⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u82 Z1344 82),Z5214,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6715,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u121 Z2982 121),(R Z7465 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z726,(R (R Z4744 u8 8) u72 72),Z726,Z726⟩,⟨Z1507,Z5700,Z1507,Z1507⟩,⟨(R u44 Z2453 44),(R (R Z6888 u21 21) u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3240,(R Z7745 u104 104),Z3240,Z3240⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1626,Z6032,Z1626,Z1626⟩,⟨Z2677,Z7033,Z2677,Z2677⟩,Z3441⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3810,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1180,(R Z5105 u36 36),Z1180,Z1180⟩,⟨(R u37 Z1974 37),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2890,Z7340,Z2890,Z2890⟩⟩,⟨⟨(R u74 Z592 74),Z4163,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1387 91),Z5382,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 Z2348 46),Z6745,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R Z3099 u108 108),(R (R Z7576 u21 21) u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z759,(R (R Z4765 u8 8) u72 72),Z759,Z759⟩,⟨Z1528,(R (R Z5775 u36 36) u56 56),Z1528,Z1528⟩,⟨Z2541,Z6927,Z2541,Z2541⟩,⟨Z3270,(R Z7813 u104 104),Z3270,Z3270⟩⟩,⟨⟨Z936,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z936,Z936⟩,⟨Z1651,Z6088,Z1651,Z1651⟩,⟨Z2698,Z7071,Z2698,Z2698⟩,Z3539⟩⟩,⟨⟨⟨Z300,Z3866,Z300,Z300⟩,⟨Z1212,Z5146,Z1212,Z1212⟩,⟨(R u121 Z2102 121),Z6484,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2932 121),(R Z7376 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z654,Z4506,Z654,Z654⟩,⟨(R u27 Z1404 27),Z5457,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2412,Z6789,Z2412,Z2412⟩,⟨(R u121 Z3149 121),(R (R (R Z7608 u21 21) u85 85) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z778,(R (R Z4794 u8 8) u72 72),Z778,Z778⟩,⟨Z1549,(R Z5848 u56 56),Z1549,Z1549⟩,⟨(R u82 Z2580 82),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3305⟩,⟨⟨Z1008,(R (R Z4888 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1749,Z6162,Z1749,Z1749⟩,⟨Z2762,(R (R Z7106 u21 21) u85 85),Z2762,Z2762⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38752 ok38752)
