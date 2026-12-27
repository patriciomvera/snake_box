import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s22027 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 130304812884109) (lf 9150666019036560490540) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832803989) (lf 129757136912476) (lf 14832803989) (lf 14832803989)) (lf 16443547829)) (node (node (lf 11745222791) (lf 1144021519279570988) (lf 11745222791) (lf 11745222791)) (node (lf 1515687) (lf 103363488743436) (lf 1515687) (lf 1515687)) (lf 9224371956933029675162) (lf 1153061709118554334)) (node (node (lf 103914386186389) (lf 126458871177318) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905971869) (lf 108864805060676) (lf 139100905971869) (lf 139100905971869)) (lf 134705543946405) (lf 3326235)) (node (node (lf 8412526037914533249156) (lf 123156980531246) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 129751902421006) (lf 1630279) (lf 1630279)) (lf 13503584177088541573222) (lf 3342673))) (node (node (node (lf 1138823) (lf 94568469520428) (lf 1138823) (lf 1138823)) (node (lf 131403519221903) (lf 9150611980239078457396) (lf 131403519221903) (lf 131403519221903)) (lf 14967038103) (lf 8523833451)) (node (node (lf 1220629) (lf 1026927929504596020) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 122055320911886) (lf 8120639513) (lf 8120639513)) (lf 1135030266232471708) (lf 141304359002353)) (node (node (lf 2080563215) (lf 1117019164512288870) (lf 2080563215) (lf 2080563215)) (node (lf 12953575611) (lf 140752253354076) (lf 12953575611) (lf 12953575611)) (lf 127008761233574) (lf 3309867)) (node (node (lf 26940786663461) (lf 1144016570403504186) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490503876) (lf 96767358402586) (lf 13490503876) (lf 13490503876)) (lf 1974385) (lf 3293533))) (node (node (node (lf 4630683653) (lf 139651064234110) (lf 4630683653) (lf 4630683653)) (node (lf 11216124835161333661736) (lf 9150666030031676768320) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 16711950549) (lf 70926889361469)) (node (node (lf 7822230220957683957892) (lf 1026927930309902400) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 104466222637210) (lf 140747421515796) (lf 104466222637210) (lf 104466222637210)) (lf 8265145767599913156766) (lf 141303956119745)) (node (node (lf 4362330137) (lf 837756402578964510) (lf 4362330137) (lf 4362330137)) (node (lf 8657575985) (lf 7231862344203410636812) (lf 8657575985) (lf 8657575985)) (lf 68726792478765) (lf 3506487)) (node (node (lf 1342130966965370924) (lf 136354475507832) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 16040845519) (lf 8191237171017337569328) (lf 16040845519) (lf 16040845519)) (lf 1153054011731837104) (lf 3342701))) (node (node (node (lf 13355901063) (lf 1026927928699289640) (lf 13355901063) (lf 13355901063)) (node (lf 8855301943827497320616) (lf 9372026971011221946454) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 8255152219) (lf 139104664527037)) (node (node (lf 12416393365) (lf 1144024269602144328) (lf 12416393365) (lf 12416393365)) (node (lf 11658630518499585720364) (lf 122056797306916) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 15772442787) (lf 3260685)) (node (node (lf 88253503491431971867082756) (lf 783720903631814700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 581699) (lf 120955675049996) (lf 581699) (lf 581699)) (lf 139104396091565) (lf 3293509)) (node (node (lf 59926672416805) (lf 9372026940224896368670) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 129754989428796) (lf 1744981) (lf 1744981)) (lf 8121131093) (lf 3408249)))) (node (node (node (node (lf 155655) (lf 878294296514854936) (lf 155655) (lf 155655)) (node (lf 3288719399) (lf 8855301942174068244526) (lf 3288719399) (lf 3288719399)) (node (lf 134705007206597) (lf 130857722298476) (lf 134705007206597) (lf 134705007206597)) (lf 1693423836756607032)) (node (node (lf 11879440525) (lf 954870335063883822) (lf 11879440525) (lf 11879440525)) (node (lf 1368215) (lf 1146892) (lf 1368215) (lf 1368215)) (lf 191321265094740) (lf 1148555359906676926)) (node (node (lf 121508719730843) (lf 136354475368568) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808193998979228) (lf 129755526299716) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1099004218327990436) (lf 3326241)) (node (node (lf 3154452519) (lf 1144009973333737518) (lf 3154452519) (lf 3154452519)) (node (lf 12027664485213765386246) (lf 8707601874500905631764) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 132507192090855) (lf 3490133))) (node (node (node (lf 1204363) (lf 107215269888064) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715618958) (lf 9298023806540972556346) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 999917328870719638) (lf 16980599003)) (node (node (lf 10182981059645083369476) (lf 1144021519816441908) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711622837) (lf 140747018862606) (lf 16711622837) (lf 16711622837)) (lf 69825364418591) (lf 141304358969537)) (node (node (lf 52228882915343) (lf 1135039060579942512) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 140752387571806) (lf 12819325103) (lf 12819325103)) (lf 7449976939) (lf 3309873)) (node (node (lf 1333096279248805926) (lf 963880281889751112) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 181426532859970) (lf 120956614574106) (lf 181426532859970) (lf 181426532859970)) (lf 8657969263) (lf 3318163))) (node (node (node (lf 13221601413) (lf 954870333990141982) (lf 13221601413) (lf 13221601413)) (node (lf 11879702697) (lf 9372062987713613070400) (lf 11879702697) (lf 11879702697)) (lf 16711950537) (lf 114852565098911132447113276)) (node (node (lf 5838725143) (lf 1116999922857476160) (lf 5838725143) (lf 5838725143)) (node (lf 137451705688218) (lf 107762474844186) (lf 137451705688218) (lf 137451705688218)) (lf 9371950412022486253726) (lf 9482770506746634698944)) (node (node (lf 1335331) (lf 1144001177240715294) (lf 1335331) (lf 1335331)) (node (lf 141300197744817) (lf 96766418878476) (lf 141300197744817) (lf 141300197744817)) (lf 68726792429613) (lf 3473723)) (node (node (lf 3288703013) (lf 1135032460892930148) (lf 3288703013) (lf 3288703013)) (node (lf 2752584) (lf 108863462883376) (lf 2752584) (lf 2752584)) (lf 1007715) (lf 3309935))) (node (node (node (lf 1269899) (lf 1135014319756378152) (lf 1269899) (lf 1269899)) (node (lf 11363716799950966136852) (lf 1135043460572610680) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 6376087579) (lf 9445872513900345000124)) (node (node (lf 1270064574955216914) (lf 1035944475614822484) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 139101174472891) (lf 107763951239216) (lf 139101174472891) (lf 139101174472891)) (lf 59930162520101) (lf 3211535)) (node (node (lf 125905424130211) (lf 900814493943660588) (lf 125905424130211) (lf 125905424130211)) (node (lf 1859779) (lf 129751768203276) (lf 1859779) (lf 1859779)) (lf 1135039063399415980) (lf 3227975)) (node (node (lf 59927477723173) (lf 7084360466799689891884) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544200348022960848916) (lf 8781641078763290329156) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 8389566517) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 123158389784600) (lf 548883) (lf 548883)) (node (lf 26941189316623) (lf 7084387492795500675124) (lf 26941189316623) (lf 26941189316623)) (lf 9003002017000365523092) (lf 16712114361)) (node (node (lf 1441934) (lf 1080971124630487086) (lf 1441934) (lf 1441934)) (node (lf 3825639465) (lf 81373390077966) (lf 3825639465) (lf 3825639465)) (lf 123709890977949) (lf 70927023841345)) (node (node (lf 121508719730829) (lf 139653010251902) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592287) (lf 1622086) (lf 4362592287) (lf 4362592287)) (lf 61029808365639) (lf 3326245)) (node (node (lf 15503532199) (lf 864793393506025530) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489772093634) (lf 8191237155624174780436) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 140203773485287) (lf 3424599))) (node (node (node (lf 1597587) (lf 116561320050772) (lf 1597587) (lf 1597587)) (node (lf 62125695688745) (lf 9372026955618059157562) (lf 62125695688745) (lf 62125695688745)) (lf 14430150809) (lf 17114816699)) (node (node (lf 117108525703317) (lf 1116999922454822970) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416524441) (lf 103364025614356) (lf 12416524441) (lf 12416524441)) (lf 1576329145188270110) (lf 141304224751857)) (node (node (lf 122608365592731) (lf 1144052856904466556) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325167) (lf 130857722298476) (lf 17114325167) (lf 17114325167)) (lf 16040960235) (lf 3424565)) (node (node (lf 96768366002340) (lf 1117002669220626504) (lf 96768366002340) (lf 96768366002340)) (node (lf 1794243) (lf 129752707727386) (lf 1794243) (lf 1794243)) (lf 8657969201) (lf 3457381))) (node (node (node (lf 1105927) (lf 1116999920575774750) (lf 1105927) (lf 1105927)) (node (lf 11879686313) (lf 1144037464077221960) (lf 11879686313) (lf 11879686313)) (lf 1117015867253227720) (lf 139105067180221)) (node (node (lf 14429642899) (lf 963880284506996808) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 1261594) (lf 68723839311931) (lf 68723839311931)) (lf 17248821469) (lf 3252619)) (node (node (lf 15235063971) (lf 900812294920405032) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305118384) (lf 103363488743436) (lf 869299194305118384) (lf 869299194305118384)) (lf 13429788191944845590572) (lf 3350935)) (node (node (lf 4094009381) (lf 1135039057962696816) (lf 4094009381) (lf 4094009381)) (node (lf 5839167571) (lf 8781650074967428808752) (lf 5839167571) (lf 5839167571)) (lf 2007251) (lf 3359091))) (node (node (node (lf 17985536013) (lf 878307491996762156) (lf 17985536013) (lf 17985536013)) (node (lf 134702322458773) (lf 9372063014101892137072) (lf 134702322458773) (lf 134702322458773)) (lf 14832853203) (lf 2089087)) (node (node (lf 120407194837147) (lf 1144030866671910996) (lf 120407194837147) (lf 120407194837147)) (node (lf 139100906021037) (lf 129754184122416) (lf 139100906021037) (lf 139100906021037)) (lf 59930162274341) (lf 3195157)) (node (node (lf 125905692598437) (lf 1026915283510263852) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940559313576148996) (lf 84671925010446) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 69826572574827) (lf 3260747)) (node (node (lf 97318390243469) (lf 1008908582655574060) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832804051) (lf 130855037943876) (lf 14832804051) (lf 14832804051)) (lf 16980582645) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 1135014318682636312) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122137102) (lf 9298023803242437673012) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1540282755446259734) (lf 8523849851)) (node (node (lf 10403094675) (lf 878307492533633076) (lf 10403094675) (lf 10403094675)) (node (lf 4362543129) (lf 103363622961166) (lf 4362543129) (lf 4362543129)) (lf 1135030266232520916) (lf 70926889590897)) (node (node (lf 990895282651824268) (lf 1117018065000661092) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8523341883) (lf 122060555403356) (lf 8523341883) (lf 8523341883)) (lf 131407143526599) (lf 3457321)) (node (node (lf 15503581351) (lf 1026922980091658298) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 129752305074196) (lf 1646665) (lf 1646665)) (lf 8855513644349823500462) (lf 3178845))) (node (node (node (lf 1409392645) (lf 131954482839664) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446957) (lf 1080987068757049408) (lf 62126769446957) (lf 62126769446957)) (lf 16711868617) (lf 2072701)) (node (node (lf 6641530511650192507012) (lf 954870336271843392) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1531963) (lf 122055723565076) (lf 1531963) (lf 1531963)) (lf 140202699612375) (lf 141304224686273)) (node (node (lf 999886538786652302) (lf 1080987066072694808) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575929) (lf 78074720927756) (lf 4362575929) (lf 4362575929)) (lf 16846282987) (lf 3359031)) (node (node (lf 7181033517) (lf 1135023664799907924) (lf 7181033517) (lf 7181033517)) (node (lf 1053962173398139018) (lf 8781641061171104284708) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 141303419363505) (lf 3178861))) (node (node (node (lf 4764917767) (lf 878307491728326696) (lf 4764917767) (lf 4764917767)) (node (lf 12953460905) (lf 1080987070099226708) (lf 12953460905) (lf 12953460905)) (lf 1117015867118911640) (lf 141304224653533)) (node (node (lf 1253401) (lf 1080973874818842696) (lf 1253401) (lf 1253401)) (node (lf 35738221977645) (lf 96768029491236) (lf 35738221977645) (lf 35738221977645)) (lf 15504023779) (lf 3383707)) (node (node (lf 29140078370853) (lf 1080956280015552552) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231119024) (lf 107761535320076) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 130307900350637) (lf 3178821)) (node (node (lf 7315365933) (lf 1144052854287220860) (lf 7315365933) (lf 7315365933)) (node (lf 14698602707) (lf 107764756545596) (lf 14698602707) (lf 14698602707)) (lf 137455329886418) (lf 3506547))) (node (node (node (lf 148436083138566) (lf 1026927928967725100) (lf 148436083138566) (lf 148436083138566)) (node (lf 1098979476296204436) (lf 81373255860236) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 16846151899) (lf 14093884496544365527102)) (node (node (lf 8043618172539944263818) (lf 1117010368419266646) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557073053) (lf 120958896275516) (lf 106115557073053) (lf 106115557073053)) (lf 125909316706469) (lf 3162395)) (node (node (lf 125906229436549) (lf 1135001674567352364) (lf 125906229436549) (lf 125906229436549)) (node (lf 954873085387358340) (lf 107761669537806) (lf 954873085387358340) (lf 954873085387358340)) (lf 69826572574767) (lf 3211601)) (node (node (lf 130304007577741) (lf 9298023798844391161900) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330785941) (lf 8781650087062056714310) (lf 121510330785941) (lf 121510330785941)) (lf 16980549861) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 155653) (lf 155653)) (node (lf 846773498580074636) (lf 9298239971626505338924) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443416773) (lf 130856648556636) (lf 16443416773) (lf 16443416773)) (lf 16443416757)) (node (node (lf 11745353871) (lf 878300895061114926) (lf 11745353871) (lf 11745353871)) (node (lf 1515671) (lf 108861046964236) (lf 1515671) (lf 1515671)) (lf 1810525) (lf 1153061709118554302)) (node (node (lf 121506572230805) (lf 131956428857456) (lf 121506572230805) (lf 121506572230805)) (node (lf 9298023808194401697964) (lf 120959433146436) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1099008066820260036) (lf 3178785)) (node (node (lf 8412526040113556504708) (lf 1080959578550435886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 130851414065166) (lf 56630687899719) (lf 56630687899719)) (lf 13503521126143666995246) (lf 3375445))) (node (node (node (lf 1204359) (lf 107213927710764) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 9371972909123995729972) (lf 131403384938639) (lf 131403384938639)) (lf 14430036119) (lf 8523833403)) (node (node (lf 46732801122323) (lf 1080971125033140276) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953526453) (lf 1163278) (lf 12953526453) (lf 12953526453)) (lf 1826911) (lf 141304359002337)) (node (node (lf 6375596047) (lf 1135033563021803622) (lf 6375596047) (lf 6375596047)) (node (lf 12953575599) (lf 1818718) (lf 12953575599) (lf 12953575599)) (lf 130857387475110) (lf 3326251)) (node (node (lf 31339370061861) (lf 123158188490816) (lf 31339370061861) (lf 31339370061861)) (node (lf 745539) (lf 8191237158922709663770) (lf 745539) (lf 745539)) (lf 70926084202605) (lf 3342685))) (node (node (node (lf 4630814725) (lf 878294296917508126) (lf 4630814725) (lf 4630814725)) (node (lf 106114751783085) (lf 9298239982621621616704) (lf 106114751783085) (lf 106114751783085)) (lf 15101239449) (lf 68726792364093)) (node (node (lf 7822230220957885309060) (lf 1035935129564659776) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 137451705696443) (lf 90170288537626) (lf 137451705696443) (lf 137451705696443)) (lf 9371954918371161194654) (lf 141303419248833)) (node (node (lf 19327598616) (lf 900806797362266142) (lf 19327598616) (lf 19327598616)) (node (lf 96718788228421268288241712) (lf 90169349013516) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 68727060930661) (lf 3522871)) (node (node (lf 1342130966965354530) (lf 138553498763388) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14966972559) (lf 107763951239216) (lf 14966972559) (lf 14966972559)) (lf 140753663541424) (lf 3162479))) (node (node (node (lf 13356032135) (lf 1035935127954047016) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 1117024664016584816) (lf 1482805) (lf 1482805)) (lf 6241869851) (lf 139104664395965)) (node (node (lf 101165338640532) (lf 963886881576763476) (lf 101165338640532) (lf 101165338640532)) (node (lf 11658900734477227950124) (lf 1343524) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 8634112179769926238370) (lf 3293453)) (node (node (lf 88255274378863047984037892) (lf 810742501396086828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 8781641047976964751372) (lf 1614019) (lf 1614019)) (lf 139104127590573) (lf 3342661)) (node (node (lf 59927477755949) (lf 9371846801737359360040) (lf 59927477755949) (lf 59927477755949)) (node (lf 51132995624981) (lf 140750105870396) (lf 51132995624981) (lf 51132995624981)) (lf 8121131061) (lf 3424633)))) (node (node (node (node (lf 286727) (lf 878307490654584856) (lf 286727) (lf 286727)) (node (lf 4228259887) (lf 9371846805035894243374) (lf 4228259887) (lf 4228259887)) (lf 121510330671253) (lf 206716307144760)) (node (node (lf 1163404) (lf 123158389964846) (lf 1163404) (lf 1163404)) (node (lf 104465954029718) (lf 129751768203276) (lf 104465954029718) (lf 104465954029718)) (lf 191323345494106) (lf 2105473)) (node (node (lf 103914386137229) (lf 136354475827320) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 130855037943876) (lf 1564735) (lf 1564735)) (lf 9003074083391570215076) (lf 3195173)) (node (node (lf 6912548903) (lf 837768497206870068) (lf 6912548903) (lf 6912548903)) (node (lf 12027736542807803314182) (lf 8191147083631627206676) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 140203907735783) (lf 3539285))) (node (node (node (lf 1335435) (lf 109961632899144) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 9371846811632964010042) (lf 1450033) (lf 1450033)) (lf 15101255893) (lf 16980598971)) (node (node (lf 99516071190675) (lf 878307492936286266) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526441) (lf 84672327663636) (lf 12953526441) (lf 12953526441)) (lf 1576329145188302934) (lf 141304358904033)) (node (node (lf 87421577519247) (lf 1144046259834699888) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325087) (lf 1933420) (lf 12819325087) (lf 12819325087)) (lf 8255283307) (lf 3326257)) (node (node (lf 97318121824421) (lf 123158725361736) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695939) (lf 8781641055673546145818) (lf 1695939) (lf 1695939)) (lf 7584210993) (lf 3342687))) (node (node (node (lf 11074183301) (lf 123158389833758) (lf 11074183301) (lf 11074183301)) (node (lf 12953460911) (lf 9372081002112122585152) (lf 12953460911) (lf 12953460911)) (lf 15101141145) (lf 141304224768237)) (node (node (lf 10671562903) (lf 1135014321366990912) (lf 10671562903) (lf 10671562903)) (node (lf 1548349) (lf 108861986488346) (lf 1548349) (lf 1548349)) (lf 15101321437) (lf 9482770504547611443392)) (node (node (lf 303139) (lf 774711505353801768) (lf 303139) (lf 303139)) (node (lf 106115557171377) (lf 8781442889593360089100) (lf 106115557171377) (lf 106115557171377)) (lf 13429788193594314408036) (lf 3522875)) (node (node (lf 4094042157) (lf 1117019161895043174) (lf 4094042157) (lf 4094042157)) (node (lf 22549495880) (lf 8191345257408394657840) (lf 22549495880) (lf 22549495880)) (lf 1666398940121808978) (lf 3342703))) (node (node (node (lf 1155085) (lf 1144021519011135528) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 1144050659827368056) (lf 101716973625493) (lf 101716973625493)) (lf 6107586587) (lf 9445872513899808129212)) (node (node (lf 1270064576834289691) (lf 1080980471888609364) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 103916399665325) (lf 108863462883376) (lf 103916399665325) (lf 103916399665325)) (lf 55531981545509) (lf 3260687)) (node (node (lf 99517413499043) (lf 954857689472204844) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 130851279847436) (lf 1613893) (lf 1613893)) (lf 1135037413930598572) (lf 3490121)) (node (node (lf 59926403915789) (lf 1008905284120641580) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509879316) (lf 122058944790596) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 7852564565) (lf 3539321)))) (node (node (node (node (lf 548899) (lf 1026927927625547800) (lf 548899) (lf 548899)) (node (lf 61026184060943) (lf 9297996781644673400884) (lf 61026184060943) (lf 61026184060943)) (lf 1761367) (lf 17249018041)) (node (node (lf 1441932) (lf 1116999921649516590) (lf 1441932) (lf 1441932)) (node (lf 3825639449) (lf 84671925010446) (lf 3825639449) (lf 3825639449)) (lf 123709890928797) (lf 70927023808625)) (node (node (lf 846763051944411276) (lf 139653010710654) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523358271) (lf 129755660517446) (lf 8523358271) (lf 8523358271)) (lf 1612349146651181126) (lf 3375401)) (node (node (lf 11745419427) (lf 900822190525055034) (lf 11745419427) (lf 11745419427)) (node (lf 7896134315035445444742) (lf 107762072190996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 140203773452463) (lf 3473751))) (node (node (node (lf 1597603) (lf 15033983132) (lf 1597603) (lf 1597603)) (node (lf 62126769446959) (lf 8855337980866691924032) (lf 62126769446959) (lf 62126769446959)) (lf 15101255881) (lf 16846250171)) (node (node (lf 99516071190661) (lf 1135014320964337722) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622825) (lf 107762072190996) (lf 16711622825) (lf 16711622825)) (lf 140202833862871) (lf 141304224751841)) (node (node (lf 122606218043535) (lf 123155772538904) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325151) (lf 140753327095916) (lf 17114325151) (lf 17114325151)) (lf 15906726115) (lf 3473717)) (node (node (lf 101166882300070) (lf 1144024266984898632) (lf 101166882300070) (lf 101166882300070)) (node (lf 1925315) (lf 130852219371546) (lf 1925315) (lf 1925315)) (lf 13577380161132323242032) (lf 3359079))) (node (node (node (lf 1543626759) (lf 1144021518340046878) (lf 1543626759) (lf 1543626759)) (node (lf 12953460909) (lf 9371972920119112007752) (lf 12953460909) (lf 12953460909)) (lf 1008923978503880856) (lf 139105067049149)) (node (node (lf 10671546503) (lf 123158725681224) (lf 10671546503) (lf 10671546503)) (node (lf 33539064504365) (lf 129752707727386) (lf 33539064504365) (lf 33539064504365)) (lf 140752589668572) (lf 3293443)) (node (node (lf 15235080355) (lf 954855490448949288) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595545776) (lf 8781496932788888633356) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 13429788193594314358828) (lf 3440961)) (node (node (lf 3020201997) (lf 1144046257217454192) (lf 3020201997) (lf 3020201997)) (node (lf 6107603027) (lf 129754184122416) (lf 6107603027) (lf 6107603027)) (lf 2056419) (lf 3391859))) (node (node (node (lf 11611119757) (lf 900827139401121836) (lf 11611119757) (lf 11611119757)) (node (lf 846777897163456660) (lf 9372081028500401651824) (lf 846777897163456660) (lf 846777897163456660)) (lf 16846135515) (lf 70927023726687)) (node (node (lf 102815008776339) (lf 123159665205334) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557138605) (lf 130853695766576) (lf 106115557138605) (lf 106115557138605)) (lf 13134604257418382426148) (lf 3277077)) (node (node (lf 125906229469349) (lf 1035922482765021228) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940565910645915652) (lf 8191147080333092323342) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 62129856929839) (lf 3293515)) (node (node (lf 130304007577765) (lf 9297996777246626889772) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916741) (lf 8781713136357328388164) (lf 14295916741) (lf 14295916741)) (lf 16712114405) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 1144021517937393688) (lf 1204357) (lf 1204357)) (node (lf 97318524477583) (lf 9371846808334429126708) (lf 97318524477583) (lf 97318524477583)) (lf 14967038163) (lf 8389615723)) (node (node (lf 14161191059) (lf 900827139937992756) (lf 14161191059) (lf 14161191059)) (node (lf 8120705081) (lf 107761669537806) (lf 8120705081) (lf 8120705081)) (lf 1008927827197329564) (lf 70926889590849)) (node (node (lf 1302559) (lf 1135032463510175844) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 1802332) (lf 4228243487) (lf 4228243487)) (lf 131407143297191) (lf 3522857)) (node (node (lf 15503515783) (lf 1080966175620202554) (lf 15503515783) (lf 15503515783)) (node (lf 4899528773) (lf 130851816718356) (lf 4899528773) (lf 4899528773)) (lf 9372026984762365821102) (lf 3195229))) (node (node (node (lf 2483134469) (lf 136349911965816) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446953) (lf 1117015865776078912) (lf 62126769446953) (lf 62126769446953)) (lf 14430052505) (lf 68727732019293)) (node (node (lf 7822122132367603810436) (lf 963877535526600768) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094124059) (lf 1212436) (lf 4094124059) (lf 4094124059)) (lf 140202699612319) (lf 141304224555201)) (node (node (lf 999903581552459926) (lf 9372026936926361485336) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575921) (lf 8781289767206029213708) (lf 4362575921) (lf 4362575921)) (lf 1126030764565946594) (lf 3408183)) (node (node (lf 7181131821) (lf 123159664885846) (lf 7181131821) (lf 7181131821)) (node (lf 14966972615) (lf 129753378816036) (lf 14966972615) (lf 14966972615)) (lf 141303419347121) (lf 3195245))) (node (node (node (lf 10134610055) (lf 900827139132686376) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607913) (lf 9298239993616737894484) (lf 132504104607913) (lf 132504104607913)) (lf 1794139) (lf 141304224653501)) (node (node (lf 3825410069) (lf 1117002671837872200) (lf 3825410069) (lf 3825410069)) (node (lf 68723839311925) (lf 103365099356196) (lf 68723839311925) (lf 68723839311925)) (lf 15772459235) (lf 3178765)) (node (node (lf 55528357437477) (lf 1116985077034582056) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620096901296) (lf 8707745985290935238668) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 139104127639725) (lf 3195205)) (node (node (lf 7315234829) (lf 6641602572536254922782) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 8781541995173441486908) (lf 14430134419) (lf 14430134419)) (lf 2007157) (lf 3539315))) (node (node (node (lf 148437156880390) (lf 1080971124496269356) (lf 148437156880390) (lf 148437156880390)) (node (lf 1098981675319459988) (lf 84671790792716) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 14967070875) (lf 141304358887647)) (node (node (lf 8043618171440365453450) (lf 1135024766928781398) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472877) (lf 122058407919676) (lf 139101174472877) (lf 139101174472877)) (lf 134706081079493) (lf 3195163)) (node (node (lf 6641602578041397330052) (lf 1144008873822109740) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 120955809267726) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 69826438324327) (lf 3244369)) (node (node (lf 103915460010125) (lf 8855392013067104190508) (lf 103915460010125) (lf 103915460010125)) (node (lf 117112149942421) (lf 129755660517446) (lf 117112149942421) (lf 117112149942421)) (lf 16980549845) (lf 3539325))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 286725) (lf 286725)) (node (lf 1062952877965025420) (lf 9372026947921477763116) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14295802005) (lf 129757271130206) (lf 14295802005) (lf 14295802005)) (lf 2039929)) (node (node (lf 13892837519) (lf 878307492130979886) (lf 13892837519) (lf 13892837519)) (node (lf 1564839) (lf 120955675049996) (lf 1564839) (lf 1564839)) (lf 68725718605909) (lf 1153061709118423230)) (node (node (lf 103914386186381) (lf 131956428636227) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401632412) (lf 122058944790596) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1099008066820260004) (lf 3211553)) (node (node (lf 8412526040113757855876) (lf 1116988375569465390) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 47833655336967) (lf 140747018862606) (lf 47833655336967) (lf 47833655336967)) (lf 13503584177088541573166) (lf 3391829))) (node (node (node (lf 1335431) (lf 95667981738030) (lf 1335431) (lf 1335431)) (node (lf 131404458745999) (lf 9372026952319524274228) (lf 131404458745999) (lf 131404458745999)) (lf 122609976631495) (lf 17114833147)) (node (node (lf 46732801155093) (lf 1116999922052169780) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 129751902421006) (lf 12416622761) (lf 12416622761)) (lf 69825364451415) (lf 141304359002305)) (node (node (lf 6375858207) (lf 1144040762276560998) (lf 6375858207) (lf 6375858207)) (node (lf 12953575583) (lf 129757271130206) (lf 12953575583) (lf 12953575583)) (lf 1071983720075411622) (lf 3457327)) (node (node (lf 10920724719606218145828) (lf 1080969474155085888) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 876611) (lf 107762474844186) (lf 876611) (lf 876611)) (lf 7584211053) (lf 3162463))) (node (node (node (lf 10000375941) (lf 878307491057238046) (lf 10000375941) (lf 10000375941)) (node (lf 11879702701) (lf 9372026958916594040896) (lf 11879702701) (lf 11879702701)) (lf 16711852233) (lf 114852675792889672658419804)) (node (node (lf 2080579607) (lf 1080969471201927232) (lf 2080579607) (lf 2080579607)) (node (lf 1126004373065261210) (lf 96767358402586) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 9371954918371161129118) (lf 9482770506747171700928)) (node (node (lf 19327877150) (lf 123155906789406) (lf 19327877150) (lf 19327877150)) (node (lf 106115691421873) (lf 7231916387398939181068) (lf 106115691421873) (lf 106115691421873)) (lf 62129722662957) (lf 3359035)) (node (node (lf 1342130966965370914) (lf 139653010391166) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 16040714383) (lf 8707746005082144538672) (lf 16040714383) (lf 16040714383)) (lf 140753663525040) (lf 3211631))) (node (node (node (lf 1155211) (lf 1080971124227833896) (lf 1155211) (lf 1155211)) (node (lf 33538661720085) (lf 1135039062526099568) (lf 33538661720085) (lf 33538661720085)) (lf 6376087635) (lf 139104127525053)) (node (node (lf 1269787) (lf 123159530987604) (lf 1269787) (lf 1269787)) (node (lf 106115557187765) (lf 129753378816036) (lf 106115557187765) (lf 106115557187765)) (lf 1876069) (lf 3326221)) (node (node (lf 88255274414894044026257412) (lf 837764099160358956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 122055186694156) (lf 1630403) (lf 1630403)) (lf 1135039063399416036) (lf 3162439)) (node (node (lf 59926672416781) (lf 1080987067146436648) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995510293) (lf 8191345268403510935620) (lf 51132995510293) (lf 51132995510293)) (lf 8389566565) (lf 3449251)))) (node (node (node (node (lf 548871) (lf 900827138058944536) (lf 548871) (lf 548871)) (node (lf 3288719375) (lf 1080987067549089838) (lf 3288719375) (lf 3288719375)) (lf 134705007206549) (lf 206716776947768)) (node (node (lf 11812323468) (lf 1026927929101942830) (lf 11812323468) (lf 11812323468)) (node (lf 1515577) (lf 130851279847436) (lf 1515577) (lf 1515577)) (lf 1567320846287716436) (lf 70927023841401)) (node (node (lf 121506572181645) (lf 138553498624124) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592315) (lf 120959567364166) (lf 4362592315) (lf 4362592315)) (lf 1099008066820014244) (lf 3227941)) (node (node (lf 6912598055) (lf 864790094971142196) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 96766955749396) (lf 127008023060679) (lf 127008023060679)) (lf 132507192058031) (lf 3359063))) (node (node (node (lf 1597579) (lf 109964250284104) (lf 1597579) (lf 1597579)) (node (lf 26941189365801) (lf 1035951072080609338) (lf 26941189365801) (lf 26941189365801)) (lf 14430150857) (lf 17114816747)) (node (node (lf 99516339626131) (lf 900827140340645946) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526425) (lf 90169885884436) (lf 12953526425) (lf 12953526425)) (lf 1576312102422495262) (lf 141304358904001)) (node (node (lf 105014032031887) (lf 1135043458626453624) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 1949806) (lf 17114325179) (lf 17114325179)) (lf 893035) (lf 3375413)) (node (node (lf 101716705222821) (lf 1026930676673052744) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794255) (lf 122056126218266) (lf 1794255) (lf 1794255)) (lf 8657969261) (lf 3514795))) (node (node (node (lf 13221666949) (lf 1026927928028200990) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607919) (lf 9371900862525073948744) (lf 132504104607919) (lf 132504104607919)) (lf 16711950489) (lf 141304224768221)) (node (node (lf 14429659287) (lf 1144021520621748288) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026805) (lf 120956614574106) (lf 35738222026805) (lf 35738222026805)) (lf 141302345490653) (lf 9482761497348356702400)) (node (node (lf 319523) (lf 783718704608559144) (lf 319523) (lf 319523)) (node (lf 141300197728433) (lf 7231970430594467725324) (lf 141300197728433) (lf 141300197728433)) (lf 13429734148749317144620) (lf 3178813)) (node (node (lf 3288702989) (lf 1135033560404557926) (lf 3288702989) (lf 3288702989)) (node (lf 2752624) (lf 120958090969136) (lf 2752624) (lf 2752624)) (lf 2056437) (lf 3457393))) (node (node (node (lf 17985282052) (lf 878297596391964716) (lf 17985282052) (lf 17985282052)) (node (lf 134702591025301) (lf 1144052858850623612) (lf 134702591025301) (lf 134702591025301)) (lf 8255135771) (lf 9335178535360133824700)) (node (node (lf 1270064576834265106) (lf 1117009268907638868) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 103916399665309) (lf 120958090969136) (lf 103916399665309) (lf 103916399665309)) (lf 64328745918533) (lf 3293455)) (node (node (lf 125906229436579) (lf 963864888726962220) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042054213) (lf 140746884644876) (lf 55531042054213) (lf 55531042054213)) (lf 1135039063399366828) (lf 3162443)) (node (node (lf 59927477723149) (lf 9297969755648862617644) (lf 59927477723149) (lf 59927477723149)) (node (lf 12544308434414017740820) (lf 8781650085962545086532) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 7852564533) (lf 3187075)))) (node (node (node (node (lf 9518817198302440767492) (lf 1080971123154092056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7449468943) (lf 8412580087702768582708) (lf 7449468943) (lf 7449468943)) (lf 1540282755446358038) (lf 140754200461496)) (node (node (lf 1812111379) (lf 1135014320159031342) (lf 1812111379) (lf 1812111379)) (node (lf 8120639541) (lf 90169483231246) (lf 8120639541) (lf 8120639541)) (lf 139103322218653) (lf 70927023808577)) (node (node (lf 990895282651873428) (lf 1035953271707844708) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228341807) (lf 130855172161606) (lf 4228341807) (lf 4228341807)) (lf 1612349146651181094) (lf 3408169)) (node (node (lf 15503515811) (lf 954865386053599290) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 120956211920916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9372026984762366017742) (lf 3490135))) (node (node (node (lf 7158066364012550996100) (lf 125357413072996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416605737) (lf 9371846814931498893376) (lf 35737416605737) (lf 35737416605737)) (lf 16711950551) (lf 16846119099)) (node (node (lf 117110136316053) (lf 1144021520219095098) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622809) (lf 108861583835156) (lf 16711622809) (lf 16711622809)) (lf 123710025097375) (lf 141304224751809)) (node (node (lf 122608365592719) (lf 9150395792063801491480) (lf 122608365592719) (lf 122608365592719)) (node (lf 1581121) (lf 140753461313646) (lf 1581121) (lf 1581121)) (lf 16846266603) (lf 3506485)) (node (node (lf 101166882300068) (lf 123159530668116) (lf 101166882300068) (lf 101166882300068)) (node (lf 1925339) (lf 7305757420083579682852) (lf 1925339) (lf 1925339)) (lf 141303419363565) (lf 3408231))) (node (node (node (lf 2617368583) (lf 878297596123529256) (lf 2617368583) (lf 2617368583)) (node (lf 132504104607917) (lf 9371981927318366765128) (lf 132504104607917) (lf 132504104607917)) (lf 1117015867253227672) (lf 141304224719085)) (node (node (lf 14429708439) (lf 1026930679290298440) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860085) (lf 130852219371546) (lf 68723570860085) (lf 68723570860085)) (lf 6913040483) (lf 3318163)) (node (node (lf 124255955353763) (lf 123156577878056) (lf 124255955353763) (lf 124255955353763)) (node (lf 1153027620231151800) (lf 7305793435686459179020) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104396091627) (lf 3522881)) (node (node (lf 7315234853) (lf 1135043456009207928) (lf 7315234853) (lf 7315234853)) (node (lf 6107619411) (lf 130853695766576) (lf 6107619411) (lf 6107619411)) (lf 2056403) (lf 3424627))) (node (node (node (lf 774704907278172292) (lf 954870334929666092) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1098981675520925860) (lf 9372081032898448162936) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14832853147) (lf 14093889002893577404478)) (node (node (lf 6862900449933387776138) (lf 1026938375871692886) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138589) (lf 107764756545596) (lf 106115557138589) (lf 106115557138589)) (lf 130307497681093) (lf 3375385)) (node (node (lf 125905424130181) (lf 1080958479038808108) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377215173) (lf 103363622961166) (lf 125908377215173) (lf 125908377215173)) (lf 69826572574823) (lf 3342667)) (node (node (lf 103915728511117) (lf 1008911881190506540) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916693) (lf 120959567364166) (lf 14295916693) (lf 14295916693)) (lf 16712114389) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 92369446854696) (lf 1335429) (lf 1335429)) (node (lf 105015240155279) (lf 1035951071677956148) (lf 105015240155279) (lf 105015240155279)) (lf 14430134471) (lf 8389615707)) (node (node (lf 14161240211) (lf 954870335466537012) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 108861181181966) (lf 3825541145) (lf 3825541145)) (lf 1135030266232520860) (lf 70926889525313)) (node (node (lf 2080595983) (lf 1144039662764933220) (lf 2080595983) (lf 2080595983)) (node (lf 8523341871) (lf 129757136912476) (lf 8523341871) (lf 8523341871)) (lf 130857387704518) (lf 3162411)) (node (node (lf 8486285992611741450374) (lf 1116994972639232058) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 180324806475844) (lf 7231916395095520575514) (lf 180324806475844) (lf 180324806475844)) (lf 9372026984762097385646) (lf 3244381))) (node (node (node (lf 4630618117) (lf 136352529350776) (lf 4630618117) (lf 4630618117)) (node (lf 11216124826914795126824) (lf 1135030264285593664) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 16711868569) (lf 70926889492573)) (node (node (lf 7822230220957885309074) (lf 123158188351552) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11585104751533025091610) (lf 129752305074196) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 140202699579551) (lf 141303956250849)) (node (node (lf 999903581552459918) (lf 774706007795662878) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8657575997) (lf 84671790792716) (lf 8657575997) (lf 8657575997)) (lf 1941613) (lf 3424567)) (node (node (lf 1342104577880981538) (lf 125359359230052) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 16040714439) (lf 103365904662576) (lf 16040714439) (lf 16040714439)) (lf 140753663541484) (lf 3244397))) (node (node (node (lf 11208351879) (lf 954870334661230632) (lf 11208351879) (lf 11208351879)) (node (lf 16174686377) (lf 9372026969911710318676) (lf 16174686377) (lf 16174686377)) (lf 6376104027) (lf 141304224522429)) (node (node (lf 1261038683667218452) (lf 1135017070347386952) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723839311917) (lf 108862657576996) (lf 68723839311917) (lf 68723839311917)) (lf 15772475619) (lf 3195149)) (node (node (lf 55528894308389) (lf 1134999475544096808) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 8781532961585907662860) (lf 1597507) (lf 1597507)) (lf 139104396091621) (lf 3227973)) (node (node (lf 33538393350181) (lf 8855301933377975222302) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698569875) (lf 120958896275516) (lf 14698569875) (lf 14698569875)) (lf 8389599349) (lf 3252619))) (node (node (node (lf 148437157003279) (lf 1116999921515298860) (lf 148437157003279) (lf 148437157003279)) (node (lf 1396149973103722518) (lf 90169349013516) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 14698569883) (lf 141304358887615)) (node (node (lf 8043618172539877081226) (lf 1144031966183538774) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472861) (lf 1540156) (lf 139101174472861) (lf 139101174472861)) (lf 134706081079461) (lf 3277083)) (node (node (lf 8412526040113757855906) (lf 837765198671986734) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670170696942895236) (lf 122055320911886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 69826438324271) (lf 3260753)) (node (node (lf 130304812884133) (lf 1080987067414872108) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832804037) (lf 130855172161606) (lf 14832804037) (lf 14832804037)) (lf 16980549813) (lf 3359103))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 9150422825756193669166) (lf 1433647) (lf 1433647)) (node (lf 16443416725) (lf 130856782774366) (lf 16443416725) (lf 16443416725)) (lf 206716776947828)) (node (node (lf 7600842271574514024582) (lf 900827139535339566) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1564823) (lf 122055186694156) (lf 1564823) (lf 1564823)) (lf 1567320846287716436) (lf 1153061708313116862)) (node (node (lf 121506572230797) (lf 131956429316208) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298010295745849426076) (lf 1605700) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1062975421309026468) (lf 3277089)) (node (node (lf 1368103) (lf 1135002774078980142) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858498) (lf 8781343814799604269076) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 13503584177088541540398) (lf 3424597))) (node (node (node (lf 1597575) (lf 107214061928494) (lf 1597575) (lf 1597575)) (node (lf 1071961176731410598) (lf 8855301948771138011194) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 122609976533143) (lf 16980599019)) (node (node (lf 10182836929063844724740) (lf 1135014320561684532) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622745) (lf 130851414065166) (lf 12416622745) (lf 12416622745)) (lf 52232909938719) (lf 141304358969569)) (node (node (lf 52228882915351) (lf 1117024662070427760) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114341567) (lf 130856782774366) (lf 17114341567) (lf 17114341567)) (lf 1925227) (lf 3178801)) (node (node (lf 1333096278779019300) (lf 954873082634993736) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 876635) (lf 8781541976481743814682) (lf 876635) (lf 876635)) (lf 62129856946225) (lf 3211615))) (node (node (node (lf 11074117765) (lf 900827138461597726) (lf 11074117765) (lf 11074117765)) (node (lf 106114751783081) (lf 9298276011418640646208) (lf 106114751783081) (lf 106114751783081)) (lf 16711852185) (lf 114852675792889672658419772)) (node (node (lf 5838675991) (lf 1080971125838446656) (lf 5838675991) (lf 5838675991)) (node (lf 137451571470490) (lf 103364428267546) (lf 137451571470490) (lf 137451571470490)) (lf 9371954918370892693662) (lf 9482770506747171569856)) (node (node (lf 19327877144) (lf 1080950782457413662) (lf 19327877144) (lf 19327877144)) (node (lf 141300197744829) (lf 7305703363693911605260) (lf 141300197744829) (lf 141300197744829)) (lf 68727060930605) (lf 3440955)) (node (node (lf 1417261) (lf 1080989265364385892) (lf 1417261) (lf 1417261)) (node (lf 22549495880) (lf 8781532981377116962864) (lf 22549495880) (lf 22549495880)) (lf 958547) (lf 3285391))) (node (node (node (lf 1171595) (lf 1116999921246863400) (lf 1171595) (lf 1171595)) (node (lf 11363716799950966136868) (lf 1144046261780856944) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 8255168603) (lf 9445872513900345131196)) (node (node (lf 1270046982769172498) (lf 1026937276360065108) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 106115557187741) (lf 130852890460196) (lf 106115557187741) (lf 106115557187741)) (lf 59930162520133) (lf 3162383)) (node (node (lf 99517145063587) (lf 864785696924631084) (lf 99517145063587) (lf 99517145063587)) (node (lf 1728707) (lf 8781650055176219508748) (lf 1728707) (lf 1728707)) (lf 1080994218402152620) (lf 3211591)) (node (node (lf 33538124849165) (lf 6862999537914772619308) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544308438262509879364) (lf 120959433146436) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8389566549) (lf 3473785)))) (node (node (node (node (lf 286739) (lf 954870333587488792) (lf 286739) (lf 286739)) (node (lf 7449485359) (lf 9372026949020989390894) (lf 7449485359) (lf 7449485359)) (lf 134704470204565) (lf 17249018101)) (node (node (lf 11812323468) (lf 1035935128356700206) (lf 11812323468) (lf 11812323468)) (node (lf 4362543157) (lf 140746884644876) (lf 4362543157) (lf 4362543157)) (lf 191323345494100) (lf 70927023841393)) (node (node (lf 121508719730837) (lf 138553499082876) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362592303) (lf 122059079008326) (lf 4362592303) (lf 4362592303)) (lf 1892455) (lf 3309861)) (node (node (lf 11745435815) (lf 1135006072613863476) (lf 11745435815) (lf 11745435815)) (node (lf 127007083520135) (lf 103364025614356) (lf 127007083520135) (lf 127007083520135)) (lf 140203907735727) (lf 3408215))) (node (node (node (lf 1335443) (lf 116558702665812) (lf 1335443) (lf 1335443)) (node (lf 35737416622121) (lf 1080987068354396218) (lf 35737416622121) (lf 35737416622121)) (lf 16711868629) (lf 17114816731)) (node (node (lf 99516339658901) (lf 1080971125435793466) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711688377) (lf 96766955749396) (lf 16711688377) (lf 16711688377)) (lf 1576329145188302878) (lf 141304358772929)) (node (node (lf 122606218076303) (lf 1144050657881211000) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 2097280) (lf 12819226783) (lf 12819226783)) (lf 909419) (lf 3391797)) (node (node (lf 828759099802173604) (lf 1080973872201597000) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925327) (lf 8781650062872800903194) (lf 1925327) (lf 1925327)) (lf 7584194609) (lf 3375461))) (node (node (node (lf 13221798021) (lf 1080971123556745246) (lf 13221798021) (lf 13221798021)) (node (lf 16174686383) (lf 9371909869724328706120) (lf 16174686383) (lf 16174686383)) (lf 16711753881) (lf 139105067180253)) (node (node (lf 10671546515) (lf 954873085252239432) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026797) (lf 122056126218266) (lf 35738222026797) (lf 35738222026797)) (lf 17248821471) (lf 3162371)) (node (node (lf 11208532131) (lf 837761900137103400) (lf 11208532131) (lf 11208532131)) (node (lf 141300197695665) (lf 7305757406889440149516) (lf 141300197695665) (lf 141300197695665)) (lf 13429788193594314407980) (lf 3195197)) (node (node (lf 7315267629) (lf 1117024659453182064) (lf 7315267629) (lf 7315267629)) (node (lf 22549495880) (lf 122057602613296) (lf 22549495880) (lf 22549495880)) (lf 2007267) (lf 3482023))) (node (node (node (lf 147337511018500) (lf 864785690951942188) (lf 147337511018500) (lf 147337511018500)) (node (lf 103915996881045) (lf 9298276037806919712880) (lf 103915996881045) (lf 103915996881045)) (lf 14967087323) (lf 9445872510601273245884)) (node (node (lf 102815008792731) (lf 1135023667417153620) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399599773) (lf 1441840) (lf 103916399599773) (lf 103916399599773)) (lf 64328745918501) (lf 3326223)) (node (node (lf 99517413531813) (lf 123156846313516) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953868501719538221060) (lf 7231817309306648477710) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1957999) (lf 3195211)) (node (node (lf 103915728511141) (lf 7084387488397454164012) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308438262509764628) (lf 129755526299716) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 7852433461) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 1116999920173121560) (lf 1106053) (lf 1106053)) (node (lf 61027123585039) (lf 8855301945472603127860) (lf 61027123585039) (lf 61027123585039)) (lf 1540278906820018198) (lf 2056315)) (node (node (lf 10134659219) (lf 1144021519413788718) (lf 10134659219) (lf 10134659219)) (node (lf 4362543145) (lf 96766553096206) (lf 4362543145) (lf 4362543145)) (lf 139103053717661) (lf 70927023743041)) (node (node (lf 990895282651873420) (lf 1080989267981631588) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228341791) (lf 140750776959046) (lf 4228341791) (lf 4228341791)) (lf 1612345298024710182) (lf 3424553)) (node (node (lf 11745419399) (lf 123157785837626) (lf 11745419399) (lf 11745419399)) (node (lf 8486466157489704943750) (lf 122055723565076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9372026984762366017710) (lf 3539287))) (node (node (node (lf 1089541) (lf 126456924700774) (lf 1089541) (lf 1089541)) (node (lf 62125695672361) (lf 1026943873228505152) (lf 62125695672361) (lf 62125695672361)) (lf 15101255833) (lf 9372081034554964132026)) (node (node (lf 117110136348821) (lf 900827140743299136) (lf 117110136348821) (lf 117110136348821)) (node (lf 9150449853405299277976) (lf 120956211920916) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 140202833862815) (lf 141304224686305)) (node (node (lf 855771350710796430) (lf 9371846792941266337816) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8657575999) (lf 7231763265011608305676) (lf 8657575999) (lf 8657575999)) (lf 16040943843) (lf 3522869)) (node (node (lf 3959808045) (lf 1117009266290393172) (lf 3959808045) (lf 3959808045)) (node (lf 1794187) (lf 8707709969688055742500) (lf 1794187) (lf 1794187)) (lf 132507192107185) (lf 3457383))) (node (node (node (lf 4764852231) (lf 878300894658461736) (lf 4764852231) (lf 4764852231)) (node (lf 16174686381) (lf 9372081006510169096264) (lf 16174686381) (lf 16174686381)) (lf 1117010369560772760) (lf 141304224719069)) (node (node (lf 7895918115861830975622) (lf 1035937878545055816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860077) (lf 140747824168986) (lf 68723570860077) (lf 68723570860077)) (lf 7181475939) (lf 3547567)) (node (node (lf 1351717) (lf 1035920283741765672) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151792) (lf 8191237151226128269324) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 139104127639781) (lf 3547567)) (node (node (lf 4094009357) (lf 1144050655263965304) (lf 4094009357) (lf 4094009357)) (node (lf 14698586323) (lf 140749300564016) (lf 14698586323) (lf 14698586323)) (lf 1859795) (lf 3473779))) (node (node (node (lf 1171471) (lf 123158389948460) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925844) (lf 78074720927756) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 14967070931) (lf 14093889002893577273406)) (node (node (lf 8043492070650799079562) (lf 1080981571400237142) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472885) (lf 108864268189756) (lf 139101174472885) (lf 139101174472885)) (lf 130307497681061) (lf 3408153)) (node (node (lf 125906229502117) (lf 1116987276057837612) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404162) (lf 8191237152325639897102) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 62129856897071) (lf 3178833)) (node (node (lf 130304812916909) (lf 8855301941074556616748) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510330785989) (lf 122059079008326) (lf 121510330785989) (lf 121510330785989)) (lf 16712114357) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 107213659275304) (lf 1597573) (lf 1597573)) (node (lf 131404458762415) (lf 1080987067951743028) (lf 131404458762415) (lf 131404458762415)) (lf 14967038151) (lf 8389615675)) (node (node (lf 945840594210685075) (lf 123158390014004) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 8120639529) (lf 120955809267726) (lf 8120639529) (lf 8120639529)) (lf 1135028616763703452) (lf 70926621089857)) (node (node (lf 6375596059) (lf 1080990367493259366) (lf 6375596059) (lf 6375596059)) (node (lf 8523341855) (lf 130856648556636) (lf 8523341855) (lf 8523341855)) (lf 130857387704486) (lf 3195179)) (node (node (lf 1384489) (lf 1135009371148746810) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 8191147086930162090010) (lf 13490512069) (lf 13490512069)) (lf 9372022478413690945710) (lf 3277149))) (node (node (node (lf 2483200005) (lf 138551552606332) (lf 2483200005) (lf 2483200005)) (node (lf 11216124835161333678124) (lf 1144037463540351040) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 15101239497) (lf 70926889492541)) (node (node (lf 7822230218758660702340) (lf 123158390112320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 138001394393243) (lf 130851816718356) (lf 138001394393243) (lf 138001394393243)) (lf 9371954918371161194702) (lf 141303956250817)) (node (node (lf 999903581552427150) (lf 783713207050420254) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8657575993) (lf 6936714439023520940044) (lf 8657575993) (lf 8657575993)) (lf 68727060930667) (lf 3473719)) (node (node (lf 1342130966160048162) (lf 131956428996720) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 13893165199) (lf 7305793455477668479024) (lf 13893165199) (lf 13893165199)) (lf 132507124990128) (lf 3309933))) (node (node (node (lf 13355835527) (lf 123158389915688) (lf 13355835527) (lf 13355835527)) (node (lf 16174817457) (lf 1080987070233444438) (lf 16174817457) (lf 16174817457)) (lf 6241869907) (lf 139104664527069)) (node (node (lf 10268893333) (lf 1144024264971190339) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810925) (lf 120957285662756) (lf 68723570810925) (lf 68723570810925)) (lf 15504007331) (lf 3244301)) (node (node (lf 55528894341157) (lf 1144006674798854184) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 108861046964236) (lf 565315) (lf 565315)) (lf 132507057823917) (lf 3260741)) (node (node (lf 26941055082509) (lf 1080987066475347998) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 122058407919676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121131109) (lf 3375481))) (node (node (node (lf 10671480967) (lf 1135014320024813612) (lf 10671480967) (lf 10671480967)) (node (lf 1564857) (lf 96766418878476) (lf 1564857) (lf 1564857)) (lf 16846119067) (lf 140204578824415)) (node (node (lf 86322065875085) (lf 125359359549540) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905971885) (lf 130854501072956) (lf 139100905971885) (lf 139100905971885)) (lf 130307497435301) (lf 3293467)) (node (node (lf 8412490009117514285188) (lf 900815593455288366) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 8781650056275731136526) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 69826438291503) (lf 3293521)) (node (node (lf 130303739076749) (lf 8855464070661142249516) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443482325) (lf 122060555403356) (lf 16443482325) (lf 16443482325)) (lf 16443547861) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p22027 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fd43f947698fba1da239fc7ed0e7d1b3e3f686ce8f871fb43e147a58fda1e922e5c7db0b951dce3ec85ca8ee31f542e5476f8fae172a1d4c77107511db63b783a88e831dcc1d4473f8eda0ea213ec74104f91cf639f827c8e771cf413e46d38e7609f200ac6d300291b3e3678014981b0c7466444c786c6131a337c0690cdd03e603480f881eb01a407a40fb80d203ea07ec06901f90e5e1b2839687230d941c8417580ce05d2043c067010d24d614d893481ef01a407b43df86ce0f7a03ac06500e90de61b183788bdb17b4606439386ca0e4a271c36909c50dde1b1837686ff0d8c1bf437d86c60df21bdc36306f534be1b18d2e99a70d8c66946b18d62327a392c3630e4934be02784090a020dfa696c3bd0771346e2398d1a9a570d941cf8cd2994b0eec6524a71875a126a3e4c21b14e11ea63d487c89a530d8c1fe837e9a4f19cc2c24d25809605fa691c5290b091ef63de854c8ccf17e43334d2186c60ff40278378985b190c245418584fa172c616873a82fb061400e817c9a3f17e43364d1d82560a2a68dc4710bb11e863d085509a331b5437f4d178fbe181a3a1c27d0eae1d0a37dc7ef0df5345601780be98eb1f8c303479b828e31d43cd46dd8fde1b72689c367077134461b1804f06f5337e1a08be28f8f01a466f479f8f3e1f1c3af4d0f8c5e1a12686c6430a9d342e5cc83e517dd342633e82250b350b1619582c49a0f0cec11f472b8ea21caa658c4cb19611f4e3e985ca9a0b011407f80990181340e012817e9a03122467fcce90ef11eee3dd87ef0ef133f61f0849e8de31fbc3784cfb86661a123c8c7e50f211be637c87ed0e05339e33d8ce699f31e04384c7510e1133de1dc8cf58a7214dc2ec47858676051237bc6f70f0933ce33d859a99e318ac1614cef87721d3e1b485d88e9b1fbc3a7471d8e3a1fb43a64ced84d602fa372c7510dc933ae1fe849a8e0f1f1c3834ce98fde1e6a673c4cf09893396237867b099a1312671c069013219ba670c22b0125337e04c847b01ed33761318180996b334404a8cb48dfb1f1c37e4cdb8b72166a66cc41f097d306632181ed0a9e306403847a18f7e1e8266bc6390a9d1ca63d4872899ab00a400d807499a70134205837899a300e40364ccf8316302a3dfc7a90f7d131e027837c8987131c1d684c2999b0ebc1da84c098c70cb46314ccb856606ca664c6190d1e15e433a4cc7815e243615382769213243448447758eea0ea2662c75b0ef1330e01e8cc180de0f24646c6e50ea21e023fecc8d0ff932fe3f787ba997b0c9c356835899770a0c13f81368fff1ffc3fe4cb988d204a40744cb7850e0d623adc7ef0eb532d60748cb3983e1b6a658c40109351d8e37287510ec51fee3d287ed0eed1d563aa87570ff51cc63f28730995f029413447458ffe1d12656c25d011d32ae0c88520995303241e88416994f06bc1428358994b107c2604ca38562038a650c3f10bb131b61558c6c993f0acc63049038662166245ec909117a1a7c4814c9d850a09fc0d947378e6e2422643c2b30c2924462f08c170f1b182c646878c8e6f321c48846d78dae1cda64dc48309a532663128680992f1fd43c24c9585ea324e12f835699230bdc1518c8f8bfa09da646c7ff0fbd321614f8c848e331f3c38c47538ea61f8e3f287e29917097c1ac4c898bf219a2643c695117931ae0348c6a990b06a4641c60b19031c643e787e698ff0a8c13b4c7d853e178c0ac860b04ce31ee39787e0921b243434d88bc827b0ccc09b413982720a1c09e4c7984ae171263bc6dd18eb1fbc3824c738bfa19a2638c5fd0c4a19a2637c6d70ea931b6193835898d70c8416047938f261ede3e787b698d317cc63282810c291f462fb82a90c291bde3fa86f68db31b643e885ca98cf314c37a4c6589b21482397c7f50e5d318e31886848e731b6439c827c8e2f1f9438b47b38ffe1eca630c5f10c291f363e787cc98bf019c032808a84f3180413c4c5d8c62176262dc06718b301940474c5782b6069262ac7b30ffe1c4a629c7ff0f193146312868294e3053c0ce46f38f8e1bca337c47501ed19ae33785cd0cd514362e985048a0f065426f851e86b7141c2e7850c86af0d6c13f835694df28fc533869f14d529065208a6f0d2229c2627c5ff0a05313615881b286930d3c1a4828a9897107c1c947bd8f7a1d763ee875c86a70a141a9472580920dea1cac3650729148e3e78724836b064429141b183620a040da4c498332311e26c851e988b1fb438e46d180de1b7c368875d06e1310e15183549883122c61fc6e1187b1f1c3cf4c3b86be13c41b8472186be13c40218370832714c40c98033003a055429084ff0b2a0dfc2b2862f0bf60f5c2ec4193832a064c2cc46d58daa1c8261cc531077130de021835f06e205943b0870f8f521c3a61ac4770bb11c7e3f7871e986701ec60dcc1b0e3d30c623d83b8985f14bc10781be985b1fd43e947658fda1d92615c5a70a9930a6296854c984f09f439687ff0e71309638e87ed0db5308e02b807a98431b6c373c7ed0dcd307e3f686f8983b1bec60dc7ef0dd130663df87a90dc51c3636f87dd0e19305e1e88414982b06441454175878a021a0b4c16902ea00d22c9c593182706642924c118322147a607c4d509e53036147815f05b2099a503c30d061e281a605c4d50a2924d614782991269) (q (ReplayFast.packedGroup 6 0x3aa608d84130961130608d84c09d4f118c0744ea599a230fc2444ea39cfa0e6c750c7790eb635d274fc46309153a7622e876c9d3710bc1c94e9980ae0e2a3f9c673095d123602b838881531fcc05482d509193a5e2318d529d2b0aec3ba872303813a4e64683cc9d2314b40e14e8f8dba1de41e74e8d807a01b2745c017004611d408380fb0cde01d424e832b05e233c23b7c7190edd3a260c581a69d0f1f440bd4e85831e06ba314c47b01f1189e3138629077137b60268dec9d070c7433a4e81802e00940c14e7f841e070273ec39b079139ee2f1860a9cf3188c15e4e7785ea0d5273ac6190ce939ce2f3829905b632ba350c6a10662163c6284e718b161a1a162c0ef058939be29885689cdb18943424e6b88ba122a734c46f07820ee2733c03b03d601ba732c1f100e9398e71e83c89c8313447204e618a4e18e42b44e5f875e333666684bf06661a0a72ec14d031a06fa72dcd45199d1cce38c87329bf737ec3f74e599b6603da72bc475093539561da849a8ea718243a983429ca713346ab4e51808a043403a440f87e20ffc6cd43fb881e0fea727c47b1c9b03fc3f74e4b88ea03ea6abc3c11aad392623184889c8f1b74722c1db00e136661d48c3d090d1b3e2b685670c4e3662204c1d302961b3a1fbc5350a6610241fb85d89c871bbc3c047c18e7e1dda388c7110f81390632c84989c7f13fc0f9837f1ac2159a0b1c14b02c51da63b4877a9c7b32340364e3b99fe123a71cc779079138de646806e9c6b118c3b64e338016383267bc36519ed38c623d813e9c5f14c42cd4e2d8dde1dd2715c12f0f8d38a61d680850fdd384e3008e129c4f025c1454ce599ca1d02712cd6501d9376e1038dda9c470b0c31983b89c4318e42b54e1f89b2176270ec47908ee37d270dc04309e20dca70cc52d0e7d385e02b80789c2b108c1c94cb188de04346584e1382ee09d2708c52d0ed937b62028dec9c1f12b4209839299ef0ef467b4e0d8a5a073c0df4e0b8a5a06fa6d8c0fb1b6203da704c2950c11381e10a8c229c0b13741cb4e03883e147c1cb4e018f4a1e622fdc49d093617ec31385d88b2311bc20f84cb072e164425f4dff812a375a6fec631065a1a0a6fdc32b01f535d60208d749bf31f543234df788fe11f46fac4f509f617626f9cd431836308a6f8c7a90dd935f637d8d7c9bdf0ff46f6c39f06f137ae0ca84df02a930ae2788c2a9bd3132c24c4de787fe127a615c5291855379623784cb093612741ff83f119df193c6cd8cee8a0b17e428243f987f2366a6f1c133026a0a2a6f0c1031bbf026407d4ddd877203ec31982c29bb7046c0434dd982da00d23a5c2bd0e96172a6ebc11f08d203a26eac4d1093133b60708cec9ba714bc0df4dd180b601741454d1d825a34726e7c3eb0f121dca6e6cd9b0771372e0268dc9880a0de26e3c463023a355407441a98e721c4c0d44dc581c2037c1454dc3983601f26d4c3651b51370608d80789b7f018c1454dbd823a01e26ddc12300f136e620d83de984301e4610806c9b6f085403e440d8cbe103424f4db58a6230c60348c309b67127c07d8db1865633c26d7c4ff1acd36766ce806c9b5b083403d40158daa00526d5c1ff008e01d26d4c5311a591d8e3b18d309b4f077c0374da588260f8422b4da3825201f26d0c0b90c0602ea6cfc06f1b3b1d8c1b84d9b8a6a366629985d89b2f02e405d860304e9365631c845b0919364e31c84869a8714bc0a58d429b23346c2ec85350771363e297876c9b1b1db43d34d8b86c60ee26c4c5670ad619642e14d87883a0f7a692c02f02fd344627f8d108187349413b40bd8186006c05e437589ea13ec1ba8d1b093e36162ab83b89b0711f42ec4d818aca344e32f864f1a36344c2ec4329865233c26b3c53103e6359a6bfc12900f134a602784ff1a5135f63d384ac9af70dec1bc83b909ea13ec1eb8d7988f217626bbc6590ac91f3e37186db0daa1b9c3e74d7587ca0dba367c6cf1ae71b6c0374d71809e13fc1bf4d6f865a18c43444d6d89e61ec43b74d6b880a0dfa6b4c5311acf16dc2b34d658dfa0ea26b1c4e50acd358629a853307e6100c2ec4d5f88ba1222372c6e500d9357636e806c9ab717ec3344d59873e1c926abc67b097d034e06780d30069355637e86eb00f1354e04a80e89aa3306c0df4d4f809234a26a6c14b037d352e31785d898630f046184d49883e0e426a3c799091135163e987b49a8708540df4d41843a0b0a69fc3bf00be081c0434d3d829e00d269dc46301d50fee1fd85d89a7300e40374d37809a0dfa69ac54f1a670e9c245450189f214042ec4d3187ca0dca684c5f309b21412672c7a90b051fd660f84630fea03a2664c73b1001312e60f846301da1fd6008873e8fe7118c04a80ec8fdf026407b47ed809a102c1bf47e5877a0e4a3eec3bf00be021a3edc631065a0b0a109c21318451f660948cb90faf002403c47cf80f6002c0df4193875a064a368c03d0da11eb61e28d088f0f0eec625436f86be0dba1b9c35f06e50dc61af8370870f0d841c3438b86c20e2a1c4c36107111d5e1e08ce48e971d5c3a5471b8eae1c6a3b8c7e50ee11cee3f2873a8ea31f943c347238ea21c8a388c7510e211c063a887008ddf1d44377476d8fde1db2385c7ef0e151e563d687948f131eb43c4476b8f5a1daa3d8c7cf0f611f4e3fa87d28fab) (ReplayFast.packedGroup 6 0x30fc0374fdb825e05d401180fc9fb30ed42b445558ada15542b54c25807a0aec6124e3788c61174567442183ee19942b640df9c6e0f2a06bc4b7097a115202dc05b0266108404b80df01ad3f5e0fb8f269ba7052c6e94fd59dca2c8a7e9c565076a1262679c5bb078608842988cf29fa311a439f4fcf88ba14bc39f40a78012029a7e6c469023e03aa7e5cfc5091d3f2606780cb01713f1e1cd83ca9f8b0db41e44fc381320404025826f01813f0623f8d829f7f046c3c24fbd9d620dba7ddc06b01253ee61cc8ee49d273a4c7464fb78ef20f327dace9300d93ece00f803302f53ec604c80fc9f5f0ebc2b54fad8c0209d27d5c5cd0ba614227d4c0cf07bd3e9e1f8849e9f4b03541454fa38cb639b27d0c2a31e653e7e2d483cc8f871f0c3bb4f9d86e233141e44f9b8c7215b27acc26f02f9102601d84089ea732647ac4f4d8bca3d4a3a9c23b0ea5380e1dd8e028b230eec2c84c7b852a31ea7a4c5e51e990e8e34c8f488027004c1d14f998bbe182a73bc2a31ced34c60208d309e870a547a14f3986263ce279ac3191e693ace1de8eb29cf70a5473d4e79863239e26dcc4771b711ef63de83709e830bdc7a04f9780920de27cac5f3190d3e4e1d785689f2314bc0e14f8f9f120f2a7c6c3991d89030e061817c9f1711d46964c258a5e01bc61281c29f1333141b84dc3842a048c6e14f87819604fa7c2c639093d3e0e15183589f0319947ba4f7f88ba12b229dc6330a753df62bc84ae9ef711742b9857d079a1fec257490392061652608c4d918213c0e0258f028ec700f43b18cd09ef3012403a4ce38206338a7bbc4731be93a8675083c8985707846154de988de37a27bac4750212127a752c45d1d491cee39d83cc9ee70f2475b8dfe9ee31f8c3a34f6f87760ee2719c39b0e4136b63bb86e70ef21c7c1068e331b593db605580348e9f0d9c3a74db3821a026423a8db31c993dae0ff856a9c5703fc7154f6980be1e1a7b3c5a507953d961b083289ec716642cb83330a723d8625b86849ad701346b54ed1987a3b427afc04907fa0de27aec04500e916760838cd50cdd0ca622e873e85e30bc419445978b3a0ebc2cb4c7b9e8631ec65c4e25857614bc7124f5b813203d269ec36500c634f27acc68718c60c9c1824f578bca187c2a18646921b180c05a890c9eab06342bb8c0a9ea70b742a486469ea3177c7a7c29f0c113d3616f815f04cd3d2e14f860c98eb31d43fb4753852e178c34f87529e9317743044f47831206927a2c5e904d13d0e2f182669e830a8c79fc5fd04e93cf630f82bc9e770cc43434f398d22070630c8676837b311460f81c1037a0e9c00780ec9b87370c6a1470d80de1c340b240e988c603a465980709e6f13941f083728cbb197424e4f358c4619da4f6c5b713d91cee646807080a7014c02a873a9e670c941aa42a9855209da798c2a90bee09d2797c2ff093d3cb63dd854e9e571ffc3894f2983ee15a2793c6650ad13c9637787aa9e470be41ab4f21847a0a5c11f4f1f83ba341a78ec1111e253c6e08380749e33052c6174da78076369a331c6630bb13c5e211851b05153c560ee82409e27011c7894cf58bb233d41b48e689e2707ec03a4e7f8a5e39fa139c2a704e5161e02f877f0b0e1ea41d385809a930eec6a44f11883e3b6a625c2bb0a5e312a787ccff09151f063e083c69e1b014c09080789e170ad46304d03802e340a376c6ed0f521612784c0250a0e0e52783c5830dff1c8c3e543a589b214721d1c3a300220e9478382bb0dfe1b540e14f07857603b2782c11d028a1c0c373807c9e0709bc0bd4f01820238aa77fcc3f00e13bf627e84f70bb13bee7498cd08b0f0efc3bf87770f521e9425784ab0236104c0438397040e143c2c34317862e1d0a28bc18b09aa145a77cc3c500be14641ca4ef78b4a0f3261dc52d03b20aec1d487410dfa1b54076800f1d2130de0218c3b0ec21b543df84f1029607542968c371d22154413182b90c720c1a120c33b04813bd622e8c2c9de7073c2d7852d1de30f343dd854c9c1f11743d286e71b76048c0288e0e9cbb39746054555876a155424f4eef83ca01ba67ec63919f93bb66138e729dd731241bb46e589161b943d1478786ca0e7c3c34ee9996601b2773c05f1dcb0d943c345c78cb615b21f7c46f1c810fa61f785c707d13b8e0648c169b7f01846df4ee180723a3c0364e57820e395a76fc7eb0c153b761cd8bfa9db711bc1dd84be9db301241bf401d805e007405f4d15809634540c14ed79906069276ac3d107d53b4e1928eca9da31df41e44ecf864a04ec14183549a5b0d94696418589aa0612766c05f077e0e4a765c2ad06a93b261b68bee9d8f0e7c1bb4ec58b560f2a761c39906ed3b0612983569d7f043c05e49f98bc218224f9c4b706661a1a4f7c11100e9259e280804f06fd258e4b28963059a259a4f6c1f31cdd27a60ed81d717c1279e4f389f913da0b344f949e793ce27bc16a89e893cf0b4416d89e69d7b10a41d084509d771ddc1e64eb989e22d623eccc1f0dce1f6275bc6fd0ef93ad62da8e6e9b3b00f46ce4eb38a320e5a5a1cb4309e22da2758ccc507953abe020836e9c130ed42da85649973178c70440b9809602e2368c35f0da130766d18c1d1971389e0258e27017511661bc850a871b10a41c684589d5b14a439f4eab8b5e0f3266dc67b19b5))) (q (ReplayFast.packedGroup 6 0x3f9e23a810909393ac655f83e5163d02e613780b8894f16947584097812e129a676c04b19d93ba67748dd69fb70da40a880349f7f15c425547fd8ffa19d275fc2a3051539fe21d83969cbb0f8470d4e0d857639fa2c1c5290b05373e209811b1efd34d61f28488817b09ac05e4cf59c221de22a9c7bb0aa53376191822699af052466e47d38236338a37cc5910df212922d3c5a71fdd1e6e3cd8ef48f6b14a43b647738d860d5a38dc3270d0d119e1fa8466840b100475f4059840a01640494715840e165a32bc64d0cae33d2389cc170f26397202cc05915dd1bc631982c68db3047c23484ae8c3b146c1cb459185763f32253c0990275119e04d8db8814f394405381c719ad09062d781e3048110560a884e287d714b40e7854e87ab0cec7f743d3841e1c9a11ec3650b2108c60858f1280b301645958fe715c507ee6588b24829b017c20f839680b32cac02c814d1d8a2cb20a6c14d0eee1d943bf877902ae0d7c296876d03f63a8474e846304622c9c56a8e2b157d07ee2d786d9163d053678e81570ef21d6c38f81cf029a0f84757836f000a30bc7488aff157e0ae415d8de115a905362d7852d0ef232fc0e7854f0c720d7c3b6845b0eee1d943bf8729014e053455f81fb047a119a0a6c5af0a5a1de465f81cf0a9e18e424c84830efe1ca437d814d067618fc7f784d11669016659585af079e0164595438795fa190c58d41fb8c722ac455c863f08de2b04266849880b30164002804103f508260f186431a6907ee3bc871f197e16bc1af852d039e3834748854f0eda081c15c863908b608241c381fb07a60aec3218ddf15990f4e22d8af91d3a118c57d8fdb158d0e1e22d8ab71d3a118c55c8fdb1555082615c87810e12082415d8ad11f7e1f12104cf1d15f901663bc875b06e2139c1b785eb197e16bc1af852d039e1db42a783d30c3a121402c80a11b9d029e086849e80b31de41af852d0eda1d6c1b785af197e073c2a784850c3a18e41e9845b06e2139c2f583e10f021c243bf872902ae01640538ab70fa63c7438a8ab106761e0c389814704120faa053c7810e121dfc39487790df616bc58d8f1d029a0cec3c18d3f028901663bc835f0a5a1db43ad836f0b5e32fc0e7854f090a18741e9837109ce17ac6e7877906be14b43b6875b06de16bc65f81cf0a9e121430e863907a6116c1b884e709ca17ac1f087810e121ddc3b2877f0e521bec378856f02ae01640a6833b0f061c4c1038209033e0e1c58685cb0fa61c6c3da81a70a2a036c14880a707150e1e24f8145023605d40398d02829b2be424f8499020e132c5638dff15f501663bc835f0a5a1db43ad836f0b5e32fc0e7854f090a18741e9837109ce17ac3c087090eee1d943bf87290e3e055c78e8b0d029a1dcc3e982090f2a1ed428a838b070e016420a84a707a93fbe10781cb047d16462c88e689fdb030401781829bbf03fc6ef4fe78b5e3f9a36cc23d0db11ebe3d987ae847b1d6c390835f041e08f27f5c4631d593c8619282f906a1351616d8c7a8f7b010c27881e10f791c4e0e582408b0b0ae40e24389820203ea11ec7a90e521c7c65f852d1c1a05343b6800b04620e242c2414d8a5a073c6148e0d047a3c84005814d034e0e2c38987b31cb9341e2948fd08f07078c68346d98e52119c11844a5823e1e121f5c29d034d0f563d4875b0e3e1bec65f835f0a5a30a43b6854f07aa083c1188c2f0b0a002c1c4c4a507110f5630e81cf09ce13b41f5836f00020e241c583d51a8a39721f5c61d039e12141e987d30ee21b643da878f0e8e1e0c72e83eb07160e1c00580591c1a3a4420a820b1bfe1e1415e4fe98a5a07546a64fe79d621c827f2c5a517a93f8e2318c3a9fc316ac604472783961c9a4fdc52f13f53cbe25e86c69a7f046c69f4f2b805e05ea75fc26f1d7d04d609a8e89844a1f720b1c1e10f7e14b40b18c29839e30a2118c5a70a521ea439487bf039e083c2a785850b0608f411f8f211e723cac74441638daa1c3c0b182311a991c4638885509b67341407f84751ca23cbc6d941fb83f609bc08583069f63100478e8db28edf1dbc268864d0cae328472b4ef388ba0f946a34c5588c60f3475687768937132c23781110935145e1e687f50eed119e2d781cf041e119c779823d1e42145c62a8e889bcf041c23a849e9abf14a467244ad823e11a42564ce588d235946ff472786760aec11f81bd0e4d30ae04c80ff017502e604c810101711f2e1f28d5e8f8b041c23a80f88edf041c2688de68e5711ec7d84467841e073c29485a706be33942c1846508ce1f143e58cbf0e3e1cac615854d185e3c8411e84ed09ce05343b781a699ef1dfc1e649fb841e160a102c205077e1622102c2050b130e6c5884205840a2cac57784f11de50816102839900be0e541c9806707320d7c5958fd515de073c29685af1de60f341b687790eee27ec74e8fd10b7e162458d8f8b15a127ee4fe842b13f51f0e7798aee840b0e6402f83950a1e08145968b2b15de169c10785290b061f0c1e64205840a024c0fd8ae2840b08140398cf69bcf127425083ff1a3533de59581c700be0e641c9806707320d7c20e852d15de3f542d783cd0ef232fc74e876d0a9e2c6c22d86391bce33da6f0c4751bc1376619e814482f305e46ec4d25803634927efc1ad04d605f27eec1191f62045a61fc03d1d3e) (q (ReplayFast.packedGroup 6 0x415e2d583cca0ab041478944df832a137c2904edf823a385a72dc0710dc61b843df8c3d1a6734cc2a84d45818a0c5c76f46bf8d7e18524c8c69b1a89263626a8e5a92c7258c4c8898b059e26324c8c2d905a6264280fd01f14761a5c535501f8d3e1a4c51f4e9b8a66138a732c4451d35339e32c8eb487b70f0467340d187b6034404f4723808e399232ec4d10cb91c063808723203d414e19383210c6d40c602f83bf07293fce0e68ff2a04f14c4734502580ee023a7fac05f1f713fb667c81449fd708ac0484015802a3a427acc4051f2d39fe0a5803f206135ce6748463079a1db429f848a9abb1ddc77b4d4183ae3fca697c07918331b9c5afc77707912c0e11083c50a6216dc2cc4afb9aba1e9a462c0391cc5160610080748a7702546e340c181760a9c060451783ae35ca04bc507204a025c29d8b5f0b4a14a428b8581161a30641e68af70ef21ddc78086dd15963fac03645818b4a334c237839907961eec7fa453b812e40942838b5f0b4a14a458783cd0ef21b7465f8e6715ba145c29d8b0d20a63a7229dc7ed1a5e13e468d8ff48a2f2c04102c5892009025e2c08097204a14f42b782050a76017c1df841f072e143c59e851716c1160604b805f204a1e1c29e856f040a14ec02f83bf1dca107c1cc8397200a143c56485171605081602f83bf0b4a14a4772841f09960e641cb8edb0796143c3388580812f4094544856f012e0812395cafb15f108162b78ef70ef21ddc36e8e6715c6415402f83bf0a7a1004813810f1fda07bc1028f591822160e73f83948a2f1694294851718aa160c08d81410fba34fc12588c48a773c04097872b0a761f742e98d40a0ab01b4003803d1d5a2c1422e8b02a04f3a3403881ed15e9025e026805f077e0d9403380968713017c1df81ab035a409a15fc099057e0e22813cde3204d14ee1df836500ce11ec097872b0a760ee204bc405073e0df41ca8f09188e312401a8285012e1f727f5c0071fd5414e003806c9a7f093c3ee45838b4a3bdc3bf87810e121ea40a18d3f0b0541460278dee89bb137428f504f8c021762823c3330fb9409655d85a51df62a226dcc41d204900766e2801c8a0f02246dc8507208e141c6dc8a89209e2cac1e487791ad61b7427f806d00762b8a827cf671c8f391c3bc4ff58b4a14a420587ed09ca3fd42a581ed0c722bf4087849e8a0f2a248048b06836b06d41d2850702fd33be0338ceea09b026408b504b83a23532824c09b0181411e1cc8dcaa08b0eb424f4fcd89fe35aa677c3c308de10042338de90cbe33ba6b2c4691aca3f32821c535059141061cc8f5ea07f0f847cb4db9811236e2812c09d2049333609780868dbf0e64690441b875e132c20d8ccc86e70dcc36f4db9951240246dc502b8b7640aa770c5bb1fa536e65448db9160e3b8481b8efb157540f66688abaa06f16945954ee183e613fc6b88d1107c20ff41cc90371dc20f2c55b87791ac233a481dc56b0c72123a81bc04f0b4238fa6dccdb915113f4e26886591fa6103c2b24db9a01236e45714f7787fa13442dd86591c823f4c2388f76a05719642b650278492021a7c8c11f1bfe11a48154db9960e409c81d8a89007601b436d86dd0ef23e7c7c883c903ee0d841cc8b1b165e16ec32d85c70ad213ec2938d611b360ca41bc8b23003636e27c8c119007601b437186d50db60d8458d8afd03ce35cc6258f9116462b4415c9036a04f2a24583903b0076409c33283fd1bd23dd45918ee915a1409e03686dd0ef23e7c1fe8b2f0cb213447209027094140ee5448b2b207307ac2d2873aa06f04bc314503383a240ca81ac099071140ce15d8f909e0f003c0e24d7d853e0692664c643091d0ce619c8cc88f571eac6ff4d5388d235f46a94ee988d2047c774806d00221b6c36e87a51fa21de4257857107991eae25687010f55374e2978f071ba53e460a58f90a06309940b2470d84ca1c32817c7bb1fe940060ec9000a05b346407344a7894e1c82815c6fb0f4e12ba1b9c75d06e5365e0658d96a0533eb479f856ca013402473e45818efe1ea42c04fe788023902331c6651fcd194e3298662976f076c5db502788ea044a075c0e701d6003c1d381c29c6338c407d4bb783ae2eda812c3f107bd408e2378ca4a04306b40d5828a8faf04743eb8ea68aab0dc41b784e507c21552809c1d72025407e076800f03851b3e0fb856d0cc21b3a80ec6411cd5171e0fb85c6a0370ed424f4ff38a5e3fca80cc641091d405e8028be0976f074c5db501599e215b27cdcf9b1f95404e0e98ada9777074c5dd50118cca15aa3f9c5a9079504a623481290fe5403e0918e168e2b143c38a500d82021fba7f9c03d1fe5402e1e49009991a3a32803cc230aee3a62389c0571d3212347038f0d1b761c4a7f6c04b03de09bc0878feca00b076c66147c980be06ac28d87c8a00701ac0454d57899e355a7acc04b04de3d64781802f02a2313c060500185763a4400780e69ff3307c7fc80869fff16b41e74ffd89020ee26b9cfcf1ae53b5e14f8ed69ff707bc13045a38a52168c2a54ff98236039a57dc45d15f53d660f78f589b3f13946cf4f17877a1b3436486130cfa36fc1c98f1707293fde6df8ee49feb14a42d2854c9fe708543e7c7cf00dd3fc60288ee4837b0aec0de8d729f5303547d44cfb86ca34b42cd8e6908e633ea650c3ff1941) (ReplayFast.packedGroup 6 0x301a03fc90d045626640ab8825054e384c41d80c304ee03cc0558273132601fc2728399106e27a46ce8d71212520de5a88ebf00ba2502417c81f106220bc2f08e311dae062c41b483b929625ac4a98960905f209c40f8953106120964cc80f30896113c4e0407f80fe31aa40ec82f107620744a9882493330a9c4cc42738e46094c13989ad816601d24c9c06901e6030c48682a704ee02ac0578f5b01f63b4c63583ad076211f423f843b032a0e8469b89671f59065602f8195072d0d2669b83a0832b06541a440f398be03ca4bfc1891dad254e0c48d7d053e178464149419672250459e40f384be03ca138c4a91dc503ce0798601121a09c413980b306fa02bc2fe80c304b2094c571856d12fe15144e38971033642544e445458a8a25e44b589750a863b222a2c15b12b2254c2a28ec892ff25444d6815b12d109c6079827104ef0a9c07140f3998e03cc153827719a609d40ab822b12fe113421b84d11d960c9c191825904a6394404589af1d9a0e924bfc90d198e03cc153827719a6030c05580b304ea29c472a897f074a34f47ab836504a6092c728859b01163c2402f8f6c92ff094c125899312d206dc4bf4bdd8d821282079c0f317b9426614f80c9095224420cbc189032d2f7615386151d960c8c19380c304ee331c7698f5b01b22cbc84c833504a6426c5d482bb17b9426e84c81470e0a33a4568909b139e275c3478e9ea137426c4ba81b71305426e34c8e9ea133266c4ce8693134126be4d7895112fe26c44d981890d264262079c2a704ee02ac0598cc704ea0d240a78d3d01e601747b68363074a20b284cc9b112a23d2c6408d7c92830aec08e894081e70a9c13a8cc701e5424e5ec8b590e3a075c4b24c6b864a31aa847c4c3128a2f7a7abc3271d7d38c619181991d7d31ae3f78136933302bc07147ef9c6203d20cdc9c913320b5c4b84195832a066a061c2a70642030c84982748337066c7b643a58b122c1a061c321054e0d447ab828b0186017407941979afa177484c40f38e46022a061c19718d60a9c19082c305160d447ab87ef058203cc2e68277016634f481086330ba61f6c765908f1eda067484d82550b720e94061509b8756166c28e50999902181a0cbc2a706420b0c14585cd04ee0d4481086330ba633c48478c6b0486065c12680c31eda0d8c84bc5690a0542562a38be09eaf424c66347efa12a0c847ab87ef05813d5e1d683b11ead26ee19082c2928b25144dd84a913894256153832104ee424e2e682c2a12316bc2d28bc6a11f053c145508d82f23eb27b6c0b31ed908a60c780830451422e31187ff041e3a0a81fc399207d42262c782269efb14e41dc4dc78246117437487790f4e01f47be83cc89830e6c2be405386be3e44339805280f31b9c39f807908b613026b9cdad1d55262e298810708ea07e42db8cd51b6215a2008c11d1b8e01e400886e90dce1ddc6b9416f82de262a316c62d0d0135ee1dd8787073e35ec7fec06309ba352276dc35f1f9d30e603383c5187138ee71d83c89bf3132c237841f1dca329476d813d80c204f2335c49505fa19aa65cc5e3197237e43f04d33857616440a58d191d211c7615d8ba485c71c74171450d8b9a14322ebc5d70ba61202270cce9197e34ca0aac03302aa175c2e984e11ff9421e06584b702752eb6091811d175941ce0ae8ae298af042c62b4f5785820b0c04c847f1bb937361b18e1d1b99388e23d8e4d1bbe04c482a8e229dd33a6c1e44ead9c2e390c73e4d5d8a620f046c54c1d807a3ba2375cead1ab918862008db286eb0eb41ba457d80ae420a06dd02f1ded014e08e80951bfe1f646728f91183a1bf43818621063a15f437581431d0636ec06d805310010ffe1ff8de8844b08940ba4c5784023d723aac69d05a20d0c3aa8f56976f05744c8498f831208b462b498b854a3cfa16fc98b05a60b7c4cf498b93160b5c4c74a1185be0b5c5084a13859e0b7416c8a129483291c520907314892cfe5f08bb703aa2cfa842c3990791420e1e48e431b7542061b184f51b21418e8318dbaa0ff13c45714a478ce2291a838c69520e13f862d78fe09fcb16bc7f24f8b80d23e2a6c7c3611b1d3c660e48f1882a313dc0a846bf855e1afa6fdc0991bf536e623e8db88b8f16ec2e343a3853e0e8a6eec0691bb90dd61b183748bf70ed42fd507d8c5a0ee263bcc771d19351e1f08d46a0f711ec09783daa0c31b9c39f800d1b75336e1e08cda9d371de4830877682a3054428c8e9aa0f316544818d0e9a730f841bb4c41988234e283bc58f06621a0a83ad073148229d68398a74948f291c520907320e9291e34986970d1e291a114c32f045129d634e8a74a0e71a7c34a9072a0eb1a4c3468a42a0e71a6c53950718d1a28f23b5c76b0fd10dce01e837300dd41be36d86e71b750afe23f82bea0db041c0fc8f78a0d7139476c50699db23de42b1849e9b273b642b283e11b25419e7ec849c811b01640464fdd84563eea1e9c5ab07a535ee1b18017004235ea314cfdd0c513dbe23d806906ca3dba60dcc1b0389419610089eea0c71b9c75d50618df61b9c3eb47678dd21d9c3bc900707951c063808774a0bf1e1c00b8dee898b04bc2624e1f88ee11e41da83c10cf616d475a85670b2a195470f505d899e0d5a104c5af079a1de46748cbf0411416e100865b8cb63ad282cc08900b1)))) (q (q (ReplayFast.packedGroup 6 0x8ac1a2825f046e09dc2bcc1b7133d09de13b8459836e267213bc277036e253a13bc277074508de4e789d112b208dc25082778bba1f9c3f087cd0faa06dc4cd86990a8e116432385b30c2e15bc3414153824e02ac03f82f305ea0b9417b82a712ee25e44b2894b053e17844b0815304be25d42bc82770fbd054e2f08961129625944bc897706b20c9c4bd868d17ae422c0a945e18646092c1ac42778ffe303418a818912f61ce421b827712da032449e4597864609341ac44c384be32f2250c29f0c150d1e1928c8a84ef0c9c25b868504e60afc0714275896e134a11bc5e10bba296a093c07f05960bd4345834d068e1b0c17b82e505e602ac22186af08b208dc4e7897513a6274430f81270fbe1282093c3190e8a1ffc0db8e791e6a19d44c180e5094615bc1398227128e061c0c7812712b20a7c39c423780fe0b2c17b82e505ea0bcc05584430d161b0c3578459046e25dc4bc897b0bba187c18c82750fbe1ffc33a8c0d0aea2584718897284eb181c4bb4237846e01fc16582f705ca0bd417980ab08861a2c36186af08b209dc4ea89b913b209d468b862306321ffc0db8675130e15d471889cc84ef187c2a3864704ea17744db423780fe0b2c17b82e505ea0bcc05584430d161b0c35784590fee1fe43f187cd04ee15e426183a3036e26147188236898701fc345844301560bd417b89d5098626e211bc2370746151c4e589d70aea16ca2bcc977074625e213bc7f10ffe0a9c03f82cb05ee0b9417a82f30156110c34583470d861abc22c857904ee25ec4a583191cea30542ba89728af325744ec8c150632188c33a8575139909de3f887ff00fe0b2c17b82e505ea0bcc05584430d161b0c35784590af2257c13b83191cea38c42ba89568af31fc43ff82a700fe0b2c17b82e505ea0bcc05584430d160d1c36186af08b230542bc89cb13ae0c642ba8e748af31fdc3f184a18bba181a22cc9651336267c4d08995133a151c30c827518ea191a13bc1b71299054e3ef8f4a816b0de428440ab889a02aa059c3270d0902ae03f837d04ee02d421e80b3089e02ac17a826f05e6054c0cecc571ef20d6a0a9c08b01263b3430086bf05e60bdc1a68345049609646348ebf00ba021c0ce8f9302a61162055c07f05ca0bd41be8601089e09dc21e80ab05e60c946358ebf00ce3b3402e8083010a26ac250834d04b231a40ce803302a6165c13984670bb211e483e84be8943024c7bc83a487d30c9c354835886fb0df405a827686fb0df403f82f305ea26b413b437d894209dc03f826f07d215e417982f505ee0df430e8b6916da18f44e4461d869a2d245b48ae303c225c21bec277016601fc137861d06fa0fa42bc876b16823ae45ad476b8af20fa403f827704de2d0a250c4a1163519de1a28bd687d30a9c07187730c3a15e403f82f305ea02cc137854507d20df44b489711d9225aa2a2c25903610fa630e80b306fa01fc13787730af20bcc17a82f707d2097c57189690a8a25c21f4c61d00fe02843b9876b05e60bd417282f7054e01c44bb896912e225e44b589651042252c36d85df06da150c30f829f12ea182c65e87df0fc225ec3ff8c970d1a0c6433b8e751f9e0fa23b9c57900fe09dc13781db17751dae03f8fbb069a1f4230ec61d089601fc15380e304de096417982f512de26f44aa86b982b62b8a30ec07f05e60bd430e80750125187615380b301c5165e81a82bf1b050ede1db83b10069128603f82f3054e038c728809300fe0bdc17a82f30942110c82282a701c60b946f08e51099609cc1a2808b0496021c02e8ebe894301fc17a82f7054e128405a80e28af301fc17b82f30ada0a9c12f809318ae038a057c3b30ad501fe153807f015e0a141a84349906a317c01a430b905620b401a40af815e01fc04942d7933a275416b897684eb17842f389d4815f266405741a799020a7c0c481a6818708b44bf40af815e01fc486835704ea030c35a8bdc84eb1ae43b984a0818702bc1a4807f06ae1a2c13b8e51121a165c1858f57018613442508997138a05bc311827489870a7c4fc4275938a26044da89c1137e25542f085790ffa3d3a0d9c077012102be03f8357054e01fc0d98597054e24343b580af0c3a0c941a48f5700fe0cd441782750986107c21d83a5135509d6153890d015e187413a80d90f3509d630e8dab04ea3cc42e880910fba3af2417c44b086e1b0404887dd074a269c4d989b112a2250c84c89a88f371e6c412c0590121066e4cb819b138502be05781148ed72664412439d8ed60e72412c0c30b2e0c941538f5b01c51e6e5ec8beb17ce1e6c5f7481da0b2024230eced91c263de22cbc2a700fe0d421a4c07f054e0c8c1a841bd83ae06f2139c325027501fe12f807e83370b5c4b740f380c60ef430e407f854e01fc4cc8f4104ee24347d68d3704e6264c06180f3038e40a40e39013167e424c5a1819a81e703cc225899904a625ba0cac699138501fe079807f02d70d941b183a080ff05ac7698277064a264c09d80c30156266463583c301e6019c03f843b121a0a9c0ca908d069105ae125890d045626640ab882501e609cc13b807f04b220bc21d844b0c0a20747b6816b029e20ec7ab908f128a130c0eb8b6480ff096403f82531a0501fe12580f30876112c4cc827300fe0a141928327128a130c12f808b0fba31942cb8bf70a0e) (q (ReplayFast.packedGroup 6 0x318a4f4c36906ca27a252bc869123641cc4534a558646089c14083589217242c489868d121d294e1b483650b1a304a528cb2f06ca271463488c3117e0e0c21a88ba949f243c34889129417282c4874a4d85423e62525c92f0d2224b251fc33318a128d65978a0b0d361a444f9892e94572cbc46588c90d1a23344f988be9437219415588c693b33e544ec4a0b8d36242a4fcc6371dfa253a4f4c58b0a390d4e14083528c4b18943a7459f87660eac2e482ab0b2e167a1f6c293014a0fb24f1c8db11ba1a3447046f78dee22124e8c9d110d127661b483630066007c74389d78be6142244acf9502f5224644888930d3222524eac363160d273e4e7892293a3216434d8866939f248434d88c287430e841d289cd916e236c34d88dc93970ecc1d882af20a60d524e2c9c51252249c34d88c69393242c4878699120d20e641f88390d3220f24e3c9c70d2e1a7449849c792561a4449449c5938a232c34c88c8938b1a7c34e892c938714fc7b249b98df61c7c80049b7857603aa4dac6e70eca401a0c8c1910a4926ce1558ca6936316ac7e34951876607dc4a840a9808202a24d7c3c300ce11e47be49ad850632da4d4c3fd1d8d269e03484751b5126867ca8e869333250c3bc4763833231942ca44f789ee012c02384ff09ca2c6c5448b070ec62aea1d6c017003610741ef83ad0725155e23b8efc89ef266400f80190aae26841dc84f70bf2346a4d0c3bf09fe011c2728a89074a36745834999808e022a49bc95506f5237e8378cd08ee313543b847e3814a260a2e4c2ab04b632f20adc15b0a9217947a887e70fc21ec43ea84f30b923d32336c62b0cd91bde44a869b1125131623d83c309891ad60658333096e04ec6318de109a50fb61e887e30dee0fb2121c2430d6a1ff2123c323048d1cce2f4815904ce1ccc4cc46b58d82294217ac2f518fd183e35a87fc8b9f1a7411d8342848717dc50d85f5149a17c452b860f0c22173c46f8a3504860b2c16a8a2b06420d5246fc5f71436173c49b85f5149a02942f98a530be2295c0a08e730e5a1cd436b8c530f12237a2e7c44d14a1090e1218a0b0bee286c2f98a5314ae179c49b80a5052609a439687350dae314c3c485cf11bf237c21a8a5091bf24dc2f388df149e0f440638c171daa135c22e8d8d095d173e62985f714360a4c2e7897d14aa294421a8a4f1952038c1c081870a41090e3e88323055e1ff42f9824313c6091e12383588487294c1918a1b033e0574571817d04860d6217fc5631a3d05be17f816e933f0c3c1a1499d82b231ea4cdcf950ad926661168f468d7f17cc35f49959d1e01c24c9cdbf072d26262fa87fc930f09f43ca8418930b3744043498385263d124bdcc271e891ab612f86ad12f6260c10085c49307097c049497f84be0abc65e497d831a038a4bdc6ad1d810c5e0628316833316540cc859a92ef13fc2b344df89be14841b480348ae711746e38e9d0ae615c403e8f25095d25d674d83cc92e70c3c0c48297035125be065827287e319642dd81f31dc215a47ec84fd1b360fc4720496d8a123eba4b5cee71bf1049e332812687f311cc313849e824f3c9c1fc812692d313942e3496594c6299434d8a388d8f162c363495f9dde3234755461d87c218724aeca6b14da1a6c51f495b8b6e39ba4acc28304fe04fa077c27f050603bc09d49578cca049a4aace1d1ab9254e15182ab030125463af8568929f1d7c0fe80ae8c97192c32a874e905f112445b475f8ca219843a74759874e152a379c33b134507260e4882e8153025423183e51aea1d643af8c1f0de630f4054494d808a03fc4a3c9410121251608281f51ef11e7601e86651e4e15940e38d9e8c3706342bf8c0a89af179430d84d70b951d761f2835f09121e643ce873f0eba149c6b18d30928733a43b68e61091525060fc80748f8311743e0493d88f603da486c21503aa37ca41dc52903b608543e78005000230cc705477b85f20d52206c75d0ef639f21fcc3b5081a0fe241bc0630a360e5241acc3908e611c46fa8d4e878f34041e3482f841e374a415c52d03b23432402c5310b6e3f5a3f8c311184e1fc23fec2af0c291fe61aa8f33064203e23f8c5e905b6099a18fc49309a509c617a8fa0838312a418f827103821e5440242a98bee0aa23f1c0c701b91e6e06383d1014a105c63380dc8ee718b464c8568892f36ac27f8d7107ee125c7b5476b87c241aa33bc20102221994833461d89ca0dca303c2150076074c3e7457988ba1b922a2c4cf19b10df63398f9085e7291c83a8a4a84ef0e7c818419d897a0ccc06a86850baa10a2071c31b018a1ce2055c4fb1b9901fe153807f05ea0bcc1be80e304de02ac0ce8092815701fc17282f505e602ac1258276894312e468744599ee2182a0cac9c1032a26fa13bc96f132e06dc4c042378c6e1d3a055c37d015605cc2a2415384b6329a093d01b1e4d02ae05582a7024e1782055c15300fe0bd411b894d00fe0bdc17a898705ca25f430f80ab130a177409382cb054e12843f087d504ee08ac1ac83271312073c346864684ef01fc17a80ab130a0bdc4c385dd024e321417b82f5130e061c7ab89890d1a19dc75f423782a6049c22180ab00fe0bcc17a82e505ee0a9c11b8359064e1164116895b12ba253c4af82770bba422c68b445997ae116413bc5790d1a06dc4d042378596) (ReplayFast.packedGroup 6 0xec41b382ab04b606bc2e2835906ae0c844fc431f830a02c44658b2f0ce20954493836906ca1484154c2850502322a14cc0b111963c8c41f42558d261a3c49641858ce22cbc14c818504aa110415480bb063e229c4ea8365086a112422688fb11ba20641b68293123631a417689228177110405d431f965e1a3c0c2825508820aa44ea8365114610d4224844d11ee236440a8917052631a448f82ed87061e6a154c8ef0d1e23aa12ac90f0d1e241a0c2c255030a11244874185865a09540c288dc84ab0cb414c867104aa23fc22080bb089a0cb44508441003e00c405f844111ce204c0528aba84ab2cbc1968299055e19c41d983b106c6007c1d5803104aa113c2248445102210e43e888e5093223cc25f889f017e02945cb8b950ce612a431e8d0b1736212c419856b0b6e3c8212ac299055209544c488e484ab0a6433884410176110444e82af05da055c0af815d10ea217412a8ca685db110400f832d00660bb442e825b15c6060c791883085db2274019801f033e0602154c619053227541b682ed11a502ee1d983b1003e00c422685f70e9e18dc19082e51cee02ec15442ed93aa0db41f085e5065a2cbc1b1801f006211343e88435101a226c05f88d1014a0f44176878b0b963b5427584e70c82342c571894f171d0bb614989d506da1b5c7a487e310e60b2c53542998ce202c44ea8b2f11962d6c3478441118e22e4147c32d089223041b688b6816327545978335016219c43488b5b1496271c2248441065a2374477836d1235061e597836906ca061c29289cf031a0e0c37b841909463cea058c0b1165e0cd41d041a9938a062c0c489cf14a61bda058c0b112622cbc1b4836706ca0a3c7ca85f318d20cb44348c5d12462d0c49482970476062c4598435089a0c3447d8819018e06a2147c0b112362754487844911ba0db422088ee845f229c48d8033003e21a40c0c18120e506163e8891b13aa00cc00f836d11de17d4643818114ad02c659780b1045e06145278b4320ee17346438502830b08bc05889d508820a3c176844914a60d2421a83310b1e41dc4f986870b9a185c31884a3089a321c0c282990622148c42e88e9101e0c7c471452386da218448a881311ea0c7e14b818b018e0e0c4c3418590b6233c46a880d11a222b446b82970316179c06383d1061a0612176c28f165e1a744ea8917063d0a3e597869d06d20d9c1b28f950be631a4226832d138e23ac4328815123e10d462e85e7052e062c47b88af018e0c3416887390e5a32bc3e888a2845f02c459789d505da0a3c2208523045e271c224832d069108be597869d13aa0ecc1d58365086a27cc5fb8617089a11241178c69065a1662117c56f045e236442d88cf11aa23442c585e707a2263446b422f8a920db44468861102608bc47a45499112217440788e3045f08bc06389728a4727547ca844906922fdc2e68c868693238448e836d11e10a3e59789d506d20d94527888b033a0c3c47983491f2a1f446438cab11fe227c2fa8901051e23940c6836d11a6113c40880c71dd90d26597850316850bb60588b2f05da2d0c445884b0692140e28188ff065b0cb44ec450389ca217c019801f0fa20604839889e86930c3c4ea836906ca3e543e88c87195623fc44f85f512020a3c472818d06da234c227852310210bb605889d506d20d941a4844905da071c4ec80af0882140c3e88cab089a1a0c2a48edd110e211c46b889b101a0634147815f018a1fc2341c8e7111a213448a88a110260c3c0c6828f0a4739cc0628c268a070d2417680b1089227541b287d10b120b7442d888711360a5c399434981622cbc34e884f089a050440a431f88922362176c0b113aa00cc00f8027006211241768823105a0cb41a4836d088220c2176c0b10892009c1d58087063e0bb4439432d8abe140a18fc36306ca0e9214cc84d06da212210cc36906ca235c655885a81632cbc34d8335004e0eac41e89c51416292c0588851043222c43188c63065a41dc25986830dee021c47c858b0192273c0c6829910fa0bb612b8073011d0a6619a8a4b065a18c44e2869b0fb60b241768105114a0a3c3f88159195a274210ccb2f0d362cbc14c8219165e0cd44e2824f0b85086619a821913890a665258335138a163c10cc6f7043206dc43e421984ae01cc04940b1965e292c5058335138a1a6c1b28333146a296c25b819d1ce215bc2c788b10d0a23e44e786f7140e187c168818d0162086440b8299018e1ce43a1872d036e21f4291831f11d9148e34d83630bce0f442e58e7309aa229448c81771f5508665978335138a282c52584b7066639c44e7818d1826032c072813f057a01dc3a48ca30a46274411782188163063425b8b2f0d36296c45882d1146a163c5038365033a23e405886b5165e1a6c47685e70142063440b8299018e1b4c64b8c9b1da902c605080b1016e205c49a88a5018e25ea609c333210d2fde1998f6097bb0db447f4917922e0db44754bbb8c0610425adca4f117d2d462f886249687243c34e89069497292c34d86951261140e1b483630a052256019801f112a060a1d0c36306ca0e825a0c6010a152cfe1b48363167d140e2f98502967f17cc2854927924e24ac346892885ef0bdc6214b3d803e094c03a4a7190fe21ee43e869910f529b643b885f1116227c399890e94d709541ab4a5b896e))) (q (ReplayFast.packedGroup 6 0xa04193908914d9028605a8b2f014a021c48586ad1391021e0b580a506c60d9404383a511b5021e05a8b2f018e029404380a1064e02c42ee8699015e08ac05b8355059602ec432829f0186178444840c3965e094c43d8733036e228c14c88ae817702d412c80ae816f0da41b28a1b190a06240c588910b26247a057cb2f0d3202d406380a501420c9c058835706b20b2c1518a1b114631f453882f91071028649786991255021e05280b5018e27541b48365010e0aac12d85c91956091c1ac892f124a225c1928321045e17740c68853116a02841a4860311520a546a280c28143096c155815309fa1712043c0a5016a02bc4f4808710ce218c12f85dd064e0d8c1b38cbd135a0d5c05b828d055a0a8c16588551012215c0c6860b0fbe1f84071872f1086260c65784b717ee028442e813b0b9a207c0848410810f021c15684c2810f27a40438817053a097c65e8357016e0a8c1658893114a1ccc356887c810f007c01383ab0176081c12f83570d5a024c04889ef04ea021a05dc5dd017608ac126888f0316321205dccbd06ae0a8c16580b7110631f443682f9104d02de65e8281064e4222057c0af014a02d4063892f10d602dc45480bb112e09341ab82cb18fa220417c88408177031c05780a5125e17744ea886b03123214115822d1102024c2af881c816f02d41d983b10532180411b40af814a02d406389d5015e24bc1a4891d10d6177405b8597112e062405d88a90c0608bc1ac822b190902ee0ae80bb0187110c40d40bb834e293205bc91d10d600cc00f82a312a641cc45440af816e02d44ea86ad012602bc40e40b784be02d2052c0b5018e275415780a5088202dc196844909860d2205bc0a5088202d415780c713aa02dc4e58355064e1d3c2f98449069102de0528449014a110405a80c713aa0d9405b80bb04860d2447888a91f2a31a421a844d10d6249447e881b05220bb205bc2cb014a110405a82af13aa0c9c1f4895104b2030c59e80731cee178444a8b3f016d030e05a82cb055e0fa412c80b5055e0fa4052844113aa0ec401383ab06ca17840458253010e27cc25b8f6309a631a424f8271016f030c064836d10e6221c42d80b711350326446886110f202dc45040c390ba222443a80b71139029605a89890186029446980b5055e031c48983e9064e0d544a8803301922cfc0f78f951e0622542f982f5106503264ea8bdd11c902962278445014a1f4444f40a584c602d41578b2f018e030c48983e9064e0d544a883b1003e00c424c80bf11ca20440528b950c7a20cc3bd8877112a2cfc5c4815f11fd030e05a80c712fe244a05bc2910e6502d605888bf016e02c405a8899105e02c406184351176110445c89d506da23047ca8a5110b21134148879b1015030e22088b9051e275205bc0b1016a22642f480c7119a2cbc1b38365138a232414a88bf016e318c45582d5018622ec0ce8429086e21142158287101622e43438e71195e163c4e7872d12fa1bda061cb2f0162031c46680b5113217a44e288c9052a22fc05b8c6311560b5430f80c9018628ac609858f01ca1bdc18a84590579030e06480b111922cbc06388cd016a22642f489c5052a22fc05b8c6311560b5406189cd108a110c45c89e9139e0e0c3c68ca8819302c406388cd016a22642f488c9052a22fc05b8c6311560b540618da51172134c2498828818710cc26988bb0906112c21f880b117202946578ed50f121cd205bc0b1165e232445f80b511320a542f480c7119a128c25984b71176211406480c311560b5405b880b02e627340c38c170309061e05888c9052a1e3c3978caf030b10fc45c41738162232414a80c3115605cc3ca87e91cf505ce05888c901922cbc4e280c7119a10641c188c31a8a162c0c340c3819202c459789c5018e23341b483670c6231746fe90770ade162c37b89cf0636063439e827d0f6e1e546058c17118217fc45c40b78162031c46688c9117e12cc45d84b7108a032425180b511320a542218911117102d605887d11192177445f8829165e02d40b589cc816b02c405b88b911922cbc4e280c7119a27541b4801f07320db44608601016a055c0bb817310e2274406181a9110a3b5c2c7822b0b8502de1b18367016e124c5dd40c781622cbc338818504aa249c0d7868d11920aa4597868d04be031c1ab82e71079031e597868d04be0d5c06382f91079031e597868d1162097c4d688a505aa0c642f4861906ce0d9443e82e511260c8c529859712420a0414682ab055a099c1138867102e1cb42b7818b0ffe19e439c84a3018e10a447c42e5965e1a3443e81b71161099e14682ab04ce056443342a9830a02c459781af0d1a23243388255124e3254597868d10790a66151832105ca0d520d7cb2f030a19c412a89270162232c0d78c95165e06143388255124e02c446581af0546242c154829907620eac24f84d308660d1c26442a9853223bc05888cb035e2cbc0c2867113aa278c1b6891b0c0208bc73b883e8533061405888cb165e19c412a892704be19c405888cb035e180c7c1822f87660ec41908236835f02c44658b2f030a19c412a8927045e0aa40d7422f863e248c4538185125a2cbc3388255124e0d8c434822f03160a640ab815906b6157c43f4299914e178c4348ae31dae3ecc1158298835f02c44658b2f030a19c412a89270766) (q (ReplayFast.packedGroup 6 0x4fe1cd8aea8207007c0818475013236c46fd8ce3008a377424e8e29096a25646cb813e82bf38f47cf415b850a057434440ef87323b32072c13b1309033636386cc8197044432e401f803e2752058c1230ae5021e73e8769071501fe5fd8b810afa3012019c327055e1aa41aa403195a62c747748aa4803f05ac00f402d87362c3a013c1050b01007e00f83650b11007e469817311b200b404388db016223843498b2f003e0a6c1508295116e203444d86bb088601fc46e88cf019a032c46881c1108d007e46d88d911c21a4c5978033003e009c01880e5116e096435d82ab11ba177430c86090fbe1f843ff87d5181a221c19183510596191c2a3887305f20c2a072c8db11b223843498b2f06d20d9c19a86c50c1a1f7c3f087eb0f661d143ff872f18de039407788ad0c56056c133889a82b703bc456862b059623841d98033003e009c1d5803105b20c2c439849505e20bfc2cd888711aa064430d88d681df0b34167889b02de21ca072c3130d260d0c1198239110e21cc0b782f1113622b42f18f4304d2188c79a82bd0cea3c6468c8dfe816305cc46c802d010e236c019801f004e00c40ad868b0d461abc46e88b70bba0a6c30487df0fd61d14637815f01620a0c13f82a50562226c40682db0282211c18584b701de04ec45680e50c3e0c3415e415f845609441248873110e0b744cf40b182e62364016808711b6056c35788b707660da41d58365016232ac62688d7031e166444382330aee2f52058c08711b605cc46c802d02b61abc45b829b0d461a2c05888cf11ba177446c83b306d20d8c30487df0fce1ecc3d8815f11aa17fc627850902e215a20afc36506d232ac46b85431eaa303c44381571d0902c640688b707c2050422b80b1108d056e597869f116e0964636408782b62384353808716a223720adc02d0566056c46e86b318c1056e0b983b3005a19c446c863903ce23542b28543033100b60b988d906ca216c0ad88db02be2374043868b0d821a9c45b88e1052e08ec189825b005a235c2ba818b1cea2ff473e880110061de438b87cd0eb6069471985b282bf056c46d817311b21acc5978b5111c21a5c0af88b682b7216c0b988d90066007c0c288d502b6237410c8b2f0d3e1a4c45b88e1064e0bdc0c0889a8433236434586a31ea2238412d87df048e235a0adc8d502e623641d98639010e1a641d185430aca1fac63781990d5e22dc5db815b044e226c43988ad05d61f6a0ccc8d911c2096c01688d70aea30220c2c18502e6236459780870d26237447085f90c4906160b988d910b6061445b86bb0d5e237447083a30fbe1ffc6068887049605cc1d98033003e009c0188091012601642b4807306150616345885b053e05cc46c836906ce08ec0c288dd0bf21a8c47083130c1a1fac63783430c96176432682cb0bf2086444d81990cda21cc16788ac84330b2c2fc82cd05b222b443985630cd9061619a868b0c0a2364019801f004e00c431c83a30d8a1fac6378227115a18c4121889b05b61d4c4ce831110e60c2c42382ef058905ce0c2885b0432236c14f81730d161b0c35b86ab116e237447083130bba18243ef87e70fc21fac3ff87190faa31bc79c8e75045e23541388262845f15bc30c88db0bba1a2c42d829f0b420d74117823511ae15ec2df853d0f82191211ac56f06d20d9428e4173830a086446d808711ba05cc11a856118f108d642d88d50066007c0bf86b910e508be1278257110e263c439421990b60da41b386bd010e23742f885d90c5622b410c88b7045e093c12b8887036e21ca117c08711ba0da41b385f10bb218ac45685c50ac21d7c4398235059e2ef210cc01f04be0d5c04982fd05f601d20c2c18511b61af4358808711b906161b48365195609740c2808711ba05cc46a8219116e0d5c2cf875f0b8108662ef808711ba2cbc0cf821904ba0a6c34a860b11c21f7c3f086a10c4a1ecc39788870bfa063444d8c0b0bda15bc43985610b8106160cf82190d161b0c35b86ab116e2374470829b0bba186418986090fbe1ffc79c8675045e15bc4438185108e12a4468843702822032138c5a102e6237404385dd0d161b0c35588b711c208d430c831310e6157c0cc889b1e9e0b6c65c89910fbe1ef43ff85290ce9098e1a182dd05b621cc44d855f033105ce35b85f90aba098c597862511c21a5445b825f02e6024c789835684cf17f42ec426386d20d8c2ae850a84b70da41b2802d0a3909567f08fe517a509361c38b2a848f1ecc2ba8cce833305dc123402d8766007c0168027075600c41b2819909be1652123c36906c62d02121c36906ce413a077c4b701dd08de2d5805921222f120c8c36906ca0642117c57f1d0502c6058836706ca035421484cf1e5d02c605880871195079e1d9836906c6079c2f98171212d08a66378342844f0a5c18682d10b9d079e1b4836313ad02ee23880ba816f00fc05b41af876a397a0d4c1cb1c19069e1498cae833b0b7450840af8d2e02ba0c4c4cb2045061e0228c2a830b092411441738d7619aa0afc5f10c1d05761de8836810f18e40434153877a33ea064c5a518a9031e2388fa6818701dc80140bb8baa106a05bc1e70e1902d60278e3e815f168453a40a586c21ed2050c1d71849021e05a8b2f014a021c4e4825f014202d459780a5010e272448585c9197a0a8c1ab82cb051a) (ReplayFast.packedGroup 6 0xe645918ad108d233d41e442e3880236cc728836115922c1423482e315ea07d45778cf51d550b8e2008db3159239440e38d3284873aac67c84a4836714f403282911962132c29385370a72328424d8de91cae18e42828ed917262f6438e814b03aa099417181c2802b2e4c5d28bd90e3a02540a581d5002906360c682431656019429882971646403c37486fb036616dc7eb898b157637fc56842a799423902121c18d00ee2cac0868045128d06360c68243165509a60448aa284872a8c1218b06831b0e6c0c682eb0427019414b8abb15462c8c14d83c908ea1de456881e18df637fa0c6c401021a32c46d9804516562b445918c5712822bf437c8aee8303102c0f04087810e01740c68181165a24345714181965a0604551850715dd078629485a504260f320c0cb2d15c616940f08b0700923d7c1fe837f073213940c042138ef232fc052845b014d06360908086830b08ac41241218736010e571804309e23e72043c0871655038e76f8ad2810f01741538ae3010e2cb407182e5160e2cbc7af906d07322b443f98e431dbd038e5968aef0426038c374408795c6021c02b82690309021e1cd80572106010c7568e7d010e04843bc87770eb61b9c3b2836f06e2308c24684eb031a305c3c9851485d741645c0418f831e0162040c08117ae0cf45de42698736103413442a7854e2b8a172c4d10cb207e42dd8fd90ad20b462078498854f0a9c1688089154d0b7659682d18a0e2a8a153cb2d054e2bba163c6ff1a4d0abe32f83fe817711bc03282750176366a134c6650402419408880370aa905ae2d6863d1e5a0f3202ec05d02d62a2212ec52d03b20b42105c269079905ae5718b1b041601dc02b8b2b055e00445838ad1059e2bf40f4816b165e0824577890d0a5a2cb416382d10b722c8c1cc867b04ba0f22105cae316562a8c105820905b5082e10582db81122bba105c3610b5e3aac1058778855f41fc15742d18c8601247cb837b07c213943d08cc8859f2514048425d84ba1dda163c36108ba38b4807420b8e3e32fc0f0814b0a5a30a41f58fe91c223a4471a84e909de18ec105845f0e95095e07f80991bf60a3a0c7c5071661017658d805d031e2a220b0c3e1073205820c7c1f900ca0d840c785b7011235a42728ae3055e2c1c55189551646117412b900e855f0e6c73e80431f11063e571818f01122cb45838aa300ae068c1cc8dcb157614ec5688945030b061457e41a38792064e3bb86e71c0d063e1cd8ea301122a8c0a3cabb1dd2253456840c587820a4c0d140818676337a02ec0c5055e2a24583804900ba080462b905b0b02041458d8aef00ca14c45978abb15a216c41e6877919d21bec0c78dff12aa2c8a02ec09115c62c1c02480650a620f1414d845b1636051c2da82c707320f243bc8ce91b2613d43b181930c5e37d41ee803500ba31940408598858f14c47cb872508060fcc27a8d4b0ec5051e1638aef06c22bf45978abb029616c40a383cc858f3d641cc83c90ef233a4162c48b05672bf43208b2e83470f0461a8274834301cc4fb41618c7238ea0a3c26503ba0cec01f87790f0233a4385874d0eda1c24244848b02ca05841708785028e0f8c26b81a303420c5a157caef15c62cb4153d0570ef2038e38f8f18818b031404980e3163608467518aba81c708445778c570ade0e6c58d8e7d0ef233a43ad837106de13940718afd15460a6c22d848b0c7219047048b2e8467061c68282a71e7d08460218ae281c739f43bb87650dce0e6c02b90831a5e308c74c821109190316062804300822b645738aad14fa16ac4d88c570efe2b6c06ec72907a903161cd82af1cfa1de43ad837106de13940628aef0b420f8473e87810e121de467483610b562a347588c5715fe0cec0a380d9030e2b542318e350916149c11940c5855e39f43bc871f1d462b8c0628abf1e322aba062ce7d0ef21c7c0628a7f1e322a32062ce7d0f021c243bf87290ef21c7c7518aef18ae3c6457f833b1e2a3c7c3c281470346068407180c50dea0372157c2af05632f342d58c02855f3f1c3bc871f15be2c7c78c8aec855716dc15542ad83ae01c20d2c1a519b50aae0fb86511cdd0aa62bc8f650a7e0f32152c5ad1f69007e00f89ae8543007c6c2429f803e0fe2069c01f01a50a7600f8e228537007c61c4299803e36d214bc01f204d05e600f8178852b007c6c84293803e189a148c01f1cd10a3e00f8ddc84fb007c6184169803e05a213ac01f077100d600f803484e316bc06f42698f7620aa133c2070379098e0e88d428407080c2b3425d988a1d946a687151d3108d629681d104690276083809d1cb1096e7038e431ecd084677182110f26302a12bc9430dd109467cf86411e1d093e6aa8d3a848f40b47484243803e20d211dc635058d08e60098fe2846b1c4473f42338c721592117c1f513dd06160e88184844f074473f42198e4a10fc76c41e78d4a39b20e0cde3130906961da83da833311bc729419199a6102c08687ed06ea41a20c7ced907c240ea072c01f1ad2256c0338221078a2c0c61c89550c4e31946fa828905020a1423e80e4831716b41e64185842a30cc6a14181a05e0f2a026c01f0132013401a4173942a288434a8a2282e3118c65a416b8c7a16b40b583e102de153c1d383cd19fe121a0b7c7bf19ed05ae2d68f971db20e6427285531ffd))))) (q (q (q (ReplayFast.packedGroup 6 0x5603f803f08ea019404883c504ea14e400a8f1d08ea0ff404e8966802b01fc1c08014812b117478783cc807f00fc568406b9bfe3adc1e7405d9a522caa01fc07f007e09a476f86e90df604741c0806b010e3c74053809501ce0aec57e403f95de2b4401f85af01760f2c3bf87290ef21d3438f8cbf00fe0e0403580871e3a2bf41c0806b010e012402e40bb80fe073c01f85af07961ddc373877f0e521de43a6871f197e3c742d7853d045602ec5648ac700b21e0c1068a9281773c741158edf017614f457a8059153102ee023805d8b5e0cec12081e3033e30a415d84e51d22335c170403f95a201fc01f81cf092e2caa01fc07f00ba073c11580bb031e00fc1098f1d165a0f4c57e40bb80ba029c0e78b8116f208ac0ff807f1e3a01040bb8fc71f1e3ef43bc84e507c21bec38f8dff030206a415783ef01760ebc6c441a996fe06a45ef418180ca0a5c5be41778b5616c45c181ff19ce2e12053c03f1575017660c8ede807f01ac1c0807f00ba3ec403f80a707320e6c1c0806b00ba05dc1188e5103e2334c658803e82ef04346d58cd317dd029e03f862103f6029c03f8e51021a0114032820904b6102c3f682430112060457983c5053e073c0bb90490a01090e03f810d00d60e04121809084b70e0403f810d00d6090c5744209841201fc086806b07022094121c723010d07ee053820900fe39440e3804515e22b4c117808917c22a9408e8edf057603ac37440a780fe18840fd85af07961de465f85af00fe0d842968e1108b6100405341fb8412073c1188be100fe2b4c37c81fa846f0e04043420980fe04346d581cf80d60e0402e41bf83ea042c7bc407f80d60e0403f40bd817a389a0d1c3c1034506ce23c827483270f0c66641619d56063a0a3c77f0e522bbc02c8f1d028e2bd419d85a71615051e5f0833b17c20bb411b8fee814b0ccc717407f810e02945448b1b00fe051c02b801100ee05840c983c915a20e64167825d15f9064e2968057002201dc3bc877719d21c7c37387650326190c0ec825d199213841cc871283272b441678afc82c3015c0088361074a0f2469787790236384422d825a828f09a458d807f028e05841cc872509ca1f0a0b0c3c915de0d843bc852d1c6a08241588afc828f0e9458d807f160e14f40a3836107921de4708845f08c214b471a87770eca1c7c65f85af041230a41f581cf09da12147de800500023a440df838b062a3cf43b88746828f016454b407f832606cc03f8161165501fe0c981b300ee051c5f7839b1d4601fc7568ee91732046c7278bb0828f064c0d98077028d084623d8d56836701dc60081b317ce36bc04841b380ae0e6c8418bff05322ea408e8eac834711e429c827483272c6c0c981a31702058629884ff1a2235c40b08f6a8347064c58d81471701064e58d8193165614c414d81ff1a2235c44bb845b07320f842d083c683272c6c1d2808907921de4674818f053607fc22d848b0c723ad40c98c570421064e1e4877919d20a6c22d82c4831f01645f740a5810e063c0d180a51672064c5b540a5814a06cc0dacb2d0327064c77b41b386c22e0c5bd85a501920f345b8877920aa33a465f8b75036a1dac66440a59546015c0d9801104863bdc3bb86e71c2e046c3bc80a508b6015c008825b95a23934108c211160d090e02b8bf105c62ecc1cd8ea31d5a420c5cd811b0f8e301a0d9cbe718060e6c12d41a3831e021c0d9824316d22dac59c8d110732068a121c087031e06cc5b58b591672064c73e41b38366090c58d41b383660bbc0a38bef073601fa177c1b316f62ffc2608be683672c6c0d98147960e2a8c1d28ea3028d0b8e5f88b8307363a8c7748b9b01fe2eca0d9caa516123ab41cd8ea3023600c47278abc831f0b8c043818f03662dac2838b6508ba2d2417b905685c7021c0c78b6103670d8458d81b3165a032477b877919d20bbc77a82e285df02245e7820917be415456741b396360bbc04482f103662f4c602905708ba0bde6c7877885e30bbc58d81b318110bbe58d8b2d160e39f45918edb0eed0bb602c8bf2831f021c544818f16360224577820905c70d845968afd01920ac682a8ad0836b190c3ac8c2c831f063c1e18067160e06d4121cb2b036734446b884ff07320f841f984031c76366c0d941b5808e30040ff8d7109fe06d41f98d61080610546bc8274836718e47b5418f9cfa1de43bf818f165a2c6c39487a90a0e3a8c55d8e2b0a5e0d840d982b11c6a2b542d58ac483671d6c38f839b02ae0d840d98e350eda2c7c576846d08d606a44fd8af90a22315c55b80411d5e0dc42f58d6c83672b3456a8ac51d462aac118819187aa2b1a043ca8900bb017400a8086831b01940c840eb8df61c7c07541218a6235da00ac18d0a7a04840d9807700ae2b8c00a8243020e11d4171804907fa0dfc67582cf093e143417642e397d60e948414243975a385c3738777048642147af4243975a385c374836117d62e942348e10807f2c1457a8ac904862bba00ac0570a7a01941b082911962132c29b85391942126c6f48e570a0a3b645c9803f002906ce0c681210a7a019457181b305c62c8c55183c5160e01247af83fd06fe2aec1cc83c90ef21bec6ff8ad1020e11d424f82750a6e1412176c4d10ccd0bae23a8065078a09d429b853907d632847c242e386c210046d982e31ebe) (q (ReplayFast.packedGroup 6 0x2a240fd81cd0076024c109c45d15f603b20e6ca89007607ec0498067077a14c42db8221160638bc3ee851b164612dc0978de3097612f40368ad1051a362c76686e10dba118c5838399187a1de437283cf045636740e681f704a61f6c08b89811346265c187875481db16dc11080ed0fb9082620984aa80431e1c1cf8017004224da101c00517e907ee0028b10809f1f940ae8423009d07c61e484ad0732104c3f241ef89a23c5a0f5c009184107960368e630db60e6470741e392b23cca0e6c4e51f3502f605e848107b203ca0ddcd310f3e34d20dac7d91d7506a622e8d010799069629883c11c3e09d20cfc021052d063e1498c7282ef250c382416584023c9a0b1c5650c3a12620aace8d19661642076c3c50236020c0b184ae81c70d0411f8ddb028902f6240815507ba00d205ac5d709021744284409f81360264240409d80d2026401a405d80d237dc13a4057809602fc82680bc809f055401a83dd013d007e14d801f0aad00fe2338efc800b06a402e803f0dbe2c6c00280e3036a02d200ac83b16590016002803f035201741cc804f1b91001600a80e300ae02d40b28abb007202740ed852d054a30845918005165e046c10381a481c706a4076803f00ba1b7c07182dc81db00fc0d4805d0dbe038c596818f15dd038e01f81a900ba03b458d80b507320594551840503b614b426384e500e21b8c36d87bf1eca15342d680e281db2c6c0b280b51576334436d8039013a0a9455180e386c22c8c597852d20f61cfc2318ad0816b00fc0d4805d07323444595405d81c601740e681eb00bb00fc0d4805d02ca02d472383c8816b05940bb81bb0ece02d40cf81a9007e0d847e680ed163906ee05a80e303c62cc205ac0e3033e05dc0d48165007e06ec1e585a11576334436d89b5016a2cc20ddc1650ef21ddc36e86e719a205dc0718e07157d038e1e481eb079200fc0d4819f1b5e06ec58e81770ef21ddc3738e170236079455e8ce301c5079636e8cd102c906ee01f819f035236bc0b283611c7203b607681bb00d22b4a0cfc19f03de07941e541ef833e07ae723816483c706a47e6803e833f0f240cf81a9007e35ac27f8b2a833f1de436e816519a21de436e81a902ca00fc0cf8070839b3d9c596417782ee0f220c0c069030105de3bc86dd02ca39140bb803f00ba06a20bbc1771c7206a401f816506c21b740e68aa5163a019c0ddc6dd19a22af40768ad303020ab45f041818132013c0f7826f03023f6c27c8e8081db1bec36e84631c6a01b403881bb000603b20e6c03f035213fc0b28cd103c606a20bbc1cd0dba1de41e581e5165605dc01f8d29035105de58d8b2b15de00fc0d48d7107c213fc0b281cd0dba1de43708c3d1d8a2cb45518531053636540bb41e58b5e2bba0cfc19f157907360e68e4502c9078e6b58aba839b059466880710352059401f819f039a2bc20cfc4ff1ad6067a0e9c5351941063e0c78164839f401459541b38b622cba0d4cb07201205920cfc1cd155d00160b287cf184600146a8418f839a01c436e877920ad060615f83fb1f8505de2b2856b0b42071c4ca4015802a024a0b8ca870b2229ea0b2c01515110586688843f1ae104862da812081cb184c36540878a6a06ca01fc381007e021a061c2b901f100fe8048ae303a6059458380c3007601bc01f8381163605840b8817715462cac57e850703ee039459641778dba1de436d803f2072062c5518b23165a2cbc110907b19b60694568852702361fd20b8c03f00762c6c0b0806f0dba1de41e48399059605c45518b2b1646141c6e58b2d05362aec679845b056631020b8c03b00de1b743bc86e1187a40e40c58643165a2cbc5518b231d3e41ec5684161807601bc36e877907920e6439d85a10dc230f4371870f0db639ac7b282a90c72149c0b08b2b1e522bf20b0cb2b1b9615940b08aba82cb030c01f8165160e2a8c0338507165a0f1411085b7052e0a6c7178b2308ea11cc238867115a237d47c887ed157505965958b0706c207ac73386e30db61b743df87790a5a1cfc22d818b07fa2cbc6ea86390aa2139476183c882c3139473f403f802a05845a49009007d05861c08161010d058e3388e2e82c32b8c01f839b03be330a0a3c5310405028e74e8fb6807f00fc577407f8c7233a4243403f846e2b8c6d386e30daa3c645968b07046e01fc57180a315de369c55186db00ce307c01f8b2b052e0a6c591847508e611c45688df50fda37fc55d403f9b4e1b8c1fe803b007e0e641bb84e502c5028e0518aee8177047c0b840a381762b8c6d386e1187a2a8c58d8b2b00ce0f142988d8b08b6051c1cc8dcb1576028c591848912aa34e20a3cae303be00ec66040a380ce14c41e28d8b08b6369c36e87790db61e94371870f03be00ec1b083811d4a0f341e483e10b420ddc27287630ce212ac0a5838502ca028c20440bb95c600ec4af40a78b620f3204ec45d0072334477d86e513861b6a03fc015204900fe0f28270802b0e0403f8015013a073c02381f11e360e9401f409d802a01fc02481cf03e23c6c820803e802b00541cd8b0707323d7c03f401595de027400a807f007e041c0e78dab0122051c0b0409d80fe00fc08381cf1b56005412a8d4f09ca2cac1e58779197e30a200ac07f007e024408381cf1b56016400a8b09007e024403f81070b5e0f2c3bc8cbf05d5) (ReplayFast.packedGroup 6 0x3712012c3bd0b6e011c0ff802500c205ec81082490cfa38ba062c03300ca36a4017804703fe36ac1de85311ed6359c2b38639052616d40b68d5b0cd231cc64e815d0bb63a040c18cf10266053c6268d150a62159c2da8c930b4200bc6b38157000a14f42b78091022a03c413e87dd09a6163406281530336065c0b982d9146d066e0a9819b09aa13cc3d78512833728b41698a1c832f072c5eb40c597be025457c40ad815a05e2025c02f00960ef429884fd02a20a840628293013e035c05f419580363caa0c7c68d14cd037e03480de82bb332c079843902b905b62b0818f02f9059e5138a1705aa290a01fc15d007d054e4f889eb059a27d20a6c3d907ae11520a3c0d1006903b61de80ed1d1104d64b2813514d21a7c51e41358d3a1a6451d4133877a162c2508396825704b4112411792ba41c45348691147503b6199832f0b3500ce0198092814b16dc1de821f011602943ee40e18442022a06bc3f51df9035680f8a6f14c61a5451c40d38b6e087c717867d18e102f605e89e7033a28641698a28815f291c1798a41015e1a6452440cf835a36fc0b440578b6e087c02b40bd866a284c4f340338066022a02bce2f064e098201fcfa51b7e1f92019c02f03e616dc1de815700ce017c11087dd1c5e0ccc3ed8057022e00fc019813b0506033c06a812b1d9a0e640768bdf01a62be2019c02f0b6e0ef41108e2f0fb61f7419987c903e608ac0ab83890cfe33cc09984b704c23b2c0198f5701ae356c05e80e117c503b64b180ed1d9d04ae0bc8c8f0ad903b6345822b12c60964352803301c30b7c16b89791296065c4b040d388ba08da01fc2210fba16dc1de8e2f066600bc3e481f300ce034c33f81c1007e3f7a069c04b066607cc09d80d31f9205b40b3856d03ce098202bc02f0b6e0ef41108e2f0fb61f7419987c903e636bc0978d1d025606b4130834f1d963d5c2698e6d02fa1394070814700ae0f8409a8b1b08ba03b47008488826b2a1c09a8b04828f04640cd413583ae0dca070c2210fba04bc6d78bdf15022bd41098af8817b04640ca406f80d609fc1908279061101ae1838305054609e2017c1fb00de00bc05e80e1012214c40b285a104024044332811118ae01946d484711f160ef414b806b07323be47669031052a108c2c686010fba09cc184406b96462b440358aba81c301bc01780bd00ca14c47c58297033d02f60328da9077a0a5c29885b703f2256c6738d130a3241e2055c6610ad5016e31a82c2809f0f840a3402f95c600145888b1b00de00bc02780ab012201bc017804f00b608042988065078209d423b845b0346315c02f814d1f7214642ec86610ad2168405e83ce815708042988065078209d414c85b70112256c33080c50a32165425c839101530e640548b1a80b701bc100805b1ed2024202dc53100ca0f0413a8477015635a2027c00516222c6c037802f00b6013c82d80651b52116c1008c570a622bbc59785b1079a02f63bc8ce90eb62c1c55d8d3107ca13947108486809f02441cf805f0092009c0328da918ae013a05acbcf171a3dcc5d0405b80ca36a41de905b040214c42db82ab1ad2256c83c86610a3214247e085d900920f5c05e838f1f2d00be0fd802f016a016c14c8aef15fa2a8c568820d06763c12054caa31dd22b4202dc02f1ed202d40178afd163601bc0328da908ee068c1de814d0a32176428d81b1026a0a64773841f0732016c5838ad101522aea02dc40700b60a2c308826d01c2115482e82b6805f00bc0a940f580be03d2017c02f016a067e57e8aef16461be456840f5a06210cc1cb402f877a01bc29881b300de02d4017835709a6020457e8aef03ba27d403986f2805f01bc0328da9033e02d40d8845b0a6216d407a802f0aca2c6c2728abb03762c1a07ac5b50a621eb403780651b52017c1de8eb50ace19547e084d91df23acc2ca859908721a9407a402f80ca36a403985b50a62158c32a802e833f03fc0cf404f877a013a05ec3bd017906ce02e8d58834b011407f8074833f017c1de819f1f823be4759843b085a061a0cfc47f08f6027c0228da1076e37ac2c14153816a024207ac05f1df2088c759842d0876108c119828b04f60ada017c3bd08fe19a47e087ad0a32138c6788599005e020c07a40b580de054c03283bd0a6216dc0fc8da91fb20a4c2b385f90cd20694044819f016a01946d483bd0a6216dc0fc8fd90526159c2fc8669034a12041eb8146833f3f642b385f908b6017407f80f104f6067c57a8b0515362acc091826503a2276a0cfcb1b0eba2aea0a9c065077a14c42db81f91b523f6414985670bf219a40d2808912823de466a8017016a17e41de8fc109b23acc4818cf10fde035407a4147873e3e5a090c5b7077a088411887dd1c5e0ccc73640df9f8236a2037c06f15c503360918dd880df00145888a890126037c01d81cd134e20140668121202601ba090c3991646067c7ea406f80de048436d40df81be400a090caa30fb22b4206fc1cd053603342398471028e00ec5838aef1bea077c09081b301bd051e0e680cd15de00ec29881df01be1b442d084e50f3a051a066c3bd0a6216dc0338b0304420a6c28c87dd08e20a546898d8102a617cc2b4825309a20332109c03d0425073657181cd163508c62db83bd046108de1e487fb01d908c6110829b0fba12ec71741cd8116))) (q (ReplayFast.packedGroup 6 0x48405f868b0032022c0fc877301e619cc09480f5067a057408f812313a6041c54940f581ea2a62079c3cd0ef21e043ad870901e62bfc0668aa681e707e41178111006e03ca0a0c33d02cd04ce3458150803f048405f80df0d1600645858673003e2d14048814d02520d5c0408a451ade27cc4ee87c5023e2e72094c16502220804099401f8032037c5858121003e141c044812916a9007e00c80df017e2c2c33981210d16055c0fc877302822bd419e815d0236167400f41578ce61a2c59b812302ae2d3419e80c502ba1c6c4f989dc82bb27840f18a4482af3f5c29382150dda36da0a7c019151905060fc8165022204ce29a85331942255a05fc0df0d1600642698133017e053c0a982cb15e619cc53380c50d0e35bc38d8681193205020a9c357010228e20a7c68b02a6053a0a6c68b029a2d145e3867314ce03143b982010101053634581530299054653380c50d0e35bc38d868119320cf40a0c337066628bc30b81350282277a0a6c08916b902fe345815702a602fa0a0c11f02820af400289390e8e10f4223879114be32a452c40bf95e624140a881f9017e05320a8c3cd0eee1b9c3bc8ce9120a2d8c59d81510146048c03e81f7037227f20abc68b1616054e33980ec8267037c00c85a902662bcc2d4814e82a32d8c80e8b52829f02245b541338b522c2c579835f0b5204cc0a6caff151a2c7c553833d03f211740918177028904ce0fb80bf951a2c7c62b80bf157d037e0908e9301bd04a61e68127877e017c339813281bf0484801801901be2f1c3398005079a2efc3bb805f077e04a206fc019161619cc28383cd0eee1e94580805f077e037c093858682671ddc094c0df0b0e1e94093c2070a1e1f747548396824316a408bc0191659045601e815e81eb0f343bb87a50dce0014339868b20c6048c786805513c201f425784b112b23ccc10b8465082e29143cb833f0e8503ce2108f3712ad03c663b80cc81db299c38d8c99014b029409a40e18af2079431c8f9281a708ac10780d31e7629141a9822b041e337450740df877e017c2d486730efe1ddc2c387a90f4a143c6938397074e082206bc7731409034e507871b1411033e2978215058e098a062ca670e3628e205fc45d0eb902f67928128816b1a3450140b3945e0b4c50f40ad941a08b44f240ab807a145a054c5b10b522f5202dc05b058201a413a40a58d0e1a0413f85cd0c2900a60148d10813f0eec2a2409b877e03d2026c069009901862f781a6804300846bd404b821e049a020c069053900be0ea8d32805712542694029888a35c200cc005162200a400c802f02a20ef4298802b18b6344a015c02f003200a4298802b1ed6024a015c02f02a213f468d802a805300640178d67005e13f40a883bd0a6227b43278d131a363bf465080291b0d007e00f8b77023a2e8a00fc123023e2dba00eca63031e299200cc01d0032010400f8531005e07f42b586510cc205442ec84770055007e0208019005e007c0484041803200bc02080651b52068c2ab8d6680830064118808a803300bc00e81fd0cb6134c00c4025808200f453c40198096009400c802f003a07f432d853100c201946d58c57012236a417e89ad1ed639bc27284ff09fa168435f809f0732026a04fd0311d9a16341ec87dd082225bc1c6409b879e1de437d809b1f1e000c0208aab1bae2ae204dcab315923dcc58240618126012e00c802f003a07f432d83bd0a6216dc15580b30496166a00cc02f003a07f432d84d3005e00740fe80250032196c597402b8a6234b414d8c58804b00bc00e81fd02a214c40348da908fa11fc7e08efd01550066012802f003a07f432d8531009615ac3308651013600646d4848107b203cc0a68c4d02fa0c046d5809280330064015873702fe3274736404b804a00bc00e83bd0a6202a4030865109ee157462f8efd1b520f741ec8d3d0122017c0768ecd02f23e8c2cd809f1b8a012a04fc08301aa113c04f85b101690186017801d03fa196c73780a51b5213f4012809100c2045c3e88615060609fc31a82c8815300bc00e81fd0cb602a43288efd18be36a41ec83d7073202b478584528153009400e80a918ae024a054c02f003a07f432d80a51b520e64012809100be3b341ec80d1090205e431a8302814b006401589a112110096017801d03fa196c269802f003a07f432d8025165d015e768848a804b00bc6b3801d05563bf401280651b520f5c1ec89ed18ae054427e80df03fa196c09080a5077a16dc06a8e6d050e015c651814c814b318415a80a908a5027e51c89df028224e2012c02f003a07f432d8b2f013e00bc2db8d67003a0aac77e88bd1b520f742db802f014a033c01240ad8732114204fc02f0b6e359c00e81fd0cb63e54012409b8fa2321c0be404794ce29943488a38806736fc70a828a804b03847fd401d805e031427e803300ca36a40ff8dab02a20ef4012809100be007c06f8115047600742da855d1926018405684d3017a011c08b8be280c3163c8238d0e808f39947ca8615032a33b200ec02f003e017c0328da9008e07fc1de85310ad203b4149809f01ae34f41db81790039009601780c509fa00cc6d5806502a20ef44f6829301be1764644811501360094135817901a636fa012c02f00ca011c27e83bd13da0a4c0a885d9013634f46d483d703fe02fc012816900ae) (q (ReplayFast.packedGroup 6 0x1c7da40f395fa312c56840ed95fa2b4462586da81d33dec03e40e3873e3b3421190311ed20efc03381f701c6037e1cf90311a7e1f7410d80de80ff07dc01d80e906ee16841f08d61079a362c2b5877908b601fa074c03b0d9d038e09d82850a3e13742eb8d8a807713ec01d40df988e13742b3405b858618cc02d405d9dee33fc664403b9b360172019cecd08261b8461e86db0f4a0a941df845d007600ac2bc8f7f1dea12ac2a3821b043a092c122853f024a39d4019873f100e0a34114886e812b18f42d6809480571b6c36e87a50ef2421401540dd97c600745ef402983da00a206bc39f0f0e1c946a48063188d03560278e48818f0e7c12e40c5842a14bc23d893d01f6046c15c8c1b1b6d02fe231852f2066074436a80130e8102f62d2820a8173117483040b583b208e2059c245104102b620f821081532cbc62385c6808f011c80640a588f618a2051c0bd1b45026e1ce8a4c811f03a400181ea81030e4c784814680e700140248def1791015622e8ef500aa1e64294906080ab048c22e8ef50f321e8c37387a520c21c246dd8f0d00fa12bc295814500aa3a0c18e833880771cec7da80950a8200ea037c45d0051018602c8aa280972b0c6838ae6808f37ec7c380b88077001c051402b9d9a373c3ee40299dfe30b200fc9a9189240c200ec01d003e1a2c01480810432158c0158f7880530064345801d1932018401d801f011e19cc040815300921994100858113fa0bf4014401d803201840238673011e00ec00f868b003a024c032835709a60ff402580af0ee602fc0399044808f018401d801f0d160064002801d008e0d5c269816107fa024c024804b1db237bc05784fb031a2f6c6b7827b0281012e22084491f2d011e345835700dd0076030801f0d1600640408049040241943b9856d09a6011c025801c810300ec049406180760064054403b80c21a2c00c8121022e19cc04784d30076326424a89d28077007c3458161003202043438d6f0c5a1c6c3b9828504fe15940fc8c471f5a022c04d850702822d3c5da803b02bd020600f868b003229cc05280af0496094c5078569010214d44dd81b7146102063458080814b0dac3e8844d088210d4512893b14ba29842f483ec811f1a2c076406f8d1601ba040ca01016a035a037c0a5008d018629e801f06d61a2c00c82cb03ee1dcc090806f0ce6023c26984830cca3f5c21083fd1fb229cc27d8957010229742f3810f015e0bd41738a251462187c32487f70e621d4403083e712760f4421b8a6080df007c345801903ee1dcc03786651fae10840698fd91f2613ec1fe89571f02044404080af068a0d2c125808b1b3626147d48272810310d42248d9b07be006c1bc406f8242007c345801903ee1dcc26981f713fa1a2c014834b04962834037801d05d206dc517406f8ffa318427d856c8053299c3458a39008e03543488029193e1f444f28a1f02b202545dc404b89f61ff200fc0c700961a2c037812906ae020405985a901be031c03780b30b5204a400f8bdf015a415c06e877e815b031c037868b009602cc2d480ad025202041ab801f17be019400c8b9f17820aec4d280f5144e12542488b731bfa1bc4057827508920efc09f8a328167012c34580c700de04a40408357003e2f7c00c8bd10b6226940e581a080df031c025801f0d1600642698b270b52054c0718b270b521a2c0a9820118ae01bc1a08a3914aa083c506406f973e2f045e58b8b08c61d72025c04b016607e400f868b003201bc23a810719aa19bc044895902522f7c3fc833d164e16a44d2406f80d62f7c19e8b271f3e1e043848145159e04740448aa080d707e472886651fae108478e811100d601bc82140a783ae26da025c01f003202cc02580a717be03cc0628c0681e70cf45ab8bed1f3e057c3c080390e122e443e98144814f07dc053404b803e00640258bdf067a2c1406280f281eb04747f68f9e81e72d9c5d7803d1d1a00143708bf90e0e051408d811d16fe099c3ee404b8032007c05981f701e6301c025802502be2a1a079cb5717da012c5c8803902bd034e33281f71fae3f6416840b3803e1a2c00c84d3018e07e434580d3034a2c9c2d480f317be0cf451c80b314ca190458c40b393fa324405983210c56322480a40f38b52038e08289be81a707e40718b2716320d7c71b80d281c72fb45f28ba30b52118c48280d392861de47cf40c78032007c6038b05018b04545434085820e11d466a80910cde04b4042828e814f19947c081091e4e15b406385ff1b35023e34580c514ce0cd464c8f3b026a266c130401f8d16006400f85b1011e0d0405386730266134c09480d2814f007c0028341011e16c4115868b003203cc053812906ae0f343bf87810e521c240718bdb094a037c5d340e3877e017c2d88aff0396038a056c67702a5029e00f8341011e16c4115868b0032134c48281531472315c10089ad13fa029c1e6877919d203d482a89b314aa02b207ac27313be047c5d587cb170d029e5f4845d1332029a079cfeb003d037e08389a4817f18b4340862f04e9023e670801f8d16006406f80bf0242007c04780f50ce604a407940f580322f52079cbbd06ae020452286871ade18b464c877304fe15947098140811f00645a5808f000a0f340938b46803f007c04480df0242007c0a78507079a049c541401f803e) (ReplayFast.packedGroup 6 0x389429780091c6a1ba46de8aa2801f000c007804d15f22b345428155163101360268019009f01bc595404d809a0d7c5638acf14f602ac56a404d86be01345408a87151a0aec2978d64809b3a3436d8c1f009a2bfc2c88b26809b30740268bde801f022c001800f0032013c5428b1d0142080a027c003001e0064002804f01662cac56881db000600641268c3e809f402c02740a19fea4012007c3c3000a032457c8acd150a2c3458f803d1d1a017c15d80a1037a1b6c00782071ff103260028055017e02cc0768e8c81670e647738a8280ab01548058a7a80ab01548058a8c80ab0d7c1e487790a5e38d2018ce3700620d7c059868b00ae015437580a3025901565938b3100aa2bfa051c5a501622c9202bca93154a032455340318062028c71b8afd0c86015a063cad100322cb471b80d1018e16842dd89751709031e2b489430c721ba43bc87a709160f343cc8c1f0e7e1f5c2b886d91541028e56680a316bd01be57e806f151102ce06780d501662b5459a8aa70b5a25d2059c0c70b4a14a43bc8afd19d232fc32180b3091d03565f08ad316622a940668b3281a3094457e40cf95f22b3458f8a9f1642033619e80f4818f3e7c77b8b32817f0e647738b14816f2a3c1f88a7c81670db42a540af9a822a8a053caa70fb22c9a051cb190fb22a7a04dc55902c5024e19286c8802b11bc04a81891fce100400a40838b76196481584d10ad23f6424c84db03a50206265846f194a08f409e809480ff18fc796407388d23a5200aca3f1bd1000e00180151785000e0398015000500ee01d808080e70054049400380e6000c00a8bcc807302cc04d4015960e00540fd401f950620ec54e4015800600540248def163500560018b1b002a00e48288a8904421f7408d805f00320e7c6f683fd13523be476684e50a0a104c55d8fd515c6354c0a5801e80732c6c5448aa320a2006469583bd073e37bc1fe89a9002e13943f28395082614642828abb1faa2b8c46f87ab0016007e56880b71eea2bf200ec6d5183e029a00ac0031636005400e801f00ce0efc041401f803a2a246958a91154e00e40af8f7715510076544839f07fa26a482f8d2109ca00748188ecd1822108c00f8c4709b2342428687dd05020a140ad8505027611d47ba8dd506aa16f413080af038e2cd406d8b32803b0494553401580062c6c00a801d073e37bc82f8d21006e028c7bb806d1f6a1b8c37085a10daa1c1c03f80dd02662c9c0668b3481470484598401d95162a3410a839f1bde0ff44d4905f1eee34441d68a87151e007453e8df50146033c3278a7b1eea2a0200ac015151100d653b8035151900363738ac3009600346bf40bb823a36f44dc86e88167041c6dc83bb083e132c7b78e8b1c0a17ea04dc0650776107c2378189012a09d465d8333132604dc14484dc810f0efc033846f010e09d429984cb083e32841f781ae812b132c78840839bde0e7c4d483fd075a13ec840401f873e007a03fcfd7084213ec1fb8def073e0eb46cd401d8b422d9400e8b6c8007000c57740719f3e16a40934003800607ea027ca8114f602d4545404d98962b3a010c09500a9004e37380e8800f001458a4003960e00840448b07000e00847b4801300420884544800300532c8c110802b1c89000e02f8175023600645928ad3005601b40018ea70dfa1bec3be80d48027008402f822102ea04bc0098a89164600ac81e401380be08840ba812f003201345448013030201c2009c48300261cac22e806f1649004e009802915f9004e5928be100560ab2003cb07009e00845968f690026120c07180351c6e001a01ac0971515004e7b48ded00262a3456a8b2701762afa009ce3700be019c04b8013073e40c47668d111bd6034401a803700fe03b4036407f94f602fc540404f960e00840278f690042020c03f8a8d164e2afc7528cd107c200ac1cf8eeb206101fe041807f012e2a2c81b80fa80ff0efc033839f1d9a107403f408380be060402680719bd609da027c07115fe37b455f8f69151a3344593804f0056091404180de80e3025c7b484831bda04640388b25157a2f84545803900da075c28b80b3005501c62418ded02320efc1c0839f1d9a107401d8377085e10c421589c1126626ac04d89bc80272a2c5f08ad30a5e075c15d80130e01008601080711546031c16781bf15a22aec2318ee9023a0e6474b8f97183e351a063cb2d011e031c57e40d58f4e07c2047c019165501c6010811715122cb406a8b2b0b5a2a8c597807115a2118c008811d0002023c2a386e480e314b40ed80710db602e40568b2281ab035459540d792ea2b4206ac1db0e7501be0f6806f1645013e5468b31164e07b403740218116035c16781bf0042013c06a85a5154a2b4c55e810f0a75035602783cd0ef233a409a80d5152504d61e687770dce1e1c028821500f5013e02785a5154a2b4c55e8b2503c2371a027ce37079a1de4674804f091104b6552897515a5035e0458021025a15bc06b412d890640dc1e6877919d20e7c7cb83e1025a1cac244412d8352123c3218b2480430084096413395fa098c571412d95462c8c094845d0eee1e64244903f079104a63738b2301d3048c07480b8800f001c5954125954a40e454a412195ca14bc303411f8b5206d2087c0510f0d04260a580c4817f02fc53e40fb9df62af2003c5a50dd6)))) (q (q (ReplayFast.packedGroup 6 0x1c8c0038af715ba040c0158ab5162613c401740078002003c57780090006001c57e8f8b0a6e149c0838723011e41fc57181e91de21dbc2d68b2e800f00040078aef0012000c57e8089020e1c8c1b58103005600e4018803f15ce2a540038ae0807f07a427880db157e00be01782350e1e18e43b08e5d1bcd00c65988ae5154a2c940e88dc28057041c391847503f2335407b8db11c960cac161805b0b9a174c4b6400f800a000c007801900560072017c4f1044d00ae007800900022bbc0018afd0116017c0958a8904421f7408d805f1d1a1b6c37086dd0f4a1c1c3bc83c907323b3401f8fd5082637641e684b1028a2cbc2d08671066a1344072400f800a2c4457e800315de0004004800f005600b4551802f151a2a2c54380078b4a048c00383cc805f3504596402d965a025c595402b805600b45468a77150e048c6db86e90dce1c7c3bb82631f3e02da016c4751d1a1b743bc80af154e2c9c0eb80f1079a2cd42d086591fa6020c268809a805701a423a83bf04ea14cc29a802b151a2a1c03882a7151d00ae59683bf08ea01a413a85350a6604546508e41165d003e004800115de000c0078021154602540c486710236400c5468a8b042a36dc2d28df11a4500867b78533077601a46dc82af0529003e0028077010e00aa004caef0006003c010802d15fa2b44044802f011e0aec0ec852d001100be00c835f154a2a842348c3a805b00845778001001e02240328005005a020457b402d80ca0a442938019011200140178acb15a600b40ec8ad7031616b403f402f80ca0a442938019011200140178a9d1626076415d8008805f01940404009823a03ac3748dbd0016002481681c2805b13340cc87570b7219ec2138425026e195c049402180062bbc000800f01120014017802d15962a7458a802115ed00be57e8ad1011204e41af802f154e2c9c053811d08d21c0c61d8dd916620b9459a402f86be00bc01882e5009a008608e8020805f01140868e510e462504122802f023a085449f402f954a2a840178a94809b2a445528d5f154100c60188aa7014e2cd408e87031bb100c6018804d019a014c594404d9572047c560403195222a841be8aa8805b2bbc000800f011200e2010c2bb0099003e007808a80270474026400f95de000c007801315fa00641af802114f605c45438a8b08d21bf429683a880433a3436d8c1f15a21644591401380320014009801d9506081458940138442006402f87dd02363ee40098a891d1a401437186db003a2b4a009d0171501003e033800500022bbc00180130786003c08980211bca00c2010c01300ee0014010802b806a2cac8028097017d0086043801380262b1c5408aff183a2f7a009c013151a2b540aa8b2680270d7c2978b23002629ec15d8d6480273074568400f800a00045778003001e33bc018400f80ee021c01a8b2b200a0e644b5400180022c6a003c7770dce36da000c0030002001c0478afd16461174321835f0a5a076470c8d990f721ddc7e28550800f000c00780070002004c57e836b00560e94010402b811e14b40ec816b015a2cba010cea11575004e23d83c104ad00060038aef00060224016800100262cc457f8b2700422a9a009c35f00560f343bb8afd0156004c05e8b24805716940374001965a00b40018aef001e001c044800115fa00ac1f2805d165500ae05e8abc800311ec6ef87db15fa393c098811b01fe0264022847b000a00041cc802b014a0f84027805d013e2cca055c0bd154902960608ff680030f243bc878119d21d6c384814301b2061c1f08cc906de2a940008d2e805b000c577800f000e02240fc81a5005a028c55f8eb1164e11740d485a10eb9028e551812915763bcc591402d80062bbc007800703f20694002836b005a2ad41d28ea0805b003c0038aef03f206940018f6f005a2afc03e8ea0805b003c0038f6f0a66149c0018aef011207e40d2802d00fb0e647fe8fb8809f3e7c67f9018805b11ec75083c915622a443bc8777042a1c7c3ad86e7209601f403d8aad0236002c0288001038a0dc415c84e501fa380c0d58d24805702f458940079636003c5778003000e00ac0518a8900323a3437086dd187a1de459581db0c863f2c72d402b800a08840168a8115ee3a3402f802b03262f7a016ca890442006474686e30dc21b743df8c3d0ef2013c00c8005025e09f43ee85271626075c3218fcb0aa1001e003802d0147400c540402d80062a240578b2c800f2bf40078003000e2a240018e8d0dba1de41e48b2d00063a3436d803d06be3ed405185170059028e1cc87a500060d7c76684131646028622e8fbf0651001e00283c308f604bc05287db0992001c20f8a82800f0f0c097847b0992028420f80068143131408a84cf165d01be0518aa48063001c04b8b12801f2bbc0078031159a2be415d8089153e04740268b1f00322c740ec80bb00160024123404d8a5e08546db86e90df61c7c78380e68063003c5778003009a0224018801915fa01bc5678a9300422b4a037c019016a2caa018c08906be00c40378acf15aa2a4c76d80b11d7501be57e81f91c6e0d7c15d806f164e359429380c680df0aec2978e251aca1dd40048aa10dde36f2026c04d00322cac57e80b515a10136568800315de003c0448afd000a013458a8aa705763ba408e83991fe2093a026c46306be) (q (ReplayFast.packedGroup 5 0x33946f28ae0804300041158091077e00041158027005601940108475010a09d42ad85330a6a32846f340218002009c015835f005e36ac0868021041e14bc018802919ca2ac2018c0010b5606443948cf68043009c00085ab0032083c0188727004100c60138019010e2b3a017c0010b56083c0168ac30e4e2b6a016c5ab03923c6428786d520621dfc7c64027963600ac0168c57005e009c82b87790eee33a438f8edb15723c6469a8ae120aa38da016c0270456024401385ab20ae1dfc3d4802d073240c428789fa805b009c2d5803120ae1dfc3948ea1005900c601390570ef21c7c3bb802b01e6011402f81a5013a071c0a48c2e805f009c7f580271dce0eec02f841f072e143c1cc85ab07961dfc3d489fa805b0f54558402780562bbc000802701122c6c62b80a2804f00ac01683991a923b9c772801700c62c6c000802715de00640548ad115463a6c7cf402d805600041af802d07921de43bb86fb0e3e1b9c0178a9f0a5e08546db873f00f6046c08e845b00162b340e28105018500be62b8ea115221f5c5558027020a415400d8109155900b616d802b99c20052014c1cb0a5e01ca012cf1d0222080433281650ada255c29985ff0a1100860438bde802b00045778003001e2a24045803d002a402c1cc8ecd083a00b45958ef90ca600841528b2e80430d342dc81ee802b2a240fb8019007a020c597815f1659003e544900300062bbc000800f00422c6c001803d001e2bbc1af8e8d0db61b743bc83c907323b342098015004a00a4595402580062bbc01e8e8d0dba1de41e48399166200cc5934015812e3ed400a8b2480432a240108b1b003200f40fb8e8d1f6a1b6c2d08025164e0384553402582522a8a010d00b07322c6c00c8b2d1d1a1b6c766841300be00f41af8fb51faa00563d280a0801f00045778003001e0054045805f1f7200aa00ac4cb08de0064010866501a600544b584990b4200941cc83e11f79003e0008aef0006003c0178b1b07323b9c7728051083e0eec1af8031011e2a245518e8d007a0a9429686db165e133c03c403187323b9c7728051006201f47b7403180622a2c01a801114f500c61af803d00da1b6c37380571b7a3ed456a85a515a500be0078a89003200f403686dd0ef200bc7cf8b2c805f00641cc8ee500c602a46a4400f801e00ae0e78a88801f003c0158a85005e231455b402f9e02400a015c02b08f6006478081010132403408d9003151a29dc697800b0189003e00c802f150a003c58f402b804a398c015402f80320152015cea114f1003e08a8d9d12d22c82004cc3715b9001e01c804c80030004577800306d60014004800f020e) (ReplayFast.packedGroup 4 0x14a4012856f06be001c00b813900521de43bb8cbf0eb61db422d80cb1ea600ac7e8800d15ae13c470d8cfd0b4500ae5678ae11652047427880f50b461a444a440299dee009a00bc001003e002c78e8027000a11bc00b8add0936032c1f08b171c3633140c54017803e002c014800115de07d44f780171f7100a6000801f00163c7401385a5004a00142b7835f0796129c3bb804b15ba00e457040078002007c57781f50016394401280050ade004c1af8a9d000e2a4a005c02b003e00040148105004e1694294835f079a1bac3bc877708b61c7c37382151b6e01ec08d800b0b0a03e2011c02300a2370449e402b804a2a8a014cb1b004e169401280d70ade004c1af8057153d009e0098b2a804b0b6c00fc0250026007c115805914ee2a2c2d58dad0799009600f803d12be004c00f822b00b23fcc552401f800a004c57780151626025c00f40218456018200dc22b0119004e0028b11022e00ac013802120ca044478e801b004a004c3378e4b02360ae45518ae30a5e08546db814b1835004e01580270042009400980251fd5004e08882010cca2bbc035825f15a20c1415c801315450096013802b0042419401b836b004a16840148f810cc60f8421580ef1f7900a601580270042022457783bf1e3a044462b806506be14bc0168ac3155a))) (q (q (ReplayFast.packedGroup 3 0x34013800b002e001c1b58001074a2cb47dc841f00a200445688105004608443738b2f0eee062a006c00d001f004c0c2400d8002009c005801706be00341e487790eee1d6c6ba872100ee14b470880b908b638dc55c8ae1020a011a006c01b001a002c00b8ee91d42003a00dc043004d003e1e08ad100822aea006c00100162bbc0fa8017000e3ba47508ad5157e04147ae400b80160014007800c802f004c0108aef04d2001400a800d80260072005c0130035001e00981850002007c57781f5004e002c78e800708ea032c2d2856f00260dac1ad8ae320fe16f40ea89fe800f000400f8aef03ea002c0888f1d004e) (ReplayFast.packedGroup 2 0x9c00b8d73000e005c03b8aef0002009c0058589000a0022005c02700022bbc003801306d600540fa8f1d022241fc1ad8ae303aa25c2004d003150607d478e81110011001e58d800f002200341cc800b002e001c1b58aef000207d41d28b2d16460ef470787990f962aec022810b00e9004601380171ae6)) (q (ReplayFast.packedGroup 1 0x1458880071656002c00c8009001b0004583400980920022005c00119c2000a004c39f1d9a10746f6805f077e019c01d837a800f00047f580028003) (ReplayFast.packedGroup 0 0x3400080031fba07ec1cf80050002000c2d78a890e4a13940b78c28800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22027 : (runProg 6 (evenMask 217) (s22027,get4 s22027 0) p22027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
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
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h14 h16 h38 h39 h48 h52 h68 h72 h80 h85 h102 h104 h108 h116
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6013 u4 4) u52 52) u68 68) u116 116)
  have u89 := (R (R (R (R Z6014 u4 4) u52 52) u68 68) u116 116)
  have u59 := (R (R (R (R Z6015 u4 4) u52 52) u68 68) u116 116)
  have u123 := (R (R (R (R Z6016 u4 4) u52 52) u68 68) u116 116)
  have u21 := (R (R (R (R (R Z6814 u4 4) u52 52) u68 68) u85 85) u116 116)
  have u40 := (R (R (R (R (R Z6859 u4 4) u52 52) u68 68) u104 104) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s22027 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1141,Z5503,Z1141,Z1141⟩,⟨(R u108 Z2156 108),(R (R Z7837 u52 52) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u72 Z332 72),Z4368,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1380 91),(R (R Z6720 u4 4) u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2325,(R Z3258 u123 123)⟩,⟨⟨Z703,(R Z4656 u48 48),Z703,Z703⟩,⟨Z1545,(R (R Z6839 u4 4) u68 68),Z1545,Z1545⟩,Z2587,Z3449⟩,⟨⟨Z933,(R (R Z5108 u14 14) u48 48),Z933,Z933⟩,⟨Z1765,(R (R Z7167 u52 52) u116 116),Z1765,Z1765⟩,(R Z2827 u39 39),Z3696⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4131 u14 14),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1184,Z5640,Z1184,Z1184⟩,(R u108 Z2203 108),(R u57 Z3116 57)⟩,⟨⟨Z459,Z4448,Z459,Z459⟩,⟨(R u27 Z1404 27),(R (R Z6743 u4 4) u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2381 u102 102),Z3292⟩,⟨⟨(R u16 Z729 16),Z4700,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1580 91),(R (R Z6873 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2644 u116 116) u123 123),Z3524⟩,⟨⟨Z990,(R Z5137 u14 14),Z990,Z990⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z7339 u52 52) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,Z2859,Z3747⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4188 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1227 u8 8),Z5747,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u108 Z2261 108),Z3174⟩,⟨⟨Z510,Z4532,Z510,Z510⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z6763 u4 4) u68 68),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2430,Z3309⟩,⟨⟨(R u16 Z783 16),(R Z5061 u14 14),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1626 16),Z6949,(R u16 Z1626 16),(R u16 Z1626 16)⟩,Z2762,Z3578⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z5175 u14 14) u48 48),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1998 101),Z7647,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z2909 u104 104),Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4292,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1249,Z5834,Z1249,Z1249⟩,(R u37 Z2284 37),Z3202⟩,⟨⟨(R u108 Z607 108),Z4588,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1521 u14 14),(R (R Z6801 u4 4) u68 68),(R Z1521 u14 14),(R Z1521 u14 14)⟩,(R u121 Z2532 121),Z3376⟩,⟨⟨Z904,(R Z5088 u14 14),Z904,Z904⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7023 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2794,Z3639⟩,⟨⟨Z1108,Z5309,Z1108,Z1108⟩,⟨Z2117,(R (R Z7727 u52 52) u116 116),Z2117,Z2117⟩,(R u57 Z2949 57),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4060,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1149 21),Z5538,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2160,(R (R Z7849 u52 52) u116 116),Z2160,Z2160⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨(R u72 Z382 72),Z4388,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u91 Z1390 91),(R (R (R (R Z6727 u4 4) u52 52) u68 68) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R (R Z2351 u14 14) u38 38) u48 48),(R Z3263 u123 123)⟩,⟨⟨Z707,(R Z4662 u48 48),Z707,Z707⟩,⟨Z1552,(R (R Z6845 u4 4) u68 68),Z1552,Z1552⟩,(R Z2591 u116 116),Z3475⟩,⟨⟨(R u27 Z941 27),(R Z5114 u14 14),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1787 u39 39),Z7212,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2833,Z3713⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4148 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1199,Z5661,Z1199,Z1199⟩,(R Z2222 u123 123),(R u121 Z3137 121)⟩,⟨⟨(R Z484 u14 14),Z4468,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1424 91),(R (R Z6747 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2401,Z3297⟩,⟨⟨Z739,Z4716,Z739,Z739⟩,⟨(R u91 Z1590 91),(R (R Z6877 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 Z2703 37),Z3550⟩,⟨⟨(R (R Z1014 u4 4) u52 52),(R Z5149 u14 14),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R Z7384 u52 52) u116 116),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,(R u40 Z2867 40),Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4220,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u72 Z1233 72),Z5751,(R u72 Z1233 72),(R u72 Z1233 72)⟩,(R u108 Z2266 108),Z3183⟩,⟨⟨(R u27 Z531 27),Z4544,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z6769 u4 4) u68 68),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2434,Z3314⟩,⟨⟨Z830,(R Z5072 u14 14),Z830,Z830⟩,⟨Z1641,(R (R Z6978 u52 52) u116 116),Z1641,Z1641⟩,Z2771,Z3594⟩,⟨⟨(R u21 Z1096 21),(R Z5181 u14 14),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40) u48 48),(R (R Z7656 u52 52) u116 116),(R (R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40) u48 48),(R (R u40 (R (R (R Z2033 u8 8) u38 38) u39 39) 40) u48 48)⟩,(R u57 Z2923 57),Z3824⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4308,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1330 u25 25),(R Z5850 u48 48),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u37 Z2291 37),Z3207⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z4604,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨Z1530,(R (R Z6819 u4 4) u68 68),Z1530,Z1530⟩,Z2548,Z3384⟩,⟨⟨Z913,(R Z5092 u14 14),Z913,Z913⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7031 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2803 u102 102),Z3645⟩,⟨⟨Z1113,Z5432,Z1113,Z1113⟩,⟨(R Z2139 u44 44),Z7757,(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R u57 Z2953 57),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4096 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1154,Z5587,Z1154,Z1154⟩,Z2168,(R u108 Z3094 108)⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z4408,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨(R u27 Z1396 27),(R (R Z6731 u4 4) u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2359,Z3268⟩,⟨⟨Z717,(R Z4670 u48 48),Z717,Z717⟩,⟨(R u27 Z1559 27),(R (R (R (R Z6852 u4 4) u52 52) u68 68) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2606,Z3496⟩,⟨⟨(R u91 Z971 91),(R Z5127 u14 14),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1812,Z7252,Z1812,Z1812⟩,Z2843,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4156 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1208,Z5704,Z1208,Z1208⟩,(R u108 Z2253 108),(R u121 Z3144 121)⟩,⟨⟨Z498,Z4504,Z498,Z498⟩,⟨(R u91 Z1428 91),(R (R Z6753 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R Z2407 u39 39) u48 48),Z3301⟩,⟨⟨Z766,Z4732,Z766,Z766⟩,⟨(R u91 Z1597 91),(R (R Z6881 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2729 101),Z3566⟩,⟨⟨(R (R Z1038 u68 68) u116 116),(R Z5154 u14 14),(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u101 Z1898 101),(R (R Z7392 u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u40 Z2879 40),Z3780⟩⟩,⟨⟨⟨Z88,Z4244,Z88,Z88⟩,⟨(R u72 Z1239 72),(R Z5773 u48 48),(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R u108 Z2270 108),Z3193⟩,⟨⟨(R u91 Z554 91),Z4560,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1504,(R (R (R (R Z6775 u4 4) u52 52) u68 68) u116 116),Z1504,Z1504⟩,(R u108 Z2473 108),Z3322⟩,⟨⟨(R u65 Z866 65),(R Z5078 u14 14),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1653 u80 80),(R (R Z6988 u52 52) u116 116),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R Z2778 u38 38),Z3613⟩,⟨⟨(R u21 Z1100 21),(R Z5188 u14 14),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u57 Z2067 57),Z7680,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2933 121),Z3833⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z4328,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1353,Z5870,Z1353,Z1353⟩,(R u101 Z2307 101),Z3211⟩,⟨⟨Z648,Z4620,Z648,Z648⟩,⟨Z1535,(R (R Z6826 u4 4) u68 68),Z1535,Z1535⟩,Z2560,Z3413⟩,⟨⟨Z922,(R Z5096 u14 14),Z922,Z922⟩,⟨(R Z1735 u38 38),(R (R Z7064 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2808,Z3666⟩,⟨⟨Z1133,(R Z5447 u48 48),Z1133,Z1133⟩,⟨(R u108 Z2144 108),(R (R Z7764 u52 52) u116 116),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2973 121),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1173,Z5606,Z1173,Z1173⟩,(R (R Z2195 u44 44) u59 59),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z437 65),Z4428,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1400 27),(R (R Z6737 u4 4) u68 68),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2376 u102 102),Z3275⟩,⟨⟨(R Z723 u80 80),Z4684,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u27 Z1566 27),(R (R Z6869 u4 4) u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2632,Z3512⟩,⟨⟨(R u91 Z980 91),(R Z5132 u14 14),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1818,(R (R Z7287 u52 52) u116 116),Z1818,Z1818⟩,Z2855,Z3742⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4176 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1216,(R Z5734 u48 48),Z1216,Z1216⟩,(R u108 Z2257 108),Z3158⟩,⟨⟨Z506,Z4520,Z506,Z506⟩,⟨Z1447,(R (R Z6759 u4 4) u68 68),Z1447,Z1447⟩,Z2420,Z3305⟩,⟨⟨(R Z772 u80 80),(R Z5038 u48 48),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1618 16),(R (R Z6897 u52 52) u116 116),(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R u101 Z2740 101),Z3572⟩,⟨⟨(R u21 Z1046 21),(R Z5163 u14 14),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R u101 Z1904 101) u102 102),Z7555,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,Z2894,Z3810⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4272,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u72 Z1244 72),(R Z5798 u48 48),(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u108 Z2275 108),Z3198⟩,⟨⟨Z565,Z4576,Z565,Z565⟩,⟨Z1511,(R (R Z6794 u4 4) u68 68),Z1511,Z1511⟩,(R u121 Z2516 121),Z3341⟩,⟨⟨Z894,(R Z5084 u14 14),Z894,Z894⟩,⟨(R Z1657 u80 80),(R (R Z6997 u52 52) u116 116),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2786,Z3632⟩,⟨⟨(R u21 Z1104 21),(R Z5192 u14 14),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u121 Z2102 121),(R (R Z7693 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z3840⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4348,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1357 u89 89),(R (R Z6714 u4 4) u68 68),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u101 Z2316 101),(R Z3237 u59 59)⟩,⟨⟨Z668,Z4640,Z668,Z668⟩,⟨Z1540,(R (R Z6833 u4 4) u68 68),Z1540,Z1540⟩,Z2577,Z3441⟩,⟨⟨Z929,(R Z5100 u14 14),Z929,Z929⟩,⟨(R Z1760 u102 102),(R (R Z7133 u52 52) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2815,Z3690⟩,⟨⟨Z1137,Z5462,Z1137,Z1137⟩,⟨Z2150,Z7789,Z2150,Z2150⟩,(R u121 Z2977 121),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1142 u85 85),Z5504,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z2157 108),(R (R Z7838 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u72 Z334 72),Z4372,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1381 91),(R (R Z6722 u4 4) u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2329,(R Z3259 u123 123)⟩,⟨⟨Z704,(R Z4658 u48 48),Z704,Z704⟩,⟨Z1548,(R (R Z6842 u4 4) u68 68),Z1548,Z1548⟩,(R Z2588 u116 116),Z3469⟩,⟨⟨Z934,(R Z5111 u14 14),Z934,Z934⟩,⟨Z1773,(R (R Z7168 u52 52) u116 116),Z1773,Z1773⟩,(R Z2829 u39 39),Z3707⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4132 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,Z5642,Z1193,Z1193⟩,(R u108 Z2205 108),(R u57 Z3118 57)⟩,⟨⟨Z469,Z4456,Z469,Z469⟩,⟨(R u91 Z1421 91),(R (R (R (R Z6744 u4 4) u52 52) u68 68) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2382,Z3293⟩,⟨⟨(R u16 Z733 16),Z4704,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1584 91),(R (R (R (R Z6874 u4 4) u52 52) u68 68) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2645 u116 116) u123 123),Z3525⟩,⟨⟨Z1000,(R (R Z5141 u14 14) u48 48),Z1000,Z1000⟩,⟨(R u37 Z1882 37),Z7357,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2861,Z3749⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4192,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1229,Z5748,Z1229,Z1229⟩,(R u108 Z2262 108),Z3178⟩,⟨⟨Z511,Z4536,Z511,Z511⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z6765 u4 4) u68 68),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2431,Z3310⟩,⟨⟨(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R Z5063 u14 14),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48)⟩,⟨Z1628,(R (R Z6955 u52 52) u116 116),Z1628,Z1628⟩,Z2764,Z3579⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z5176 u14 14) u48 48),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1999 101),(R (R Z7648 u52 52) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R (R Z2910 u104 104) u116 116),Z3818⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4296,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,(R Z5847 u48 48),Z1307,Z1307⟩,(R u37 Z2285 37),Z3203⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4592,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R Z1525 u14 14),(R (R (R (R Z6802 u4 4) u52 52) u68 68) u116 116),(R Z1525 u14 14),(R Z1525 u14 14)⟩,Z2537,Z3378⟩,⟨⟨Z906,(R Z5089 u14 14),Z906,Z906⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7025,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2797,Z3641⟩,⟨⟨Z1110,Z5381,Z1110,Z1110⟩,⟨Z2124,(R (R Z7729 u52 52) u116 116),Z2124,Z2124⟩,(R u57 Z2950 57),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4080,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1150 21),Z5550,(R u21 Z1150 21),(R u21 Z1150 21)⟩,Z2161,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R Z4396 u48 48),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6728 u4 4) u68 68),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R (R (R Z2353 u14 14) u38 38) u48 48),Z3264⟩,⟨⟨Z714,(R Z4664 u48 48),Z714,Z714⟩,⟨Z1553,(R (R Z6846 u4 4) u68 68),Z1553,Z1553⟩,Z2592,Z3489⟩,⟨⟨(R u27 Z945 27),(R Z5115 u14 14),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1788 u39 39),Z7233,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2837,Z3715⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4150 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1201,Z5671,Z1201,Z1201⟩,(R u108 Z2250 108),(R u121 Z3138 121)⟩,⟨⟨Z488,Z4472,Z488,Z488⟩,⟨(R u91 Z1425 91),(R (R Z6748 u4 4) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R Z2403 u39 39) u48 48),Z3298⟩,⟨⟨Z761,Z4720,Z761,Z761⟩,⟨(R u91 Z1591 91),(R (R (R (R Z6878 u4 4) u52 52) u68 68) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 Z2708 37),Z3551⟩,⟨⟨Z1016,(R (R Z5150 u14 14) u48 48),Z1016,Z1016⟩,⟨(R u101 Z1894 101),Z7386,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u40 Z2869 40),Z3757⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4228 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u72 Z1235 72),Z5752,(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R u108 Z2267 108),Z3186⟩,⟨⟨(R u91 Z544 91),Z4548,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1500,(R (R Z6770 u4 4) u68 68),Z1500,Z1500⟩,(R u108 Z2462 108),Z3315⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5073 u14 14),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1643,Z6980,Z1643,Z1643⟩,(R Z2774 u38 38),Z3596⟩,⟨⟨(R u21 Z1097 21),(R Z5184 u14 14),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40),Z7673,(R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40),(R u40 (R (R (R Z2034 u8 8) u38 38) u39 39) 40)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3825⟩⟩,⟨⟨⟨Z247,Z4312,Z247,Z247⟩,⟨Z1347,(R Z5851 u48 48),Z1347,Z1347⟩,(R u37 Z2294 37),Z3208⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z4608,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨Z1531,(R (R Z6820 u4 4) u68 68),Z1531,Z1531⟩,Z2551,Z3386⟩,⟨⟨Z914,(R Z5093 u14 14),Z914,Z914⟩,⟨Z1712,(R (R Z7032 u52 52) u116 116),Z1712,Z1712⟩,(R Z2804 u102 102),Z3658⟩,⟨⟨Z1114,(R Z5436 u48 48),Z1114,Z1114⟩,⟨(R Z2140 u44 44),(R (R Z7759 u52 52) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2954 57),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4100,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1158,Z5596,Z1158,Z1158⟩,Z2170,(R u108 Z3097 108)⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z4412,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨(R u27 Z1397 27),(R (R Z6732 u4 4) u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2368,Z3269⟩,⟨⟨(R Z718 u80 80),(R Z4672 u48 48),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u27 Z1560 27),(R (R Z6853 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2615 u52 52) u59 59),Z3508⟩,⟨⟨(R u91 Z973 91),(R Z5128 u14 14),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1813,(R (R Z7253 u52 52) u116 116),Z1813,Z1813⟩,Z2850,Z3721⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4164 u14 14) u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1210,Z5713,Z1210,Z1210⟩,(R u108 Z2254 108),(R u121 Z3149 121)⟩,⟨⟨Z499,Z4508,Z499,Z499⟩,⟨(R u91 Z1429 91),(R (R Z6754 u4 4) u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2414,Z3302⟩,⟨⟨Z768,(R (R Z4914 u14 14) u48 48),Z768,Z768⟩,⟨(R u91 Z1598 91),(R (R Z6882 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2732 101),Z3568⟩,⟨⟨(R (R Z1040 u68 68) u116 116),(R Z5156 u14 14),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u101 Z1899 101),(R (R Z7393 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2881 u52 52),Z3784⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4252,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u72 Z1241 72),Z5778,(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u108 Z2271 108),Z3194⟩,⟨⟨(R u91 Z555 91),(R Z4564 u48 48),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1505,(R (R Z6776 u4 4) u68 68),Z1505,Z1505⟩,(R (R Z2485 u80 80) u104 104),Z3325⟩,⟨⟨(R u65 Z872 65),(R Z5079 u14 14),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1654,Z6990,Z1654,Z1654⟩,(R Z2779 u38 38),Z3616⟩,⟨⟨(R u21 Z1101 21),(R Z5189 u14 14),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u57 Z2070 57),(R (R Z7682 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2939 121),Z3835⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4332,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1354 u89 89),Z5871,(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u101 Z2310 101),Z3219⟩,⟨⟨Z656,(R Z4624 u48 48),Z656,Z656⟩,⟨Z1537,(R (R Z6827 u4 4) u68 68),Z1537,Z1537⟩,(R Z2563 u52 52),Z3417⟩,⟨⟨Z924,(R Z5097 u14 14),Z924,Z924⟩,⟨(R Z1737 u38 38),Z7113,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2810,Z3668⟩,⟨⟨Z1134,Z5452,Z1134,Z1134⟩,⟨(R u108 Z2145 108),Z7766,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2974 121),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4120,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1180,Z5616,Z1180,Z1180⟩,(R u108 Z2197 108),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z441 65),Z4432,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1401 27),(R (R Z6738 u4 4) u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2377 u102 102),Z3277⟩,⟨⟨Z724,Z4688,Z724,Z724⟩,⟨(R u27 Z1570 27),(R (R (R (R Z6870 u4 4) u52 52) u68 68) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2639,Z3515⟩,⟨⟨(R u91 Z982 91),(R Z5134 u14 14),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u40 Z1819 40),(R (R Z7288 u52 52) u116 116),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2856,Z3743⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4178 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1219,(R Z5735 u48 48),Z1219,Z1219⟩,(R u108 Z2258 108),Z3166⟩,⟨⟨Z507,Z4524,Z507,Z507⟩,⟨(R u21 Z1455 21),(R (R (R (R Z6760 u4 4) u52 52) u68 68) u116 116),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2424,Z3306⟩,⟨⟨(R Z773 u80 80),Z5053,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1620 16),Z6899,(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R Z2748 u85 85),Z3574⟩,⟨⟨(R u21 Z1051 21),(R (R Z5165 u14 14) u48 48),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1995 101),(R (R Z7561 u52 52) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2900,Z3811⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4276,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1245,Z5812,Z1245,Z1245⟩,Z2276,Z3199⟩,⟨⟨(R u16 Z577 16),Z4580,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1513,(R (R Z6795 u4 4) u68 68),Z1513,Z1513⟩,(R u121 Z2519 121),Z3372⟩,⟨⟨Z896,(R Z5085 u14 14),Z896,Z896⟩,⟨(R Z1658 u80 80),Z6998,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2788,Z3633⟩,⟨⟨(R u21 Z1105 21),Z5209,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2106 121),Z7703,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2946,Z3841⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4356,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1358 u89 89),(R (R Z6715 u4 4) u68 68),(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R u101 Z2317 101),Z3245⟩,⟨⟨Z669,Z4644,Z669,Z669⟩,⟨Z1541,(R (R Z6834 u4 4) u68 68),Z1541,Z1541⟩,Z2584,Z3443⟩,⟨⟨Z930,(R Z5101 u14 14),Z930,Z930⟩,⟨(R Z1761 u102 102),(R (R Z7159 u52 52) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2817,Z3691⟩,⟨⟨Z1138,Z5477,Z1138,Z1138⟩,⟨Z2152,(R (R Z7791 u52 52) u116 116),Z2152,Z2152⟩,(R u121 Z2978 121),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1145 u85 85),Z5505,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 Z2158 108),(R (R Z7843 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3052⟩,⟨⟨(R u72 Z335 72),Z4380,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1387 91),(R (R Z6725 u4 4) u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2335,(R Z3260 u123 123)⟩,⟨⟨Z705,(R Z4659 u48 48),Z705,Z705⟩,⟨Z1550,(R (R Z6843 u4 4) u68 68),Z1550,Z1550⟩,(R Z2589 u116 116),Z3470⟩,⟨⟨Z935,(R Z5112 u14 14),Z935,Z935⟩,⟨Z1774,(R (R Z7169 u52 52) u116 116),Z1774,Z1774⟩,(R Z2830 u39 39),Z3708⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4134 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1194,Z5649,Z1194,Z1194⟩,Z2207,(R u121 Z3132 121)⟩,⟨⟨Z475,Z4460,Z475,Z475⟩,⟨(R u91 Z1422 91),(R (R Z6745 u4 4) u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2394,Z3294⟩,⟨⟨(R u16 Z734 16),Z4708,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u91 Z1585 91),(R (R Z6875 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2646 u123 123),Z3540⟩,⟨⟨(R Z1011 u52 52),(R Z5144 u14 14),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1883 37),(R (R Z7358 u52 52) u116 116),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u40 Z2862 40),Z3750⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4212,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u72 Z1230 72),Z5749,(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u108 Z2263 108),Z3179⟩,⟨⟨(R u27 Z518 27),Z4539,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1496 u89 89),(R (R Z6767 u4 4) u68 68),(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2432,Z3312⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R (R Z5066 u14 14) u48 48),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48)⟩,⟨Z1634,Z6972,Z1634,Z1634⟩,Z2766,Z3589⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R Z5177 u14 14) u48 48),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z2000 101),Z7649,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R (R Z2911 u104 104) u116 116),Z3820⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4300,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1324,(R Z5848 u48 48),Z1324,Z1324⟩,(R u37 Z2287 37),Z3204⟩,⟨⟨Z618,(R Z4596 u48 48),Z618,Z618⟩,⟨Z1527,(R (R Z6803 u4 4) u68 68),Z1527,Z1527⟩,Z2541,Z3380⟩,⟨⟨Z908,(R Z5090 u14 14),Z908,Z908⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7027 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2800 u102 102),Z3642⟩,⟨⟨Z1111,(R Z5399 u48 48),Z1111,Z1111⟩,⟨Z2135,Z7754,Z2135,Z2135⟩,(R u57 Z2951 57),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4084,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1151 21),(R Z5568 u48 48),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2162,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z4400,(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨Z1394,(R (R Z6729 u4 4) u68 68),Z1394,Z1394⟩,(R (R Z2354 u14 14) u38 38),Z3265⟩,⟨⟨Z715,(R Z4666 u48 48),Z715,Z715⟩,⟨(R u27 Z1554 27),(R (R Z6850 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2593 u116 116),Z3491⟩,⟨⟨(R u27 Z954 27),(R Z5116 u14 14),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1799,(R (R Z7234 u52 52) u116 116),Z1799,Z1799⟩,Z2839,Z3716⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4152 u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1202,(R Z5688 u48 48),Z1202,Z1202⟩,(R u108 Z2251 108),(R u121 Z3142 121)⟩,⟨⟨Z491,Z4476,Z491,Z491⟩,⟨(R u91 Z1426 91),(R (R Z6750 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R Z2404 u39 39) u48 48),Z3299⟩,⟨⟨Z764,Z4724,Z764,Z764⟩,⟨(R u91 Z1592 91),(R (R (R (R Z6879 u4 4) u52 52) u68 68) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3563⟩,⟨⟨Z1026,(R Z5151 u14 14),Z1026,Z1026⟩,⟨(R u101 Z1895 101),(R (R Z7388 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u40 Z2873 40),Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4232,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1236,Z5760,Z1236,Z1236⟩,(R u108 Z2268 108),Z3187⟩,⟨⟨(R u91 Z548 91),Z4552,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1501,(R (R Z6773 u4 4) u68 68),Z1501,Z1501⟩,Z2464,Z3316⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5074 u14 14),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1647,Z6982,Z1647,Z1647⟩,(R Z2776 u38 38),Z3598⟩,⟨⟨(R u21 Z1098 21),(R Z5185 u14 14),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u48 48),(R (R Z7674 u52 52) u116 116),(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u48 48),(R (R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40) u48 48)⟩,(R u121 Z2931 121),Z3829⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z4316,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1349,(R Z5852 u48 48),Z1349,Z1349⟩,(R u37 Z2296 37),Z3209⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4612,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨Z1532,(R (R Z6823 u4 4) u68 68),Z1532,Z1532⟩,Z2558,Z3388⟩,⟨⟨Z918,(R Z5094 u14 14),Z918,Z918⟩,⟨Z1726,(R (R Z7033 u52 52) u116 116),Z1726,Z1726⟩,(R Z2805 u102 102),Z3661⟩,⟨⟨Z1115,Z5441,Z1115,Z1115⟩,⟨(R Z2141 u44 44),Z7761,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 Z2955 57),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4108,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1164 21),Z5602,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R (R Z2193 u44 44) u59 59),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u1 Z411 1),Z4416,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1398 27),(R (R Z6734 u4 4) u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2371,Z3271⟩,⟨⟨(R Z720 u80 80),Z4676,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u27 Z1564 27),(R (R Z6854 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2616 u52 52) u59 59),Z3509⟩,⟨⟨(R u91 Z977 91),(R Z5129 u14 14),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1814,(R (R Z7279 u52 52) u116 116),Z1814,Z1814⟩,Z2853,Z3722⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4168 u14 14),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1212,Z5716,Z1212,Z1212⟩,(R u108 Z2255 108),(R u121 Z3150 121)⟩,⟨⟨Z501,Z4512,Z501,Z501⟩,⟨(R u91 Z1430 91),(R (R Z6755 u4 4) u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2417,Z3303⟩,⟨⟨Z770,Z4988,Z770,Z770⟩,⟨Z1606,(R (R Z6883 u4 4) u68 68),Z1606,Z1606⟩,(R u101 Z2734 101),Z3569⟩,⟨⟨(R (R Z1041 u68 68) u116 116),(R (R Z5158 u14 14) u48 48),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u101 Z1901 101),Z7513,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2887,Z3786⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4260,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1242,Z5782,Z1242,Z1242⟩,(R u108 Z2272 108),Z3195⟩,⟨⟨(R u91 Z557 91),Z4568,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1507,(R (R Z6777 u4 4) u68 68),Z1507,Z1507⟩,(R u57 Z2490 57),Z3326⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z5081 u14 14) u48 48),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1655 u80 80),Z6992,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2781,Z3619⟩,⟨⟨(R u21 Z1102 21),(R Z5190 u14 14),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u57 Z2076 57),(R (R Z7683 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2940 121),Z3837⟩⟩,⟨⟨⟨(R Z298 u102 102),Z4336,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1355 u89 89),Z5872,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u101 Z2311 101),(R Z3233 u59 59)⟩,⟨⟨Z665,Z4628,Z665,Z665⟩,⟨Z1538,(R (R Z6829 u4 4) u68 68),Z1538,Z1538⟩,Z2573,Z3432⟩,⟨⟨Z925,(R Z5098 u14 14),Z925,Z925⟩,⟨Z1752,(R (R Z7124 u52 52) u116 116),Z1752,Z1752⟩,Z2811,Z3670⟩,⟨⟨Z1135,(R Z5457 u48 48),Z1135,Z1135⟩,⟨(R u108 Z2147 108),(R (R Z7783 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2975 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4126 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,(R Z5633 u48 48),Z1182,Z1182⟩,(R u108 Z2198 108),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z450 65),Z4436,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1402 27),(R (R Z6739 u4 4) u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2379 u102 102),Z3279⟩,⟨⟨(R u16 Z726 16),Z4692,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1571 27),(R (R Z6871 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2641 u116 116) u123 123),Z3517⟩,⟨⟨Z985,(R Z5135 u14 14),Z985,Z985⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),Z7333,(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,Z2857,Z3745⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4180 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1224 u8 8),(R Z5736 u48 48),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u108 Z2259 108),Z3172⟩,⟨⟨Z508,(R Z4526 u48 48),Z508,Z508⟩,⟨(R Z1470 u25 25),(R (R Z6761 u4 4) u68 68),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2427,Z3307⟩,⟨⟨(R Z774 u80 80),(R Z5058 u14 14),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u16 Z1622 16),(R (R Z6928 u52 52) u116 116),(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z2753,Z3575⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z5172 u14 14) u48 48),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1996 101),(R (R Z7639 u52 52) u116 116),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z2906 u104 104) u116 116),Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4280,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u72 Z1246 72),Z5813,(R u72 Z1246 72),(R u72 Z1246 72)⟩,(R u37 Z2278 37),Z3200⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4584,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1515,(R (R Z6797 u4 4) u68 68),Z1515,Z1515⟩,(R u121 Z2525 121),Z3373⟩,⟨⟨Z898,(R Z5086 u14 14),Z898,Z898⟩,⟨Z1659,Z6999,Z1659,Z1659⟩,Z2790,Z3635⟩,⟨⟨Z1106,Z5264,Z1106,Z1106⟩,⟨(R u121 Z2109 121),(R (R Z7719 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2947 57),Z3854⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4360,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6717 u4 4) u68 68),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u101 Z2320 101),Z3246⟩,⟨⟨Z670,Z4648,Z670,Z670⟩,⟨Z1542,(R (R (R (R Z6835 u4 4) u52 52) u68 68) u116 116),Z1542,Z1542⟩,Z2585,Z3446⟩,⟨⟨Z931,(R Z5103 u14 14),Z931,Z931⟩,⟨Z1762,(R (R Z7163 u52 52) u116 116),Z1762,Z1762⟩,Z2821,Z3692⟩,⟨⟨Z1139,(R Z5490 u48 48),Z1139,Z1139⟩,⟨(R u108 Z2154 108),(R (R Z7792 u52 52) u116 116),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2979 121),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1148,Z5529,Z1148,Z1148⟩,⟨(R u108 Z2159 108),(R (R Z7844 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨Z352,Z4384,Z352,Z352⟩,⟨(R u91 Z1388 91),(R (R Z6726 u4 4) u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2350 u38 38) u48 48),(R Z3262 u123 123)⟩,⟨⟨Z706,(R Z4660 u48 48),Z706,Z706⟩,⟨Z1551,(R (R (R (R Z6844 u4 4) u52 52) u68 68) u116 116),Z1551,Z1551⟩,(R Z2590 u116 116),Z3472⟩,⟨⟨Z936,(R Z5113 u14 14),Z936,Z936⟩,⟨(R Z1786 u39 39),Z7186,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R Z2831 u39 39),Z3710⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4136 u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1196 u85 85),Z5659,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2214,(R u121 Z3136 121)⟩,⟨⟨(R Z480 u14 14),Z4464,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1423 91),(R (R Z6746 u4 4) u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2395,Z3296⟩,⟨⟨Z737,Z4712,Z737,Z737⟩,⟨(R u91 Z1586 91),(R (R Z6876 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2700,Z3545⟩,⟨⟨(R (R Z1013 u4 4) u52 52),(R Z5148 u14 14),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u37 Z1885 37),Z7368,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2863,Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4216,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1232,Z5750,Z1232,Z1232⟩,(R u108 Z2265 108),Z3180⟩,⟨⟨(R u27 Z522 27),Z4540,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z6768 u4 4) u68 68),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2433,Z3313⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),(R Z5069 u14 14),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48)⟩,⟨Z1636,Z6973,Z1636,Z1636⟩,Z2768,Z3593⟩,⟨⟨Z1095,(R Z5179 u14 14),Z1095,Z1095⟩,⟨(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u48 48),Z7650,(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u48 48),(R (R u40 (R (R Z2032 u38 38) u39 39) 40) u48 48)⟩,(R u57 Z2917 57),Z3823⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4304,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1329 u25 25),(R Z5849 u48 48),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u37 Z2290 37),Z3206⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4600,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨Z1529,(R (R Z6804 u4 4) u68 68),Z1529,Z1529⟩,Z2547,Z3382⟩,⟨⟨Z911,(R Z5091 u14 14),Z911,Z911⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7029,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2802 u102 102),Z3644⟩,⟨⟨Z1112,Z5431,Z1112,Z1112⟩,⟨(R Z2138 u44 44),(R (R Z7755 u52 52) u116 116),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z2952 57),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4088,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1152 21),Z5583,(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2163,(R u108 Z3090 108)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z4404,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u27 Z1395 27),(R (R Z6730 u4 4) u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R (R Z2355 u14 14) u38 38) u48 48),Z3266⟩,⟨⟨Z716,(R Z4668 u48 48),Z716,Z716⟩,⟨(R u27 Z1558 27),(R (R Z6851 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2594,Z3495⟩,⟨⟨(R u91 Z967 91),(R Z5125 u14 14),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1801,(R (R Z7244 u52 52) u116 116),Z1801,Z1801⟩,Z2841,Z3718⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4154 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1206,(R Z5689 u48 48),Z1206,Z1206⟩,(R u108 Z2252 108),(R u121 Z3143 121)⟩,⟨⟨Z497,Z4500,Z497,Z497⟩,⟨(R u91 Z1427 91),(R (R Z6752 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R Z2406 u39 39) u48 48),Z3300⟩,⟨⟨Z765,Z4728,Z765,Z765⟩,⟨(R u91 Z1596 91),(R (R (R (R Z6880 u4 4) u52 52) u68 68) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3564⟩,⟨⟨(R Z1037 u116 116),(R Z5153 u14 14),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1896 101),Z7390,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u40 Z2875 40),Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4240,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u72 Z1237 72),Z5767,(R u72 Z1237 72),(R u72 Z1237 72)⟩,(R u108 Z2269 108),Z3192⟩,⟨⟨(R u91 Z550 91),Z4556,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1502,(R (R Z6774 u4 4) u68 68),Z1502,Z1502⟩,(R u108 Z2467 108),Z3317⟩,⟨⟨(R u65 Z859 65),(R Z5076 u14 14),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1650,Z6983,Z1650,Z1650⟩,(R Z2777 u38 38),Z3599⟩,⟨⟨(R u21 Z1099 21),(R Z5187 u14 14),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u48 48),(R (R Z7678 u52 52) u116 116),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u48 48),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u48 48)⟩,(R u121 Z2932 121),Z3830⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4327,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1350,Z5869,Z1350,Z1350⟩,(R u101 Z2304 101),Z3210⟩,⟨⟨Z647,Z4616,Z647,Z647⟩,⟨Z1534,(R (R (R (R Z6825 u4 4) u52 52) u68 68) u116 116),Z1534,Z1534⟩,Z2559,Z3390⟩,⟨⟨Z920,(R (R Z5095 u14 14) u48 48),Z920,Z920⟩,⟨(R Z1734 u38 38),Z7058,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2806,Z3663⟩,⟨⟨Z1132,Z5443,Z1132,Z1132⟩,⟨(R Z2143 u44 44),(R (R Z7763 u52 52) u116 116),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u57 Z2956 57),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4112,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1168,Z5604,Z1168,Z1168⟩,(R (R Z2194 u44 44) u59 59),Z3105⟩,⟨⟨(R u65 Z434 65),Z4420,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1399 27),(R (R Z6736 u4 4) u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2374,Z3273⟩,⟨⟨(R Z721 u80 80),Z4680,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1565 27),(R (R Z6855 u4 4) u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2618 u52 52) u59 59),Z3510⟩,⟨⟨(R u91 Z979 91),(R (R Z5131 u14 14) u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1817,(R (R Z7283 u52 52) u116 116),Z1817,Z1817⟩,Z2854,Z3724⟩⟩,⟨⟨⟨Z35,(R Z4172 u14 14),Z35,Z35⟩,⟨Z1214,(R Z5732 u48 48),Z1214,Z1214⟩,(R u108 Z2256 108),Z3155⟩,⟨⟨Z504,Z4516,Z504,Z504⟩,⟨Z1446,(R (R Z6758 u4 4) u68 68),Z1446,Z1446⟩,Z2418,Z3304⟩,⟨⟨(R Z771 u80 80),Z5020,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u16 Z1616 16),Z6891,(R u16 Z1616 16),(R u16 Z1616 16)⟩,(R u101 Z2738 101),Z3570⟩,⟨⟨(R u21 Z1044 21),(R Z5162 u14 14),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1902 101),Z7519,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2889,Z3789⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4264,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u72 Z1243 72),Z5788,(R u72 Z1243 72),(R u72 Z1243 72)⟩,(R u108 Z2273 108),Z3196⟩,⟨⟨Z560,Z4572,Z560,Z560⟩,⟨Z1509,(R (R Z6778 u4 4) u68 68),Z1509,Z1509⟩,(R u57 Z2493 57),Z3339⟩,⟨⟨Z883,(R Z5083 u14 14),Z883,Z883⟩,⟨(R Z1656 u80 80),Z6996,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2784,Z3620⟩,⟨⟨(R u21 Z1103 21),(R Z5191 u14 14),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u121 Z2096 121),(R (R Z7684 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2942 121),Z3839⟩⟩,⟨⟨⟨Z300,(R Z4344 u48 48),Z300,Z300⟩,⟨(R Z1356 u89 89),(R (R Z6713 u4 4) u68 68),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u101 Z2313 101),(R Z3234 u59 59)⟩,⟨⟨Z666,Z4636,Z666,Z666⟩,⟨Z1539,(R (R Z6830 u4 4) u68 68),Z1539,Z1539⟩,Z2574,Z3433⟩,⟨⟨Z927,(R Z5099 u14 14),Z927,Z927⟩,⟨(R Z1759 u102 102),Z7132,(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2813,Z3689⟩,⟨⟨Z1136,Z5460,Z1136,Z1136⟩,⟨Z2148,(R (R Z7787 u52 52) u116 116),Z2148,Z2148⟩,(R u121 Z2976 121),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4128 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1183,(R Z5634 u48 48),Z1183,Z1183⟩,(R u108 Z2201 108),(R u57 Z3112 57)⟩,⟨⟨(R Z455 u89 89),(R Z4444 u48 48),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u27 Z1403 27),(R (R Z6742 u4 4) u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2380 u102 102),Z3282⟩,⟨⟨(R u16 Z728 16),Z4696,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1572 27),(R (R Z6872 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R Z2642 u116 116) u123 123),Z3519⟩,⟨⟨Z989,(R Z5136 u14 14),Z989,Z989⟩,⟨(R u108 Z1846 108),Z7338,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2858,Z3746⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4184 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1225 u8 8),(R Z5737 u48 48),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u108 Z2260 108),Z3173⟩,⟨⟨Z509,(R Z4528 u48 48),Z509,Z509⟩,⟨Z1483,(R (R Z6762 u4 4) u68 68),Z1483,Z1483⟩,Z2429,Z3308⟩,⟨⟨(R Z775 u80 80),(R Z5059 u14 14),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u16 Z1625 16),Z6948,(R u16 Z1625 16),(R u16 Z1625 16)⟩,Z2755,Z3577⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z5174 u14 14) u48 48),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1997 101),Z7643,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R Z2908 u104 104) u116 116),Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4288 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u72 Z1247 72),(R Z5819 u48 48),(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R u37 Z2281 37),Z3201⟩,⟨⟨(R u108 Z595 108),Z4587,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1518,(R (R Z6800 u4 4) u68 68),Z1518,Z1518⟩,(R u121 Z2529 121),Z3375⟩,⟨⟨Z901,(R Z5087 u14 14),Z901,Z901⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7005 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2792,Z3637⟩,⟨⟨Z1107,(R Z5294 u48 48),Z1107,Z1107⟩,⟨Z2112,(R (R Z7723 u52 52) u116 116),Z2112,Z2112⟩,(R u57 Z2948 57),Z3858⟩⟩,⟨⟨⟨(R u72 Z331 72),Z4364,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1379 91),(R (R Z6719 u4 4) u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2322 101),Z3251⟩,⟨⟨Z702,(R Z4652 u48 48),Z702,Z702⟩,⟨Z1544,(R (R Z6837 u4 4) u68 68),Z1544,Z1544⟩,Z2586,Z3447⟩,⟨⟨Z932,(R Z5105 u14 14),Z932,Z932⟩,⟨(R Z1763 u102 102),Z7165,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2824,Z3694⟩,⟨⟨Z1140,Z5495,Z1140,Z1140⟩,⟨(R u108 Z2155 108),(R (R Z7833 u52 52) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2980 121),Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22027 ok22027)
