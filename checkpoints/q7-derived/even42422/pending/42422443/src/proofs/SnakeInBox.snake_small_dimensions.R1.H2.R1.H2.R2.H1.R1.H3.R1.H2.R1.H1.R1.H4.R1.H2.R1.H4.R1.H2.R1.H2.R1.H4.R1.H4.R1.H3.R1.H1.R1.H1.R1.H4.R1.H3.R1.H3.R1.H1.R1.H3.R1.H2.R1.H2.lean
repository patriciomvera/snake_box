import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s25535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 12416524425) (lf 1080981569856520236) (lf 12416524425) (lf 12416524425)) (node (lf 13893165199) (lf 8707863122861712195676) (lf 13893165199) (lf 13893165199)) (lf 8855513644349823500462)) (node (node (lf 927837191354310790) (lf 900827139132686376) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 417811) (lf 9127780360) (lf 417811) (lf 417811)) (lf 16711950489) (lf 16846119099)) (node (node (lf 102815008792731) (lf 131954817695755) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860061) (lf 107761266884616) (lf 68723570860061) (lf 68723570860061)) (lf 140202699579551) (lf 3162383)) (node (node (lf 35736342749209) (lf 131956697333860) (lf 35736342749209) (lf 35736342749209)) (node (lf 1597507) (lf 120959433146436) (lf 1597507) (lf 1597507)) (lf 16175112393) (lf 3162439))) (node (node (node (lf 873787397950718084) (lf 107214867136570) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 61026049777679) (lf 9150449850652492824628) (lf 61026049777679) (lf 61026049777679)) (lf 8043744303020015894674) (lf 2056403)) (node (node (lf 14295670937) (lf 1008913530458210348) (lf 14295670937) (lf 14295670937)) (node (lf 1515671) (lf 10738393120) (lf 1515671) (lf 1515671)) (lf 8255135771) (lf 139104127525053)) (node (node (lf 121506840682651) (lf 1117010368419266646) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472891) (lf 8707709954294892953608) (lf 139101174472891) (lf 139101174472891)) (lf 6510321697) (lf 3244315)) (node (node (lf 106113677910161) (lf 8264952078723155656732) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172895966150788) (lf 129757271130206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315742819) (lf 3391829))) (node (node (node (lf 13355786375) (lf 954870333587488792) (lf 13355786375) (lf 13355786375)) (node (lf 16040583343) (lf 8265105220901695832128) (lf 16040583343) (lf 16040583343)) (lf 1745093) (lf 16712114389)) (node (node (lf 7895918115861830975622) (lf 963877534721294388) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 2023504) (lf 3825541145) (lf 3825541145)) (lf 12839492374438441861204) (lf 140203773386943)) (node (node (lf 17044242358287) (lf 131956831969382) (lf 17044242358287) (lf 17044242358287)) (node (lf 9298023808194401697964) (lf 108861181181966) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 7852630117) (lf 3408175)) (node (node (lf 1335331) (lf 9150611967044938924060) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 891797393983979546) (lf 44535120453641) (lf 44535120453641)) (lf 68726792429613) (lf 3211615))) (node (node (node (lf 7379382255801213173892) (lf 1116999920441557020) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16174817453) (lf 9372062992111659581512) (lf 16174817453) (lf 16174817453)) (lf 122609976631495) (lf 2039929)) (node (node (lf 1253513) (lf 1144021520219095098) (lf 1253513) (lf 1253513)) (node (lf 105016045559963) (lf 1112496870838009888) (lf 105016045559963) (lf 105016045559963)) (lf 9298167940976811278492) (lf 1729451534465302624)) (node (node (lf 122606218076311) (lf 1008893187614048286) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325103) (lf 107762877497376) (lf 12819325103) (lf 12819325103)) (lf 15504007367) (lf 3473723)) (node (node (lf 6912598055) (lf 9298167911833444024360) (lf 6912598055) (lf 6912598055)) (node (lf 1679555) (lf 8707755018878469062716) (lf 1679555) (lf 1679555)) (lf 9298240007367613317292) (lf 3211631)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 102266259734690) (lf 1117024660526923820) (lf 102266259734690) (lf 102266259734690)) (lf 1071978770998018190) (lf 16175194349)) (node (node (lf 10805715081) (lf 1008913530189774888) (lf 10805715081) (lf 10805715081)) (node (lf 1466515) (lf 891811141637423112) (lf 1466515) (lf 1466515)) (lf 1117010369560772760) (lf 8389615709)) (node (node (lf 981871590655615122) (lf 1144024269602144328) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738221912093) (lf 122054918258696) (lf 35738221912093) (lf 35738221912093)) (lf 9371954918371161129118) (lf 3293455)) (node (node (lf 53330676293657) (lf 1080958478769815576) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630403) (lf 13288210502) (lf 1630403) (lf 1630403)) (lf 15369576617) (lf 3457353))) (node (node (node (lf 1122437) (lf 116561319952468) (lf 1122437) (lf 1122437)) (node (lf 11142328850567594819598) (lf 1144046258828066868) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 12544308438262509879364) (lf 2007157)) (node (node (lf 954862087519273106) (lf 1116999921515298860) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1564839) (lf 16577429564) (lf 1564839) (lf 1564839)) (lf 14832853147) (lf 1139548160517701820)) (node (node (lf 12684894365) (lf 1035951072684589152) (lf 12684894365) (lf 12684894365)) (node (lf 103916399599773) (lf 8117459179931387346952) (lf 103916399599773) (lf 103916399599773)) (lf 15101321377) (lf 3440927)) (node (node (lf 106113677893777) (lf 7822284264148849655836) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027664485213765386246) (lf 693632413309550606) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16040960235) (lf 3408215))) (node (node (node (lf 13355901063) (lf 1116999920173121560) (lf 13355901063) (lf 13355901063)) (node (lf 12953444525) (lf 9371954901322555981888) (lf 12953444525) (lf 12953444525)) (lf 16443482325) (lf 16980549813)) (node (node (lf 1261038684137005078) (lf 131954483036212) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12416622761) (lf 14899634270) (lf 12416622761) (lf 12416622761)) (lf 12839492374438441811996) (lf 1148553160883421374)) (node (node (lf 52231030431759) (lf 136355549569144) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362592315) (lf 129751902421006) (lf 4362592315) (lf 4362592315)) (lf 15369789637) (lf 3391797)) (node (node (lf 6778331171) (lf 7084360459103108497438) (lf 6778331171) (lf 6778331171)) (node (lf 13490512069) (lf 8707745996286051516448) (lf 13490512069) (lf 13490512069)) (lf 13429788191944845590572) (lf 3342687))) (node (node (node (lf 7379454317793767399556) (lf 878307491057238046) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16174620817) (lf 9150621006130030886998) (lf 16174620817) (lf 16174620817)) (lf 15101255881) (lf 2039993)) (node (node (lf 12416458905) (lf 1008913531800387648) (lf 12416458905) (lf 12416458905)) (node (lf 12819325083) (lf 107764152664132) (lf 12819325083) (lf 12819325083)) (lf 69825498701911) (lf 3162371)) (node (node (lf 122606218043535) (lf 1008900884195442732) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 122056528871456) (lf 17114325167) (lf 17114325167)) (lf 131407143297191) (lf 3195197)) (node (node (lf 11745419427) (lf 7379508371979579588652) (lf 11745419427) (lf 11745419427)) (node (lf 1794255) (lf 8707854102468317904964) (lf 1794255) (lf 1794255)) (lf 69826438324271) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 107215269134347) (lf 1335429) (lf 1335429)) (node (lf 128655344124066) (lf 1080987067548958766) (lf 128655344124066) (lf 128655344124066)) (lf 22549364817) (lf 811091)) (node (node (lf 5570256915) (lf 1116999921246863400) (lf 5570256915) (lf 5570256915)) (node (lf 12685090997) (lf 9529876494) (lf 12685090997) (lf 12685090997)) (lf 6376104027) (lf 8389369917)) (node (node (lf 1286173) (lf 1035944475614822484) (lf 1286173) (lf 1286173)) (node (lf 68723570810925) (lf 5903597689503081414664) (lf 68723570810925) (lf 68723570810925)) (lf 53332690051153) (lf 3522835)) (node (node (lf 10625756967207516225560) (lf 7895963154052764991516) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 55531042054213) (lf 130855172161606) (lf 55531042054213) (lf 55531042054213)) (lf 1117024664420122824) (lf 3342667))) (node (node (node (lf 1006706695) (lf 16107724944) (lf 1006706695) (lf 1006706695)) (node (lf 1958063) (lf 1080987068354265146) (lf 1958063) (lf 1958063)) (lf 14295916741) (lf 8121131061)) (node (node (lf 1237015) (lf 1008913530592428078) (lf 1237015) (lf 1237015)) (node (lf 9076653869361316282518) (lf 16577495108) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 14698569883) (lf 8523735135)) (node (node (lf 990895282853224602) (lf 1117015865977405536) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139101174472885) (lf 8191345235418162102280) (lf 139101174472885) (lf 139101174472885)) (lf 7181492323) (lf 3244321)) (node (node (lf 123705863905425) (lf 8265042150715703230492) (lf 123705863905425) (lf 123705863905425)) (node (lf 8486466157489772093634) (lf 8707583856803861233678) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16040943843) (lf 3539287))) (node (node (node (lf 40133852209157) (lf 878300893853155356) (lf 40133852209157) (lf 40133852209157)) (node (lf 16174669993) (lf 1144046259633373248) (lf 16174669993) (lf 16174669993)) (lf 12618104422856248672278) (lf 991351)) (node (node (lf 10268893321) (lf 878307492936286266) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 15839158380) (lf 12953526425) (lf 12953526425)) (lf 123709890863261) (lf 8523849793)) (node (node (lf 105014166282395) (lf 1144050657881211000) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341807) (lf 107762474844186) (lf 4228341807) (lf 4228341807)) (lf 1099008066820260036) (lf 3408183)) (node (node (lf 6778429481) (lf 1080987066475216926) (lf 6778429481) (lf 6778429481)) (node (lf 1646789) (lf 999887084515360800) (lf 1646789) (lf 1646789)) (lf 139104396091565) (lf 3457383))) (node (node (node (lf 1215988393071165446) (lf 1026927928028200990) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1080959579624636560) (lf 1135039062526099552) (lf 1080959579624636560) (lf 1080959579624636560)) (lf 16711868569) (lf 114248139091603012690067514)) (node (node (lf 32437673631771) (lf 1116999922857476160) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026805) (lf 108863664291910) (lf 35738222026805) (lf 35738222026805)) (lf 69825364418591) (lf 3416479)) (node (node (lf 8191210140627843104918) (lf 1008905282241953844) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362575905) (lf 108864268189756) (lf 4362575905) (lf 4362575905)) (lf 15504023753) (lf 3408193)) (node (node (lf 15503515783) (lf 8264979109117012951084) (lf 15503515783) (lf 15503515783)) (node (lf 1925339) (lf 1071965570347958342) (lf 1925339) (lf 1925339)) (lf 1648386740300103726) (lf 3539315)))) (node (node (node (node (lf 1597575) (lf 107213659177000) (lf 1597575) (lf 1597575)) (node (lf 1941677) (lf 9150422829054728552500) (lf 1941677) (lf 1941677)) (lf 6107619411) (lf 2007251)) (node (node (lf 1728659) (lf 878307491996762156) (lf 1728659) (lf 1728659)) (node (lf 93696104730989123072213014) (lf 12013748250) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6376087635) (lf 139105067049149)) (node (node (lf 51131384602653) (lf 1144030866671910996) (lf 51131384602653) (lf 51131384602653)) (node (lf 95509714830349899516968988) (lf 8117288043145546956808) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 53332689952801) (lf 3490073)) (node (node (lf 123705863954589) (lf 1080958479038251036) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172896167502018) (lf 15972810832) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1117024664419893416) (lf 3260753))) (node (node (node (lf 4764852231) (lf 878287699444989976) (lf 4764852231) (lf 4764852231)) (node (lf 16040583343) (lf 8265042170506912530496) (lf 16040583343) (lf 16040583343)) (lf 14832804037) (lf 7852564565)) (node (node (lf 5838725143) (lf 1135014320159031342) (lf 5838725143) (lf 5838725143)) (node (lf 8120639541) (lf 16577511494) (lf 8120639541) (lf 8120639541)) (lf 68725718605909) (lf 69826438225983)) (node (node (lf 18144022421519) (lf 131956697751652) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100905971885) (lf 84671925010446) (lf 139100905971885) (lf 139100905971885)) (lf 1876069) (lf 3326245)) (node (node (lf 8265006124671624773784) (lf 8412724189696705167388) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8486466157489704943750) (lf 8707583863400931000346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056427) (lf 3277149))) (node (node (node (lf 9740205152082650513412) (lf 963877533110681628) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953428137) (lf 1080987069293789256) (lf 12953428137) (lf 12953428137)) (lf 14430134471) (lf 2040055)) (node (node (lf 10805780617) (lf 1026927929907249210) (lf 10805780617) (lf 10805780617)) (node (lf 1531963) (lf 15973376110) (lf 1531963) (lf 1531963)) (lf 139103053652125) (lf 8389599329)) (node (node (lf 105014166282383) (lf 1134992877669023772) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341871) (lf 122056126218266) (lf 8523341871) (lf 8523341871)) (lf 13208400242012121219110) (lf 3522871)) (node (node (lf 10773348927599370584068) (lf 8265006128515753967656) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 876635) (lf 8707854082677108604960) (lf 876635) (lf 876635)) (lf 9298240007368016167084) (lf 3195245))) (node (node (node (lf 783713206245908614) (lf 1144021518340046878) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1466419) (lf 1144052859924365436) (lf 1466419) (lf 1466419)) (lf 16711852233) (lf 16980598971)) (node (node (lf 85232590831888008332066826) (lf 963880284506996808) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33539064504349) (lf 78074452492296) (lf 33539064504349) (lf 33539064504349)) (lf 12913288357932668993566) (lf 3178761)) (node (node (lf 1318945) (lf 1008916277358231624) (lf 1318945) (lf 1318945)) (node (lf 12953559225) (lf 129754989428796) (lf 12953559225) (lf 12953559225)) (lf 16175128745) (lf 3227973)) (node (node (lf 3825541129) (lf 9298023798844391161900) (lf 3825541129) (lf 3825541129)) (node (lf 15906611405) (lf 1071977664975962192) (lf 15906611405) (lf 15906611405)) (lf 140203907735727) (lf 3424633))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 1515689) (lf 8412724198492798189612) (lf 1515689) (lf 1515689)) (node (lf 16040845519) (lf 8781713149551467921500) (lf 16040845519) (lf 16040845519)) (lf 9372026984762365821102)) (node (node (lf 88520417992841) (lf 954870334661230632) (lf 88520417992841) (lf 88520417992841)) (node (lf 1482931) (lf 16577003528) (lf 1482931) (lf 1482931)) (lf 16711753881) (lf 9372081034554964132026)) (node (node (lf 102815008776339) (lf 131954818703432) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738221977645) (lf 108860778528776) (lf 35738221977645) (lf 35738221977645)) (lf 9371954918371161194702) (lf 3211535)) (node (node (lf 53328528793625) (lf 136355549151352) (lf 53328528793625) (lf 53328528793625)) (node (lf 565315) (lf 122058944790596) (lf 565315) (lf 565315)) (lf 16175112361) (lf 3211591))) (node (node (node (lf 73733) (lf 107215269789760) (lf 73733) (lf 73733)) (node (lf 61027123585039) (lf 9371810779537410097204) (lf 61027123585039) (lf 61027123585039)) (lf 1744981) (lf 2056371)) (node (node (lf 14295670941) (lf 1026927928967725100) (lf 14295670941) (lf 14295670941)) (node (lf 2023609) (lf 16577200160) (lf 2023609) (lf 2023609)) (lf 14967087323) (lf 1139548161054703836)) (node (node (lf 12684861595) (lf 1135024766928781398) (lf 12684861595) (lf 12684861595)) (node (lf 103916399665325) (lf 7305793433487435923464) (lf 103916399665325) (lf 103916399665325)) (lf 6510223393) (lf 3277083)) (node (node (lf 123708011454623) (lf 1080962877084827676) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 130856782774366) (lf 1630279) (lf 1630279)) (lf 8255283307) (lf 3490133))) (node (node (node (lf 10134610055) (lf 1008913529116033048) (lf 10134610055) (lf 10134610055)) (node (lf 16040452239) (lf 8412724209487914467392) (lf 16040452239) (lf 16040452239)) (lf 2007253) (lf 16712114357)) (node (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 14765416540) (lf 8120639529) (lf 8120639529)) (lf 12839366271999406669852) (lf 1148555360443678942)) (node (node (lf 34636696870927) (lf 1117019164512288870) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298023808194401632412) (lf 9530114062) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 7315693637) (lf 3440943)) (node (node (lf 1368227) (lf 9298185919634883772444) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 999883785980477466) (lf 44535120437257) (lf 44535120437257)) (lf 1639378441399517284) (lf 3277151))) (node (node (node (lf 7379454313395251101828) (lf 1135014318951071772) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16174653585) (lf 1080987070099095636) (lf 16174653585) (lf 16174653585)) (lf 9076798001593970114710) (lf 1693419988264583224)) (node (node (lf 1515673) (lf 900827140743299136) (lf 1515673) (lf 1515673)) (node (lf 12685107355) (lf 98417028759584) (lf 12685107355) (lf 12685107355)) (lf 9298154428528259072156) (lf 14167666970339759095872)) (node (node (lf 105014032031887) (lf 1116979578671136798) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 108862389141536) (lf 12819325087) (lf 12819325087)) (lf 16040911047) (lf 3506491)) (node (node (lf 11342766243) (lf 1144046258022760488) (lf 11342766243) (lf 11342766243)) (node (lf 1794253) (lf 8117459212916736180292) (lf 1794253) (lf 1794253)) (lf 1957999) (lf 3260783)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128654538801314) (lf 1144046258291195948) (lf 128654538801314) (lf 128654538801314)) (lf 184724396580936) (lf 16175194349)) (node (node (lf 87970662170760) (lf 1026927928699289640) (lf 87970662170760) (lf 87970662170760)) (node (lf 1482805) (lf 1112497968739041288) (lf 1482805) (lf 1482805)) (lf 1117015867253129368) (lf 68727731888189)) (node (node (lf 981886983952629915) (lf 963886881576763476) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723839311917) (lf 129751499767816) (lf 68723839311917) (lf 68723839311917)) (lf 9371954918370892693662) (lf 3326223)) (node (node (lf 10625612834976808796184) (lf 9298023787849274884120) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1728707) (lf 120959567364166) (lf 1728707) (lf 1728707)) (lf 16712081609) (lf 3162443))) (node (node (node (lf 13221568645) (lf 123158389719136) (lf 13221568645) (lf 13221568645)) (node (lf 1433767) (lf 8265006138411358617658) (lf 1433767) (lf 1433767)) (lf 1531287651155091538) (lf 8389599349)) (node (node (lf 954862087250788484) (lf 1135014320024813612) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1564823) (lf 13153894451) (lf 1564823) (lf 1564823)) (lf 14967070931) (lf 1139544861982818492)) (node (node (lf 14832378013) (lf 131956428505099) (lf 14832378013) (lf 14832378013)) (node (lf 139100906021021) (lf 8191246156226359771144) (lf 139100906021021) (lf 139100906021021)) (lf 15101304993) (lf 3490079)) (node (node (lf 123705863938193) (lf 7896071240443822080028) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736542807803314182) (lf 6936696425724523053070) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15906726115) (lf 3424599))) (node (node (node (lf 13356032135) (lf 1135014318682636312) (lf 13356032135) (lf 13356032135)) (node (lf 16174669997) (lf 9298185939426093072448) (lf 16174669997) (lf 16174669997)) (lf 1761367) (lf 16443547861)) (node (node (lf 1261038683667218440) (lf 1116999922052169780) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12416622745) (lf 14899142750) (lf 12416622745) (lf 12416622745)) (lf 139103322218709) (lf 9408965512754617893054)) (node (node (lf 86441664369572614550798358) (lf 138554572824700) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592303) (lf 130851414065166) (lf 4362592303) (lf 4362592303)) (lf 16443613413) (lf 3506485)) (node (node (lf 6778429475) (lf 8265006123018195828766) (lf 6778429475) (lf 6778429475)) (node (lf 1646791) (lf 8117459193125526880288) (lf 1646791) (lf 1646791)) (lf 1639378441399468076) (lf 3514795))) (node (node (node (lf 122891) (lf 954870333990141982) (lf 122891) (lf 122891)) (node (lf 16174817425) (lf 1080990369439334496) (lf 16174817425) (lf 16174817425)) (lf 16711950551) (lf 2056315)) (node (node (lf 12416393353) (lf 1026927930309902400) (lf 12416393353) (lf 12416393353)) (node (lf 16845856923) (lf 135802840023108) (lf 16845856923) (lf 16845856923)) (lf 53332690001951) (lf 3195139)) (node (node (lf 122608365592719) (lf 131952939237420) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 129753110380576) (lf 17114325151) (lf 17114325151)) (lf 9076870067985174806694) (lf 3309885)) (node (node (lf 15503515811) (lf 8264952087519248678956) (lf 15503515811) (lf 15503515811)) (node (lf 1925327) (lf 990900775847329862) (lf 1925327) (lf 1925327)) (lf 69826438291503) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 107212585435160) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 9298167915131978907694) (lf 1417261) (lf 1417261)) (lf 184724396580936) (lf 111830139851395718072385586)) (node (node (lf 10109185075051814371347) (lf 1135014319756378152) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 16443187381) (lf 12013649934) (lf 16443187381) (lf 16443187381)) (lf 6241869907) (lf 68726792364093)) (node (node (lf 33537319477275) (lf 131955624009812) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570745373) (lf 8190993954647226564616) (lf 68723570745373) (lf 68723570745373)) (lf 6510338141) (lf 3375385)) (node (node (lf 10625756967207516209176) (lf 9150341751067296202780) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11953868501719538221060) (lf 14764703824) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1117024664420122792) (lf 3178833))) (node (node (node (lf 4764803079) (lf 136352529252472) (lf 4764803079) (lf 4764803079)) (node (lf 11745419407) (lf 1144046259230720058) (lf 11745419407) (lf 11745419407)) (lf 1745107) (lf 8389566565)) (node (node (lf 1677910035) (lf 1026927929101942830) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 13288128563) (lf 1515577) (lf 1515577)) (lf 16846119067) (lf 8523735103)) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 106115557073053) (lf 8707854069482969071624) (lf 106115557073053) (lf 106115557073053)) (lf 15504023779) (lf 3277089)) (node (node (lf 123708011454617) (lf 8265096193911231774748) (lf 123708011454617) (lf 123708011454617)) (node (lf 7896134315035445444742) (lf 7231970431693979353102) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846282987) (lf 3178845))) (node (node (node (lf 40134926082057) (lf 878304192388087836) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953444497) (lf 9372062987713613070400) (lf 12953444497) (lf 12953444497)) (lf 12618104419007622332438) (lf 1040503)) (node (node (lf 1253527) (lf 900827140340645946) (lf 1253527) (lf 1253527)) (node (lf 16711688377) (lf 15838666860) (lf 16711688377) (lf 16711688377)) (lf 139103322218653) (lf 8523817057)) (node (node (lf 122606352326811) (lf 1144052856904466556) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341791) (lf 108861986488346) (lf 4228341791) (lf 4228341791)) (lf 1892455) (lf 3424567)) (node (node (lf 6778429485) (lf 9371954882630858309662) (lf 6778429485) (lf 6778429485)) (node (lf 13490495625) (lf 1062937480238071840) (lf 13490495625) (lf 13490495625)) (lf 139104127590605) (lf 3506535))) (node (node (node (lf 1215997189164187654) (lf 131954482855966) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1080969475363537040) (lf 1144046261780856928) (lf 1080969475363537040) (lf 1080969475363537040)) (lf 15101239497) (lf 17114833147)) (node (node (lf 32437673615379) (lf 1135014321366990912) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738222026781) (lf 130849266335795) (lf 35738222026781) (lf 35738222026781)) (lf 12913288357932669026390) (lf 3514795)) (node (node (lf 8191210140627843104910) (lf 131954281414720) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362543137) (lf 12617121852) (lf 4362543137) (lf 4362543137)) (lf 15504023721) (lf 3547567)) (node (node (lf 8486285992611741450374) (lf 9150422824656682041388) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398220994) (lf 8707854103567829532742) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1648386740300070958) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 107213927612460) (lf 1335443) (lf 1335443)) (node (lf 15906349229) (lf 7379562419573154644020) (lf 15906349229) (lf 15906349229)) (lf 5839151123) (lf 2007219)) (node (node (lf 10403111059) (lf 900827139401121836) (lf 10403111059) (lf 10403111059)) (node (lf 1515699) (lf 16577151002) (lf 1515699) (lf 1515699)) (lf 8255168603) (lf 139104664527069)) (node (node (lf 10478164998020239958042) (lf 1008923977362178134) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 106115557187765) (lf 8191075019440519381000) (lf 106115557187765) (lf 106115557187765)) (lf 6510338081) (lf 3522841)) (node (node (lf 88521357598865) (lf 9150359765465805717532) (lf 88521357598865) (lf 88521357598865)) (node (lf 7822338331541218279556) (lf 122060555403356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1117024664285675688) (lf 3293521))) (node (node (node (lf 9597689991) (lf 878296495538143256) (lf 9597689991) (lf 9597689991)) (node (lf 16040452239) (lf 9150485886046581620800) (lf 16040452239) (lf 16040452239)) (lf 16443482325) (lf 7852564533)) (node (node (lf 10671562903) (lf 878307492533633076) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 655411) (lf 4362543145) (lf 4362543145)) (lf 53332555767837) (lf 140204578824415)) (node (node (lf 34636831121423) (lf 1117018065000661092) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100905971869) (lf 87970459942926) (lf 139100905971869) (lf 139100905971869)) (lf 7315693667) (lf 3375401)) (node (node (lf 8265006124671624773776) (lf 1080987066340999196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1646665) (lf 7231970438291049119770) (lf 1646665) (lf 1646665)) (lf 1941613) (lf 3293533))) (node (node (node (lf 9740205152083657170950) (lf 1008913529384468508) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11611218065) (lf 9298167929425630068808) (lf 11611218065) (lf 11611218065)) (lf 14967038151) (lf 2089207)) (node (node (lf 12416458905) (lf 131954483085370) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751533025091634) (lf 15972884590) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 9298167940976811344076) (lf 8389599297)) (node (node (lf 122606352326799) (lf 774706006990356510) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575611) (lf 129752707727386) (lf 12953575611) (lf 12953575611)) (lf 13208400238163494748198) (lf 3359035)) (node (node (lf 1368103) (lf 9298023796645367906344) (lf 1368103) (lf 1368103)) (node (lf 745483) (lf 8707863089876363362336) (lf 745483) (lf 745483)) (lf 8855504637150434525356) (lf 3244397))) (node (node (node (lf 927828394321764486) (lf 878296496611885096) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 434227) (lf 1466487) (lf 434227) (lf 434227)) (lf 16711852185) (lf 17114816747)) (node (node (lf 85232590957989897477251082) (lf 1008916280780783688) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723570860085) (lf 84671522357256) (lf 68723570860085) (lf 68723570860085)) (lf 140202833862871) (lf 3211529)) (node (node (lf 18144022470681) (lf 131954818285640) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953559201) (lf 130854501072956) (lf 12953559201) (lf 12953559201)) (lf 16711999689) (lf 3260741)) (node (node (lf 1333096278779019272) (lf 9371810775139363586092) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 129757137707204) (lf 1062971565098647632) (lf 129757137707204) (lf 129757137707204)) (lf 140203773452463) (lf 3449251))))) (node (node (node (node (node (lf 548871) (lf 3195259) (lf 548871) (lf 548871)) (node (lf 1384585) (lf 1080987067414741036) (lf 1384585) (lf 1384585)) (lf 14966972559) (lf 9372026984762097385646)) (node (node (lf 9731956873) (lf 963877533915988008) (lf 9731956873) (lf 9731956873)) (node (lf 1532083) (lf 882803942382665736) (lf 1532083) (lf 1532083)) (lf 1008923978503880856) (lf 2072701)) (node (node (lf 120409073901723) (lf 1117002671837872200) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738221977629) (lf 9127460872) (lf 35738221977629) (lf 35738221977629)) (lf 8265145767599913156766) (lf 3244303)) (node (node (lf 35736342732825) (lf 138554572406908) (lf 35736342732825) (lf 35736342732825)) (node (lf 581699) (lf 129755526299716) (lf 581699) (lf 581699)) (lf 16711983305) (lf 3227975))) (node (node (node (lf 4630585349) (lf 109960827043851) (lf 4630585349) (lf 4630585349)) (node (lf 1360121175480778766) (lf 1080987067951611956) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 51132995625029) (lf 1859795)) (node (node (lf 810733705035399300) (lf 131952938418187) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1564851) (lf 12616958003) (lf 1564851) (lf 1564851)) (lf 14832853203) (lf 1139548161054703804)) (node (node (lf 14832345243) (lf 1144031966183538774) (lf 14832345243) (lf 14832345243)) (node (lf 103916399665309) (lf 8117450172732132589576) (lf 103916399665309) (lf 103916399665309)) (lf 15101321437) (lf 3326235)) (node (node (lf 88521223381137) (lf 9150395794262824747036) (lf 88521223381137) (lf 88521223381137)) (node (lf 56630687899719) (lf 130857722298476) (lf 56630687899719) (lf 56630687899719)) (lf 7449960547) (lf 3539285))) (node (node (node (lf 11208351879) (lf 1026927927625547800) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 1080987068756918336) (lf 131403384938639) (lf 131403384938639)) (lf 134705007206597) (lf 16980549861)) (node (node (lf 18143619768329) (lf 1026927929504596020) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120639513) (lf 16577691740) (lf 8120639513) (lf 8120639513)) (lf 12839492374438441861148) (lf 1148555360443678910)) (node (node (lf 52228882915343) (lf 1135033563021803622) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298010295745849426076) (lf 120955809267726) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 7852564549) (lf 3457327)) (node (node (lf 1859747) (lf 1144046257217454108) (lf 1859747) (lf 1859747)) (node (lf 1477224663142154308) (lf 7231970441589584003104) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 1639370194860933164) (lf 3293535))) (node (node (node (lf 7379454317793297612932) (lf 1144021518205829148) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12953395345) (lf 1080987070233313366) (lf 12953395345) (lf 12953395345)) (lf 15101255893) (lf 2040053)) (node (node (lf 101715631349897) (lf 954870336271843392) (lf 101715631349897) (lf 101715631349897)) (node (lf 16845873339) (lf 882808885621522483) (lf 16845873339) (lf 16845873339)) (lf 9298167940976408625308) (lf 1729451534465105984)) (node (node (lf 122606218076303) (lf 1134993977180651550) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 10738073632) (lf 17114325179) (lf 17114325179)) (lf 16040911015) (lf 3522875)) (node (node (lf 11342766215) (lf 6641611587432091074604) (lf 11342766215) (lf 11342766215)) (node (lf 1925325) (lf 8707755023276515573828) (lf 1925325) (lf 1925325)) (lf 69826438324327) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3277185) (lf 1106053) (lf 1106053)) (node (lf 128655344124076) (lf 9150422825756193669166) (lf 128655344124076) (lf 128655344124076)) (lf 184724396580936) (lf 1974511)) (node (node (lf 1204243) (lf 1035935127954047016) (lf 1204243) (lf 1204243)) (node (lf 4094107701) (lf 98415418146824) (lf 4094107701) (lf 4094107701)) (lf 1117015867118911640) (lf 8389501021)) (node (node (lf 981886983818403986) (lf 1008922877850550356) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723839311901) (lf 130851011411976) (lf 68723839311901) (lf 68723839311901)) (lf 9371950412022486253726) (lf 3358995)) (node (node (lf 10625756950164884652056) (lf 1080987066072563736) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1859779) (lf 122059079008326) (lf 1859779) (lf 1859779)) (lf 16712081577) (lf 3195211))) (node (node (node (lf 1613957) (lf 125357412974692) (lf 1613957) (lf 1613957)) (node (lf 1564847) (lf 1080969476167958586) (lf 1564847) (lf 1564847)) (lf 1531287650685304900) (lf 8121131109)) (node (node (lf 954862087519223940) (lf 878307492130979886) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 2023615) (lf 13154803780) (lf 2023615) (lf 2023615)) (lf 16846151899) (lf 2089087)) (node (node (lf 121508719763613) (lf 131956428505155) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557138605) (lf 8707754990291166740488) (lf 106115557138605) (lf 106115557138605)) (lf 123709958095008) (lf 3178785)) (node (node (lf 123708011454621) (lf 8412580074508629049372) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736550504384708614) (lf 7231844330904412749838) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16846266603) (lf 3473751))) (node (node (node (lf 1122313) (lf 1144021517937393688) (lf 1122313) (lf 1122313)) (node (lf 12953444521) (lf 1117024661869101120) (lf 12953444521) (lf 12953444521)) (lf 52232641470535) (lf 16443547829)) (node (node (lf 10330428900450345598984) (lf 1135014320561684532) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622837) (lf 16577708126) (lf 16711622837) (lf 16711622837)) (lf 123709890928797) (lf 8523849849)) (node (node (lf 88521357615255) (lf 139654084452478) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592287) (lf 87971265249306) (lf 4362592287) (lf 4362592287)) (lf 15906676933) (lf 3522869)) (node (node (lf 3557138473) (lf 1080969474288910366) (lf 3557138473) (lf 3557138473)) (node (lf 13490512009) (lf 8707755003485306273824) (lf 13490512009) (lf 13490512009)) (lf 139104127639781) (lf 3359079))) (node (node (node (lf 221195) (lf 963877533244899358) (lf 221195) (lf 221195)) (node (lf 864786797510852752) (lf 9298194964217533874272) (lf 864786797510852752) (lf 864786797510852752)) (lf 15101255833) (lf 8389615707)) (node (node (lf 1269787) (lf 1035935129564659776) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1112511166905303108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 69825498701855) (lf 3227907)) (node (node (lf 7010483411371519295630) (lf 1144008873016803372) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1581121) (lf 130852622024736) (lf 1581121) (lf 1581121)) (lf 16175128805) (lf 3350935)) (node (node (lf 11745419399) (lf 9150395803058917769260) (lf 11745419399) (lf 11745419399)) (node (lf 1794243) (lf 999907975236288582) (lf 1794243) (lf 1794243)) (lf 1648386740300103782) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 107212853870620) (lf 1204359) (lf 1204359)) (node (lf 7315365933) (lf 7084387492795500675124) (lf 7315365933) (lf 7315365933)) (lf 5839167571) (lf 2056437)) (node (node (lf 1237139) (lf 1144021519011135528) (lf 1237139) (lf 1237139)) (node (lf 16443220149) (lf 9530433550) (lf 16443220149) (lf 16443220149)) (lf 8255152219) (lf 139105067180253)) (node (node (lf 51129505521691) (lf 1117009268907638868) (lf 51129505521691) (lf 51129505521691)) (node (lf 95509714830349899919687708) (lf 8191047997842755108872) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 53332690051105) (lf 3408153)) (node (node (lf 88521357631633) (lf 7379472334386467536924) (lf 88521357631633) (lf 88521357631633)) (node (lf 11953940559313576148996) (lf 14898937936) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1080990369708572840) (lf 3211601))) (node (node (node (lf 1543626759) (lf 138551552508028) (lf 1543626759) (lf 1543626759)) (node (lf 16040452263) (lf 7822320312737077985344) (lf 16040452263) (lf 16040452263)) (lf 14832804051) (lf 8389566549)) (node (node (lf 2080579607) (lf 131954482987054) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 13289021510) (lf 4362543157) (lf 4362543157)) (lf 9224371956933029675162) (lf 8523604031)) (node (node (lf 18144022454287) (lf 1144037463741677664) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472861) (lf 8707863076682223829000) (lf 139101174472861) (lf 139101174472861)) (lf 15504007331) (lf 3326241)) (node (node (lf 123708011454609) (lf 8265105201110486532124) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486430125394151096454) (lf 8707709957593427836942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1958123) (lf 3195229))) (node (node (node (lf 9740061028098481635332) (lf 878307490923020316) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16174817455) (lf 9372081002112122585152) (lf 16174817455) (lf 16174817455)) (lf 12618104422856248573974) (lf 974951)) (node (node (lf 88520954929289) (lf 954870335869190202) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622809) (lf 16577822828) (lf 16711622809) (lf 16711622809)) (lf 121510330736797) (lf 8523817025)) (node (node (lf 88521357582479) (lf 711654512695427100) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341883) (lf 10335420442) (lf 8523341883) (lf 8523341883)) (lf 61029808365639) (lf 3473719)) (node (node (lf 6778429445) (lf 1144046257351671838) (lf 6778429445) (lf 6778429445)) (node (lf 13490495625) (lf 1071944679627030560) (lf 13490495625) (lf 13490495625)) (lf 139104127590573) (lf 3539303))) (node (node (node (lf 1215997190170861578) (lf 1116999920575774750) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1080969475363504272) (lf 1135043461646352504) (lf 1080969475363504272) (lf 1080969475363504272)) (lf 16711950549) (lf 16980599019)) (node (node (lf 50029859659795) (lf 1144021520621748288) (lf 50029859659795) (lf 50029859659795)) (node (lf 68723839311931) (lf 130849870561360) (lf 68723839311931) (lf 68723839311931)) (lf 12913153249393756520478) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 1135012668878323776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11806208975238779568160) (lf 120958896275516) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16712081639) (lf 3178821)) (node (node (lf 1384489) (lf 7379562415175108132908) (lf 1384489) (lf 1384489)) (node (lf 14832738501) (lf 8781641079862801956934) (lf 14832738501) (lf 14832738501)) (lf 140203907735783) (lf 3375481)))) (node (node (node (node (lf 1597587) (lf 107214061830190) (lf 1597587) (lf 1597587)) (node (lf 15906349229) (lf 8265006135112823734324) (lf 15906349229) (lf 15906349229)) (lf 6107586579) (lf 2056439)) (node (node (lf 14161240211) (lf 954870334929666092) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 10737836064) (lf 1564857) (lf 1564857)) (lf 6376087579) (lf 139104664527037)) (node (node (lf 10805813403) (lf 1026938375871692886) (lf 10805813403) (lf 10805813403)) (node (lf 106115557187757) (lf 8707583853505326350344) (lf 106115557187757) (lf 106115557187757)) (lf 6510321745) (lf 3162395)) (node (node (lf 106113677910169) (lf 9371729701549977747484) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412634141899923931268) (lf 129757136912476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1925227) (lf 3342673))) (node (node (node (lf 10134560903) (lf 878307490654584856) (lf 10134560903) (lf 10134560903)) (node (lf 11745419407) (lf 9371846814931498893376) (lf 11745419407) (lf 11745419407)) (lf 1810645) (lf 16980582645)) (node (node (lf 10671546515) (lf 900827139937992756) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 1466448) (lf 4362543129) (lf 4362543129)) (lf 68725987057693) (lf 140204578824383)) (node (node (lf 52229017165839) (lf 1135032463510175844) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905906333) (lf 103363622961166) (lf 139100905906333) (lf 139100905906333)) (lf 6778806341) (lf 3457321)) (node (node (lf 8265006124671624741008) (lf 9150593952646429409308) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 44535120453701) (lf 8117450182627737239578) (lf 44535120453701) (lf 44535120453701)) (lf 68726792478821) (lf 3342685))) (node (node (node (lf 9740205152083657170948) (lf 1026927927893983260) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16174653609) (lf 9371954905720602493000) (lf 16174653609) (lf 16174653609)) (lf 14967038103) (lf 2023655)) (node (node (lf 1319065) (lf 1116999922454822970) (lf 1319065) (lf 1319065)) (node (lf 94905178124558541550665754) (lf 16577839214) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8265136760400524181660) (lf 8389402689)) (node (node (lf 122608365609119) (lf 900806796556959774) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575583) (lf 130852219371546) (lf 12953575583) (lf 12953575583)) (lf 13208400242012120989734) (lf 3391803)) (node (node (lf 3154452519) (lf 8265042157312772997160) (lf 3154452519) (lf 3154452519)) (node (lf 1486246157188874250) (lf 8781713116566119088160) (lf 1486246157188874250) (lf 1486246157188874250)) (lf 9298240007368015970476) (lf 3260781))) (node (node (node (lf 927837190414786694) (lf 878300894658461736) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 483379) (lf 9127223304) (lf 483379) (lf 483379)) (lf 16711950537) (lf 17114816731)) (node (node (lf 85232590957988797898440714) (lf 1026930679290298440) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33539064438813) (lf 87970057289736) (lf 33539064438813) (lf 33539064438813)) (lf 140202833862815) (lf 3227913)) (node (node (lf 35736342749213) (lf 131956428898400) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953526433) (lf 108864805060676) (lf 12953526433) (lf 12953526433)) (lf 16711999657) (lf 3293509)) (node (node (lf 11342766217) (lf 8265042159511796252716) (lf 11342766217) (lf 11342766217)) (node (lf 14966972615) (lf 1071978764487606352) (lf 14966972615) (lf 14966972615)) (lf 9372026984762366017742) (lf 3473785))))) (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 12416524425) (lf 9298167914032467279916) (lf 12416524425) (lf 12416524425)) (lf 16040714383) (lf 9372022478413690945710)) (node (node (lf 10805715087) (lf 1008898681950724136) (lf 10805715087) (lf 10805715087)) (node (lf 1466531) (lf 891787497708085256) (lf 1466531) (lf 1466531)) (lf 1117015867253227672) (lf 8389615725)) (node (node (lf 837756402579759250) (lf 1135017070347386952) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311925) (lf 120955406614536) (lf 68723839311925) (lf 68723839311925)) (lf 9371954918371161194654) (lf 3260687)) (node (node (lf 53328528777241) (lf 139654084034686) (lf 53328528777241) (lf 53328528777241)) (node (lf 1614019) (lf 130855037943876) (lf 1614019) (lf 1614019)) (lf 16711983273) (lf 3260743))) (node (node (node (lf 565253) (lf 109964250185800) (lf 565253) (lf 565253)) (node (lf 1360147564766552102) (lf 1117024661063794740) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 64327672045637) (lf 9224480056518695862450)) (node (node (lf 954848893111255172) (lf 131954482970668) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1466519) (lf 12617932860) (lf 1466519) (lf 1466519)) (lf 16846135515) (lf 1139548161054572732)) (node (node (lf 121508719730843) (lf 1026943873429831776) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021045) (lf 891787498379329544) (lf 139100906021045) (lf 139100906021045)) (lf 123710025212065) (lf 3490077)) (node (node (lf 106113677893785) (lf 7379562406379015110684) (lf 106113677893785) (lf 106113677893785)) (node (lf 56629748359175) (lf 7231817309306648477710) (lf 56629748359175) (lf 56629748359175)) (lf 8255299691) (lf 3359063))) (node (node (node (lf 13355835527) (lf 131954482806808) (lf 13355835527) (lf 13355835527)) (node (lf 131404458745999) (lf 9298167925027583557696) (lf 131404458745999) (lf 131404458745999)) (lf 14832804037) (lf 16980549845)) (node (node (lf 31338296188937) (lf 1035935128759353396) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526453) (lf 14898937907) (lf 12953526453) (lf 12953526453)) (lf 12839492372788973043740) (lf 1148555360443547838)) (node (node (lf 52228882882575) (lf 1144040762276560998) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564735) (lf 122055320911886) (lf 1564735) (lf 1564735)) (lf 15906676963) (lf 3375413)) (node (node (lf 3020234787) (lf 1080958479172468766) (lf 3020234787) (lf 3020234787)) (node (lf 13490512069) (lf 8191237162221244547104) (lf 13490512069) (lf 13490512069)) (lf 1639378441399517228) (lf 3318163))) (node (node (node (lf 7379454317793767399558) (lf 878294296917508126) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16174817449) (lf 9298167937122211463254) (lf 16174817449) (lf 16174817449)) (lf 16711868629) (lf 16712114361)) (node (node (lf 10805780617) (lf 963877535526600768) (lf 10805780617) (lf 10805780617)) (node (lf 138001394393243) (lf 891820490371940420) (lf 138001394393243) (lf 138001394393243)) (lf 1826911) (lf 1729450434685042752)) (node (node (lf 122608365592731) (lf 1144001176435408926) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819226783) (lf 120957017227296) (lf 12819226783) (lf 12819226783)) (lf 15503777959) (lf 3178813)) (node (node (lf 15503532199) (lf 1080959579623637036) (lf 15503532199) (lf 15503532199)) (node (lf 1695939) (lf 8191345268403510935620) (lf 1695939) (lf 1695939)) (lf 61030076833839) (lf 3309935)))) (node (node (node (node (lf 1204357) (lf 3309953) (lf 1204357) (lf 1204357)) (node (lf 128655344107682) (lf 1080973873409228846) (lf 128655344107682) (lf 128655344107682)) (lf 22549241928) (lf 1974509)) (node (node (lf 1812127763) (lf 131954482937896) (lf 1812127763) (lf 1812127763)) (node (lf 11363716799950966136882) (lf 135798813491208) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 1794139) (lf 8389500989)) (node (node (lf 981886983952621714) (lf 1026937276360065108) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33538661785629) (lf 5682236760618164142088) (lf 33538661785629) (lf 33538661785629)) (lf 1843297) (lf 3391763)) (node (node (lf 10625756967207516225564) (lf 9371657643955939688476) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1613893) (lf 129755660517446) (lf 1613893) (lf 1613893)) (lf 16174882985) (lf 3244363))) (node (node (node (lf 1105927) (lf 126456924602470) (lf 1105927) (lf 1105927)) (node (lf 1433743) (lf 9150449853951027707962) (lf 1433743) (lf 1433743)) (lf 14832804051) (lf 8121131093)) (node (node (lf 954862087519273092) (lf 954870335063883822) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 2023575) (lf 13154312260) (lf 2023575) (lf 2023575)) (lf 14967070875) (lf 8523833407)) (node (node (lf 14832607389) (lf 131956429316192) (lf 14832607389) (lf 14832607389)) (node (lf 106115557138589) (lf 999873890375827464) (lf 106115557138589) (lf 106115557138589)) (lf 6913040483) (lf 3211553)) (node (node (lf 106113677861009) (lf 9371810766343270563868) (lf 106113677861009) (lf 106113677861009)) (node (lf 127008023060679) (lf 720654011073822734) (lf 127008023060679) (lf 127008023060679)) (lf 1941739) (lf 3490135))) (node (node (node (lf 40133852209159) (lf 878288799225069596) (lf 40133852209159) (lf 40133852209159)) (node (lf 11745435793) (lf 1135039060378615872) (lf 11745435793) (lf 11745435793)) (lf 52232641372183) (lf 16443416757)) (node (node (lf 10805780631) (lf 1144021519816441908) (lf 10805780631) (lf 10805780631)) (node (lf 12953526441) (lf 15838576691) (lf 12953526441) (lf 12953526441)) (lf 139103322218701) (lf 8523849825)) (node (node (lf 88521357615247) (lf 1135043458626453624) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523358271) (lf 103364428267546) (lf 8523358271) (lf 8523358271)) (lf 16443547845) (lf 3359031)) (node (node (lf 6778363945) (lf 9150449838557864919070) (lf 6778363945) (lf 6778363945)) (node (lf 13490512009) (lf 990879885126402080) (lf 13490512009) (lf 13490512009)) (lf 139104396091621) (lf 3408231))) (node (node (node (lf 1171471) (lf 1008913529518686238) (lf 1171471) (lf 1171471)) (node (lf 1080969475363537064) (lf 1117024664016584800) (lf 1080969475363537064) (lf 1080969475363537064)) (lf 14430052505) (lf 8389615675)) (node (node (lf 17044376608787) (lf 131954483134528) (lf 17044376608787) (lf 17044376608787)) (node (lf 1548349) (lf 1112519962998456388) (lf 1548349) (lf 1548349)) (lf 52232909938719) (lf 3326211)) (node (node (lf 8191075032088930599054) (lf 900815592649981998) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592289) (lf 107764756545596) (lf 4362592289) (lf 4362592289)) (lf 16711999717) (lf 3375425)) (node (node (lf 15503581351) (lf 7084387488397454164012) (lf 15503581351) (lf 15503581351)) (node (lf 1925315) (lf 1062958370958999622) (lf 1925315) (lf 1925315)) (lf 1648378493627318318) (lf 3506547)))) (node (node (node (node (lf 1335431) (lf 107212988088350) (lf 1335431) (lf 1335431)) (node (lf 1548461) (lf 8264979113515059462196) (lf 1548461) (lf 1548461)) (lf 5704933395) (lf 2007267)) (node (node (lf 1269907) (lf 878300894926897196) (lf 1269907) (lf 1269907)) (node (lf 1098981675520925874) (lf 16577052686) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 6241869851) (lf 139105067180221)) (node (node (lf 51131384569883) (lf 1135023667417153620) (lf 51131384569883) (lf 51131384569883)) (node (lf 95509714830349899919622172) (lf 7231844327605877866504) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 6510338129) (lf 3424537)) (node (node (lf 106113677910173) (lf 7822194192156302082076) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953940565910645915652) (lf 15838576720) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1117019166727536808) (lf 3244369))) (node (node (node (lf 2617368583) (lf 139651064135806) (lf 2617368583) (lf 2617368583)) (node (lf 12819226767) (lf 7896107289032050409536) (lf 12819226767) (lf 12819226767)) (lf 14295916741) (lf 8389566517)) (node (node (lf 5838675991) (lf 1116999921649516590) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 13288529990) (lf 3825639449) (lf 3825639449)) (lf 1810525) (lf 69827243663455)) (node (node (lf 52229017165851) (lf 1035953271707844708) (lf 52229017165851) (lf 52229017165851)) (node (lf 103915996946589) (lf 8781713103371979554824) (lf 103915996946589) (lf 103915996946589)) (lf 8634112179769926238370) (lf 3195173)) (node (node (lf 7084274890716363292816) (lf 1080981568782778396) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8486466154191170060422) (lf 8191237152325639897102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1925347) (lf 3244381))) (node (node (node (lf 9740205143286557491204) (lf 954870333855924252) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16174669969) (lf 1080980472223924296) (lf 16174669969) (lf 16174669969)) (lf 14967038163) (lf 974935)) (node (node (lf 10268893321) (lf 1008913531397734458) (lf 10268893321) (lf 10268893321)) (node (lf 9150449853405299277976) (lf 15972810803) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 139103053717661) (lf 8523620417)) (node (node (lf 122606352326807) (lf 131951865495580) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228243487) (lf 120956614574106) (lf 4228243487) (lf 4228243487)) (lf 61029808136231) (lf 3506487)) (node (node (lf 10773348927599102148612) (lf 8264916056523206393896) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 1646729) (lf 8191345248612301635616) (lf 1646729) (lf 1646729)) (lf 9298240007368016167116) (lf 3178861))) (node (node (node (lf 9961448981879698046982) (lf 1135014319085289502) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1080969475229286544) (lf 1144050660901109880) (lf 1080969475229286544) (lf 1080969475229286544)) (lf 15101239449) (lf 16980599003)) (node (node (lf 50031738740763) (lf 954873085252239432) (lf 50031738740763) (lf 50031738740763)) (node (lf 33539064504365) (lf 135805658841168) (lf 33539064504365) (lf 33539064504365)) (lf 12913288357932669026334) (lf 3383707)) (node (node (lf 8191210140077751713934) (lf 1144019868133081152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575585) (lf 122058407919676) (lf 12953575585) (lf 12953575585)) (lf 16175128777) (lf 3195205)) (node (node (lf 2751782921) (lf 8265006130714777223212) (lf 2751782921) (lf 2751782921)) (node (lf 15906480325) (lf 999920069864292432) (lf 15906480325) (lf 15906480325)) (lf 132507192058031) (lf 3408249)))) (node (node (node (node (lf 1597603) (lf 107214464483380) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 1080969475765305396) (lf 1433647) (lf 1433647)) (lf 14430150867) (lf 2056419)) (node (node (lf 12147990681) (lf 963877534184423468) (lf 12147990681) (lf 12147990681)) (node (lf 1515687) (lf 12013797408) (lf 1515687) (lf 1515687)) (lf 6107586587) (lf 139104664395965)) (node (node (lf 103914654638235) (lf 131955758227542) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557187741) (lf 7305757404690416893960) (lf 106115557187741) (lf 106115557187741)) (lf 53332555735073) (lf 3195163)) (node (node (lf 123705863954585) (lf 7084360458003596869660) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670170696942895236) (lf 130856648556636) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449976939) (lf 3375445))) (node (node (node (lf 11208302727) (lf 900827138058944536) (lf 11208302727) (lf 11208302727)) (node (lf 16040452263) (lf 8265096213702441074752) (lf 16040452263) (lf 16040452263)) (lf 16443416773) (lf 16712114405)) (node (node (lf 14429708439) (lf 954870335466537012) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 974928) (lf 8120705081) (lf 8120705081)) (lf 68725718556701) (lf 140204578693311)) (node (node (lf 52231030448159) (lf 1144039662764933220) (lf 52231030448159) (lf 52231030448159)) (node (lf 7084401006900703232156) (lf 107761669537806) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 64328745918533) (lf 3522857)) (node (node (lf 8265006124671490523280) (lf 1080989265364287516) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 40136939708425) (lf 8191237158922709663770) (lf 40136939708425) (lf 40136939708425)) (lf 68726792478765) (lf 3162463))) (node (node (node (lf 6198790635083801870468) (lf 131954482839580) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12953428113) (lf 1144046260170244168) (lf 12953428113) (lf 12953428113)) (lf 14430036119) (lf 2023639)) (node (node (lf 12416393353) (lf 1135014320964337722) (lf 12416393353) (lf 12416393353)) (node (lf 12819341499) (lf 891811142040076302) (lf 12819341499) (lf 12819341499)) (lf 9298167940976811344028) (lf 8120967233)) (node (node (lf 87421577519247) (lf 954849992085504030) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114341567) (lf 103364830920736) (lf 17114341567) (lf 17114341567)) (lf 16040911075) (lf 3440955)) (node (node (lf 6912548903) (lf 1080987067146305576) (lf 6912548903) (lf 6912548903)) (node (lf 1695949) (lf 8117450201319434911804) (lf 1695949) (lf 1695949)) (lf 9298226494919463764140) (lf 3309933))) (node (node (node (lf 927837191354318991) (lf 878307491728326696) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 417827) (lf 12013600776) (lf 417827) (lf 417827)) (lf 15101141145) (lf 17114816699)) (node (node (lf 85232590957989897410068490) (lf 1035937878545055816) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723570860077) (lf 103363220307976) (lf 68723570860077) (lf 68723570860077)) (lf 140202699612375) (lf 3326217)) (node (node (lf 53328528793629) (lf 1135030261064368224) (lf 53328528793629) (lf 53328528793629)) (node (lf 869299194305118368) (lf 13153992772) (lf 869299194305118368) (lf 869299194305118368)) (lf 16712081637) (lf 3342661)) (node (node (lf 1384615) (lf 1080973873275011116) (lf 1384615) (lf 1384615)) (node (lf 16040714439) (lf 1071986461069115472) (lf 16040714439) (lf 16040714439)) (lf 9372026984762366017710) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p25535 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba23c5c8030f7d19c640286708c271fc430947578fde184a1eec78f07b91d563c683dc8ea71e2c1ee42998eae0a623a8c75505311c463a982988e1b1d4414c40938e1a024a387c71101251bae387809280171bac00546ef8dde002a376c6ed00151ba6374800a983701ac60d4ca3870e328a627c65b189d310632d8c4087730e241dc43b187120ec2361c65b0d851b2e32d86ca8d8b196c3624421871610821cdc38707351b2632d86c898131974604456b8cba15aa1dbc389076d0ece1c483b28a6f0e3429b4399870e0e621cfc387073d0e761c3839c88c7197c2314245880e0912534c65114d135060438c27808e100461347e38fc61f0e3f287c29a7f1ddc37d4c478a56311a689c4a71a25324e1c483c71925311e1fa8c4680d302241e680689a7b0ff464241bb810e053c35581bb002a026c1bb837d00f234ee11982b08fcf1f1c3f34d398a92153c31343a1870e10e41d04d378b3e17c635885f09a6b101c699c23b0c0134c61c383d1192532d62038cb49a5f0df46914d2d811234ae1eb80689a5319e41074d23807a348a693c377047209d2692c4390909348e01f82b08e870a643a987fb0e86089a690c7db0b891bfe3b686fe9a3f0e1c6494d1d82421aaa68dc3c1081d01a6073820500cf019c00680689a3316d4118820a9a2f1a4c2624c1f8532184c60f8750848b0114122807c9a2b057c1584d13894a189a688c3d700c11eee3dd85c8840f081c1584cf399e62d923acc2990ee61d6238fc8070e3d33762db8cdc8a67166c2cc85330ad5343e31e86a49a1b2d7c5a7811516e9342e1c583f297bf1a345ef4c0d850a3032684c8e911ea1b4c47847b98f721f943bd4d079736045c5ac4d058cfa1b1a176c28506c60bb2681cd03022604645ab4d0396ce045c5a64d018a42131267fc28505d933f614580aa99f716e43134cf98b6a083267bc41f0c4d1fb63f6861299eb00540874ce9848616d4674472b8f961caa679c11316a933061c383d519251f663da879480bb0594660405b8fb2201c3ca400180ba000402d47ab8ff61eaa678c5b919df16dc3134ced8486334a650c4a3194133ae3ce87358eda1cd22d8c5b30b62189a674c211002e02023d0c38700560f4c1ce47158e2a1e82673c4ad0b660fca672c12b09b9338e06180a699c30b641074cdf895e042a66ec1c50421336e360850899b30e343134769900e1da266bc5130989335606180568e671f9439947b5900e1ed2669c5b50c0533462da83f2999f128c2844ccd82321312665c0b90f4d332604b86aa998f10f40534cc585b2330e2da82109983025c65fc4af021132f632f865b0a1932ee32f865b0a0532e63068600996f04b40df4cb5847601f2391c7e50e4532ce21e812f09bd32c606e8caf8882029a656c0dd0882025c01680a68f77142c3dd4cab85120a1c0104ca98ac60f241da4c93805a0fd46494c3587f230d2653c15502b20ac2602c1df18091f7e28f84128a171f1c3ef45078a160fa42834ca587d60fc42824c638cb60d9463146c78cb61b1a651c02b07a60e7a380c70110061be20bbc2a1053a05da650c52709c11e463c883dc993f1ddc3ca46fd8fe61bf264ec8070fb1326e2c6848a85bb09f407882dc993309f416e4c97893a051407c4c958e061dde4038776992710e41cd4c918f0a1fcc3824c8f8f7e200c3c94c678caa30123adc80b0eb51d26633828e8de31bc43a4828e991b151c3134c8b817210542294c6f98de0a3a644c65b09f61b1c1558462990f039c0304c8588b61412641c42f0c4d320631086a698f30da430047a78ca218bc60886630e9b31e43d346f58dea1d32147c27b051d31fe32d86730d8531f621587f718f720243d04c7598ea032a3a7c2990cc61d3c63cc80b0fe931c6161865118e11cf63f4873c98ef174435447f98ff61fe263ac6f30ffd31ce33986a498e307ec331873d0fd21ff2637cc650fed31b61b5816c82e710f4056416f82de0aac0b94c6b8c921a9a38bc7fb0e2d1fae3d687d18fd21f4238ac8090e291bde37b87eb0c2531a6628871298cf1c54632c8090e91318e33f86c698c31bdc3a782988f9b202c3e64c5f8192307614c8c1d0e25317631182b098b71594158476f8ede0dd211ac65b06d21b1c3648623046a0ac2544c3d701ce019238cc3bd15111bce379871898b30a1432d867f0c4d0a5e141829698af03840324c5586a2314e33782db84fa0b6a591c3a51645314640587a6989f19cc3624c4d960a2c041de8b02989714ac06e812b037d1aae25481088d531aac30a86a89893293453a86d114ed311e22384dc988b054c621c097021131061af86c6987f116c1d947db8fb61de63f9877888ab195c22a4229845230f614c87430ff61d4a1dac38907691d163f48744987708c43004c398fca1ee261bc3830a86009c1ca4c358b5e0fca619c5a907e530c60e28626985f03640524c2d8956189a615c2e102a2041a614c4af07e501ce0358072984f08bc03e4c25802e0044611c20500c5308622886130f52307e40487ec8f03200c3c04c1d90161d3a60dc03900e530661b58673181d305e4018700982b0354158471d90061c72609c71f100e1c0a608c41508a1303e32d84fd0d8d30361b2867f05d9302e20380808bf7196c2fd8c0983de15aa603c20303fe0ac2534c6550cae29a2506c34906962832602c52f0ab1) (q (ReplayFast.packedGroup 6 0x3972739c3f10bb539c609084a909b939be67e840c9ae335c437c4c45823a31122d5c5e10bb619d42d54e6d8a9a0e826bec54d1af939ae202815b00f539a66b887929ccf1c2c3ce4e658ea61e4a731c793182e036a730c13500e133f637f879c8e6f002c375870c83af1cdc00581d7011a33f272fc7850f2d397620285049cb7125c3aa4c0582b6301272cc7970815395e3d884509cab376c2284e539b62189a728c13d00e9393e00a80649c9b12bc0ba4e4b8866189a724c5a90c05391e3858790992b00941df80db192a0e52722c64d052d368e2da8da29c87038c0534d1181c23442720c67919fd38fe1a882289c7b1ddc1ca4e1f895a387a71dc4ad07e5379e0138de69c7300e40384e3788be0eca671c0250726338c02b4e35892a124c01283bf0752015c05b8e3499c7108c6714e3587260e541d483ab084e14bc6104e3387ae019a718c3d11ac9385e2208e169c5f01041c483cd0f9538b63468521099138ae03b821f041935ae2a18d6a9c530f2c6c44e27808e38961c483cb0f950d9633f83650d8905ae0b58c4e9bc7043c6f1850c9c470d8c0864dd9827a14546ec4c15982a372c710c70b0f79387e2dc83f29c3b1f9c3844e1b826a036a70cc4391c2f0f1c1cd4e158a4a136a6e8c3f90bb503ae0758dd09c27154c2f64e11894630d269dc07b1a7601f2707c39111d5383621a85ac9c1705a40b582b09a770d9c69d4e098b3e1e4260ac5151829381e09280970219118604c84610841381628a8e03892213d2700c2b10cd2166a3b2c59f0b89184e3b286129bff0a740b84dfd826e37ee24e80f89b1f14e46c785949bf3010c02282b09a2b058c68a44a188020e2461a449f893e12842158df78f461d5a6fac41508a210ac63d87a89be70fdc6b04df187ee35926f7c7590f6211443e38493098537b640580f89bd7125c09a872301f137a606f8d229bcf150c1cb473b98c21cec0fd4de58b6230a26f1c2e905d61b126f0c6030ada181a6efc0e31bbb034c1584ddb8eb21ec26eccdcb1baf06346eac7330e0d374e2a6839898af00a462b4dd181a20ac26e7c04b0561373609980709b9704f40384dc9812e371e0148dc5887a03840534dc388ae10826e0c435084111261fc869b0892138a6dfc03100ad36f62da8c289b77144c2604db98ace0eda6dbc1c50a6d36d62258423091136ce115820a9b63029432780a69b5f19e41764dad887a02a22d6c5ad0b5716ac3134dab812e32a60528ca9014d36a61d5821f0aa618026d3c5ad0b5635ea6d2cd130c4e16b41f94da3848608426d0c5390729367e3aa87c09b3b12cc175810c9b3707d402c4caf805a32ba6ccc2190bb5365e33c854b0d4d36061fb8d809b2b1164648c099084102be1d58c91183502a6057800f0151364e2d7821904150916258862682b3021c602823b048a05640aa8ca7180e0df413a4d9187f2175c685c69b0d2a344c68586269b1f154c1d54d8d87f2152c2a38d1309c2137434a8c829a9f053c6a78d54996300b46584d8b828a01c26c4c3ff100d1c862d782191ae503f6005872101f9361e103805e8d970d9433f86ca991b152c6464d8587be0fac2ed4d838fa21d426c0c54d08820e626bfc07b00860ac26bec5a90c12176a6bdc431087e189a60ac491098503960728c149af3073c1ca4d7786c233fa6b0c02b088235826bac6470d4d35ce1fb860f0a9a176a340c68105d935c660b80708e471c8c38380709adf07d413a4d6d8a5613826b5c68d0b9535a62b183b09acf0e741cd84310c9615243134c29880630a26b2c4410735358e10f80729ac30f4c1cd4c13982601da6afc0410041338622d83b08e43070467046ed841608340e082d90dda1c8407e4d5d8dde1e4269fcd3f0729356e16582969ab3039c0334d578a8617126aac11d1885354e11682b09aa3154c22583ac8ff712443fd4d4f87d23536117807e9a971004023821f0101352624b80fa9a8f11cc0df4d458aca18026a1c5c71a5f0f64262480d823a2032676c011041533a62af8c5881ab03541034cdb89221d52654c64f052d325e248875299171c7424b80fd00121d4a642c5530d5a17b261fc3771a5d0e861fa802d074130461ff85630c01036e0188070819f033c06d82b0980b021c11d840700fd203e20080470101203604b80a683e715940f947e9828a1fa4405c00300e120261e583b4900f158c1da4805808e1db2103c1fd040d200e200804700f51fee1c287528fe30ff43f847f3880e33a23f8c4a319091fbe2018cda8fdb195c64547e980da325a3f2c65518091f2e1fe8c3e8ab719542ad455d8caa15722acc6550ab10e4e1c18392872f0e0c1cb439587060e52228c65708a11f1e32b8c108cc7194433144538cae114a1d6c385075903fe03680fe81fb01b407e40fb80da03ea1d5c385075503e603680f880eb01ac03a407780d601da038c06b00e10ea61c283a88ee7101c676476d87fe32a2387c7730e1d1d963b987648e7f1dcc39f471b8ee61c6a388c7fb0e211bbe3b686ee8e731db439c47258eda1c92385c76d0e1519c640386708eab201c3aa400b900e002a39bc8070e6d1ebe3e587ae8f471f2c3d147278f961c9a3c4c7e90f111efe40487ec8dd72024375475d90121d72049c80b01251e3e3e3880e8ed71f1c3b5478d8fca2032376c7f30dd91e163f987848ea7200c3a946e99006) (ReplayFast.packedGroup 6 0x77c2adc52f0ab52706203823b197126fe09d80da937b0b8c10649b98b520fe47428d0507e526de01c8c170f0236a403949b5892e045407c49b3823214542488d169363016c2e249ad804a0f0c1c949ab8f02305c01c83a900e2112c75f49a980660eaa4d3c6850b85269604e842093470e241e387ca933f0de4137499b856e03224cbc04b1b7126560248dce932702a4166c643059a0a5a4c8c36b021d1cc64008662899f128c1fe850288df0b0462f4001800204ac324864701ba02a2187c03105fb39bc02b428d9cce1042000c69b00022dac2918b9683170384246417f80660efc02b40018d361a7c5bc86450d361924267817f0002097c12d8a1d148607444ec40018d3e1914323869b0c92133c000818b02fe1854146812505f20bf41298e9b04110bf650e81d314850be600d801101550a364fb89eb140609940e889d683170494146818b01862de40bf811116d62e845ad81930e5e1cb4398871f0fd21bf46fe8b49000602145cb8ee316150a361d08b848317030c5bc811102fe2dac0c987330f322e5c20683bb07860ef45c78b0b071201043e5417f86e22daa000c4cf0c921a6c32386450d3e12dc054800109ba128c25483a1170a2de432486470c8a18540c5817f051a0be450e825f1d3627ac17e8a1685f30c24512826313d50a3630a8629060a0be4187828d147e290c51583910d02318c51c89cb149211bc5968a40851b097c74d89f082ff192431e8615051a05fc4c88a210612289c13189ec9323097c74d89ed05fa28620bfc30505f20c3c0bf825f1d3627ca0bfca2f0d02318c4e78a5302fe13b45ed428d8c92185436f86d3051a0be418789911326318c516826313dd264e528826313f526465e68e9b04d60d7c519428d851a2f34135835f14510a365118e8718c60dac50a89c901e205fc5dc418b8c9218f40c5828d134a1b7c4cf826b13450a3632386450c7a26440e881d3051a264c1dd83910dbe265c5e9499193821b7c4d6826b137d0a36146862903a2074c4c986df132a11bc4c84995934e097c4ca49939336096c4c949918dbe198c3fb8c7b132226844d4899784be265a4d0c415085526464c889ab04ce26da0c5c6490c8e191431e8629137a26e44d989a105720e444d8846f136a105463e40018d360fd45c2869f0c8a191c34d8649099e02a41f183df018603840458b79163a2dac0c587310dfa2c2c5cb8523078626e4590800083170dc406181930316146c291813317f639d4621850908de28ec1af8bcc964307444d04b1d96d60dc40898b0b172e2d6c29183c3188604cc0c887330f32103251dc37117a6044c5ad49e986ba05c4150837e899f192432384d3099e02a2380c03101b61c0477144cf899e1a6c323864517622e1423f89e893eb14bc60f49e98c7a1a7c322869b0c92133c342864701c22ec458e80c30a1e12dc292846d13ea0dc45b98b2113d20f0c0fa840d19fa00024fac9f5172d28d60238a3493eb030c4fa8b21078610343cb86fd1dc600bc0188033176a2f8451ac401076527d60618a351476104c3ce873513ea064a596c4f1143702e46fa49f584d6098c50d830f13e928ee1e183bd165a2cd4208879b0f1e1b943588b37146f0ffc6b44a358c2a18a451a83c3077a2cb459a859b0b22158c3618b370d6209945284a35946a09942cd4a35946e28ec50d8a35082a0ae463ecc7d0c6127a61b88b210b360f0c012826308261e543cb87770dfa0e5400081d1039e27a25e9c9a713520e444d64bcd85a20dfa58ec1b117922c745e94bb188fe0e6258ec1b1163a11fc0d880c31dee1e5c37e8ee3005e00c40198bb1179a100423683b29def143c2084319839e074418c4ef5878e0e62779c3c308193bc60a280da9ddf0fd41cc4eed8996191c3514eeb89fa0dac3644ee98ca20b1405a87109dcf00c46b8805882e70a0c14481729dcb04b41a14ee38786009402b4adf806200cc56f4241847e09041584ee18a92157c6db4edf8f26103a76ec79308211fa638e8c170fd13b6e2a38d129db30a1c0e28d129daf197432d86069dab0d9c1b18cc29da710ec6894ed1993e103a767c3f107d23b3632e865b0bf93b2e01880589d9300441074ec79a460192762c00f001a03021d7c463075e1232761c59f0ea53b06099844b09f13afe09985049d7b011c3e54ebb85820322272c0390755137e26f83e309c93ae635884f6875300e41d44eb78b5e083a263c7b9098d32a606c802906ee0dec1be8ca91a4602546c34eb5877a1f7a759c0df1d630a440524d878112361a757c3e507c60b8c756c10d1d57006c1074ea980660ea2753cc9f0725178604b82e3021917662ec83e50bc119de0298c7083d3008465581e9056119d633a867707e53a960168df1878e37c2751c3cf00823622750c3bd08193a7e1c383f507e53a7633986a28c6318c43314e9b86b633fa74cc1ad065e0dfa74bc047080201f2183c635057a0c1c1474e9586d217e46274e938c9219e467f829d052d3a462fa86c89d1f02d40644e8d82020bb2745c40f1cce01ca744c5a90bb93a1e33986c699af124466b4e4780d6051424e8e4700e13a16251840307e53a0e288840a9d03397c68d4e7f8a3a102a73ec59d0d0a177273dcca50a060dac3624e798dfa338a71ac033092238d2711ce23188539de043815b037905663068158837704840dd4e758946))) (q (ReplayFast.packedGroup 6 0x1dd461b4fbb889604cc70145078cbe196c2834fb98a3a29627dbc29105ad3ed621e848c96432c8461b47d38fa61bcc064471b8f621c6c0644fb38b6231e27d8c0b71be93e564d08f950fc9202620088089f5f3bdc5854fad8cb2122a5e9cbd301511f6e1ca87db0b913eae1c187811c6a1d4a7d4c59f0ea93086213842518413e9e1af86c89f3f10cc7cf45cb8d1e172a7d2c7791f471e5c68d4fa188ae189a7cfc0991b853ce620382430ee63ce4040413f827e13da7c9c06d1f253e762888b1a9f3704cc07d4df7882a37dc4d04f998d26171e2cf85c69c2b128c3428e149a8704646a147cf8f7e1f3c3f24f978f9a1fd43314f958f461f4a303c4070cb61974121860681ff006c04680fe9b3f01b424e8d9f1ec53e4e24b8ec29f233dc42054f779eee1df27c7c5431a413e36144828301553e2e38f89b481a300a40688095014d3e2624e8eb89f0f081c7bf4f858b62180a7c1c12302193e061eb8efe9eff0f5c62b4f7d8ef21e5c79d4f7b81a202540604103817a040a7bccd15199134862cf8d209ea702fc0b84d4b8266352a662c4011ea503fe66280fe8987125c2614f778a16172a261c11509853dd60e181f29ee701b424b8a3b1ee33b0c3c94f6f8f3628ea7b6c09b021d3dae06184889a2312a4271403b807634427b4cf450f253d9e21e8ed29ecb142c2e44f63826e127427a4f618952042a7a2c06d1e89345e2578d169ebf0b8c1a14f5d8a161e6c757410386c6040c0b84ed39da6137434f8d129da7138476984de9c0f12a47034f5b8a423d661b8818e9eaf345c0984cf582ca33d46054f5587c60fc42ee4155810e011c40181551a753d4e32e865f008e0ee27a8c21d1e9f1a842ec4d998b5e36627a6c4fd0a02121a0b4c04302d2117404a80d301813d2e32e83b89e9308745964da587f236927a3c3f90bae0fc426d4f1d87be3c7278bcf171ad13d1624e87529e87127409b80fa9e8316bc117820c9e7f16bc11789bc868b0a0c14283449e7b0a24142810c9e770ef42074f3982661ab427b4f378952178279ac4b3048935de1078d7704153cce0b28cc89e6314642084ce199c20e4a2f4c5af0bd13cbe00d81069d5f148c20845db9d5e176a796c4590c4d3cae202815b00fd35fe2028080994f329c6bf4f298cbe02fc1584f27858e2cda792c57304dd09de1bc82769e471fec3c94c9f872a327c74145db812e048c2d785da82a302240a84f21811203526b3c3d11acd37ae08a8dea991701b46454e8f856e3a3a4fbc11513ed3c7e31686629d6700a47594e99858e3a62049c28101251c3e140870e8dd70a043754f0184363c020cec35d03393b862db8ee09c6300b47184e93864e3a4a318c2b90c61370e2558dc29c2f00b470b4d219a420e525f0c33117c136de2db8db69e3b0fac2ee4f1b9e2e103a596c3f916593c66044837b04ed3c5e64f83949b9304946e44f0b80823c2a78ac3fd07123842786c21d1e19323e2d785dc8bdf167c2f745e985c63aac08341e9892214442f489d7191e13da0a6c7951475039604b80e506f604742f082e3042e0fc4686820f067e08340a6801700220a440f44eb18a263ae2688c0291a21321e0718eb08f970e243e541518052321c06c811d01aa30fc0a84f13846226f2788c02901b2203263ccc790bf93c3e10f89bc9e1b081413745278a4e13722edc5e105c617742ed8d9d0962083c3228c309e170f3462b4f098a3a10426b2c02d1ac93c1e1c1806b050209fc01883c3004a103c377879c999304946644ee380663b8a782c3c1135130ae2518e1481cb047c61540d581ca018406a806281cb00fc01e80e5040e019a781c21705be08b41044f018b5e0b7c1064c878052321a77fc0eb00c9290e0708a42810700ec0418c868ff31fe43af4efd87fa0fca77dc3bd186d3be61e18ef79da230da75ec3c31ce710343ca8e6f8eee30da6e8c5af1ba1399622d83cb146d398e0238e289cb300c46e54e198922131266cc38b19b1378e3248d5a99c31de472c49b19362346a642c3fd08b6338464285069b9f011c4d14dc58b6a183461d4c45895e31126dcc3f7078e374a6d4c5af0415361e1fa8e188d03398c3ef4105820a1a026b8c213041535a628c840c9ab30efc1d44a1d827a14542488a1c9a2f025c087460588b612120cec19d179917fe30283eb0bfd343604b8106996f1174282463b8c760a3a63ecd031a1907ee02981fa984718dc1474be1858e2f4e3248296977319bc64c4bb586d21b225d8c15702ba361a077c0ef00e12cde1ae837e966b016c2e34b2d8d421772590c77907b92c7641580208fc700a461145f38be61f8c2794a1d943a13d2529c70b0f91290e0148e4f1b89290634f86268bc3048c2f04a3f8fee198a51dc51f0821280e01983c11406346a303c5b50c0d2766023879b13b21f9c1ec85ec94730ff46704a3388b6133a517c45b095e00546f14a2b811235623ecc7d9098928a61f78020944f39942054a2587123af201ac035027201c2511c0e100cd28866b88056943b1f2438580709433082450bc01b02192856018840f140733f402c49f7892e04d407d49f3821e006c10449f18d220c5a4f7c37b196d05460a881b693db000c07c49eb8136053408449d988021e6c3c987e70f1613dc2798133089602041dc821f0aa617ca4ebc5110821273e1f18e72939709f41a987589393) (q (ReplayFast.packedGroup 6 0x20433c8e8d209a0bb21eec3bf1da200941df842a87b70efc1ed8e930a3e1f7c3ca87930f2e1ed43bb87810dfa3c1432a8fd516f22b3c08c8e350d2213121edc3bf1faa3b445698acf096e00941df89ad072a18e429e83db0b4e0f743c08df71d510f761df8ede87b72b4c56784b7077e0e141ee87810f163aa420a89a10f3e1bdc24d806d07b62d6c6648f3302662e8428c86b709ed126e5698acf0ea6126c24f8ba11e662d6a1eecad3159e12dc1df83850df21e4c7718d69018a2e846fa8f331d522d6c3c2806d093e0f727eac3bf1ded3dbe1c7813e9d273bdc5ce413f958204fa72ec51f0d263f542054a8f80762a3c09f4dc1813a3702708c16501010fae1f5852508ae39ea6e9c4af02ca39726d3c09d1b8535ce01983bd0f2a1e4c3cb87770f021bf41ca8f0500b214e42a981f50b25269e29c89a68e1b1c346d38d729aff0f442ca4ced87320e7c1f28cec991710147084aeb85c626f410483e50b7200446b3499d8a163dba452c2d9021d1dae1fb854d0c1e1c3421890248e1b0fdc1e88dd28dd72bac09f416b8d622e0a09fcb7f004e05ac8249045077e2e5c5b28b930c1e04fc10e822f1e8240dc79f82d90036005c0088b55022a17943ba871d1a923d0c0998d7f172917961ca86b90a720cac2ec413f8c1e2e4c5b283bf004e2dcc08c822f1e8240dc10c82d90036004409f80ed0262303435c87750f02322c4d485e50bce267235cc395072614e421185d91d2602b209fd0370386004400b81c100363d0416c8219045e2dcc08c80330c1e2afc55d83bf004e0e145aa82eb209e1df43ba877f0ed61e043c586ff13523aa402b80590aae031c06281f504de0db409f86e9114a07343488314827f106c37587a90e1a114435c8515092204fa827cabd072a0e4c29c84231b0a0204746904d9c863452825cd85010141265bf816b208a2e5c55e9047804e183c1fc83bf206e08642d78d99003607142ee85390a961a541ca8ed90c4e1dd421a84210f02112c754504580762c126f4c6a1025e08741fc860f1bd23d247aa8f1d0a8e152c1f784e3086a369281ac60f045e3d0410c85af04e60d6c13882032069410e04b8f8282d72dfc5b2803b160a0efc0b58c3717261dec61c8f8f042608545b9822f1ffe2d54820c497022a340273acf9316a905ae1df8c370eea1e04754844b0b3e0e142f18f8f042a2dcc79b8b5500da3d147618b95091e10142928e750a0605ac659503f80762bec1178a198952049c50c408380560f4c0414f4184323d0281ec21904e140ee44b81d1114509de10e8276a073016c3b24f8f804e3e3a81bc22f1b2540d6596837e990318646404dc7825e371a67fc0b70f4d290633c8e9319fe0cac05246998d3229025fbc52117ed40ce10b820a98bb187462e4ce587f23392818c1290d423f32817ce4d02193b9619b80aa9aef154c61d480b826a202c4da4a1985c62862677c3eb13791a7e254812d05c63b9408686990d3e006c04e8cef041d34a66948d76a05b0a2c17c43198d220dc418c502b843a0b32814c3cb0c092cc628e85171661409e10c85dc9e330814307821d1e31409610e85d90d3a16aa293c4a30256149a811c69119ad18162948604975304dc5d4501787e2138a215d0170729105e20b80b308561c5406444c98d221322810c11d0149407e29c8d989ca7071405d8e529bc704d44da43cf815a378c05343b3879e0eca521c3d7148540761168f00a03712bc2f05019805e3dfa6d0cda11b31405e29c860f202b0fe46cc50138b0e1762808c60f1e9f16bc7a44d858c1e361275cc49d028a3ae26f4c60f1e9d019e09e8e3880c7018c6f48066a01f154c1eb859494470f5c5114085859a02aa01dc085007540360918c42a017197432c8598a01308147854c3b8b6a30ea803c31b06fd401610b8ffe942f0b8c4de820907e2285a700cc071c013f0e1418fc2a00708c46614cd38462334a6d0cda10f29400668c801718150c7e18d831f01493ffe2f083f113793ff6117880e9ff73fec68c4f858d823e7c7c24da18eee36827fdc23b19861dcc10b867f05d93fe61f289c09e571e047544e77850a0a1c1084e6b8d1e171a653caf1151b0efc546415b810e3cac11b852902b6141c7358045080a033c653837d1ced3fde043822f1e553fd628b840a9fe7054c69e4ff18d1a171a7f7c231042e09ba7f6c2171a313fae28e868d0822016c7f24fe982ba14127f3c6210d4536de2b08db69fcb167c2e14fe382563f327f0c59f0d1a170a510c03114413f7e32d85fe9fbb124426040e58bc20fb40724f719ee2103a7edc0cf091619a44ca4f6182663d825e9c0dd025610f45e98fcc9fb30f2c4bd4f778a863ddc61b4fd78a723c6a2e5c5430b953f563ca8c9d0b8d337e0a9811f05c6337a79acf35021d3a9e753840e9fa70ffc2b18dc49fa3150c2e44c838876320a688c047076534063468d0099f704946884cdd8422337467d47f3981a1fca70cc5151c3133d62578cf489bf04bc26f449f892e127a7e7c5b30d8d3d860908f609f9b14ac21e84de9f970374295812b09be06e45f080a885af19a416b4fc99a2a203a24dc5a709361d4a7e3c6650c4d3b1622e8ec49f8b19142a8480788020eec02388069f6b03847da4fc3858e0ac2209c52308253f06334848a9d9f3b3c65e4fbf852202a2590c59f16411e663cc8e829f7b) (ReplayFast.packedGroup 6 0x3be40b5449f9e62103c1e18b8286f304fc5c4849f06f10636396818c8d6f1c747a280091bf9127e01680470802167c64989a308820f1c5c98b95073e344429c844b0d6e2d54210849f16e51ade28a81371b3e3d8c0048f8b0f810b9e04b82e71f05127e4d98693042a1eea1bccb7f07062af40238401198a167c712880907962e542b38d110896117c4d38b55093e267407182030cd22e4c35b8b7306f23eda35bc51513661ecc3c586b71c05269e28d8d9e933b10f420083cb1a22116422f8047101215842b38b7f157a33142dd81251992381c7bc816301c602a42a182911f860a4c5b989998aa2189c1b8868f0cf2292a4c4c3f50872262461544f58822011c20083b50aa63444225879b0f261f9c3c585ef1a9613d24c4c9a71ddd1ae60c68e030f161cb235bc1331ff9179610b8a188b8b11646e0449f9a2a0ac411b8080827f00ec0008afd027e00041c28b65153e2a8c1e0822f0e422dac2e28b5f042e127c7ff8b67169a3e4c3c98e7e8b8b08542e28b670d26171c285879b1a3517161d08539063d04fe09f80010b8a1adc35c898904260f045b58b610c1e009479f8f41206e006c0088fa50bc926261e0838516d62d845b3860f043a00941178f3f1e8240dc5a6801b002201b424b85e50eea1e043a98f050bce279a35cc99904261adc2e2813f078200045b58b6116ce183c012822f1e8240dc00d80170022070c4c481311efa1ae24ccc6b70b8a04fc0008b5f16d62d845b3860f045e08647a090370036005c00881c3131204c4681899893132a8c54f83c113121dd43bc87810f2e3aa4741840d08962da42878dd2931300944d68395084614e46c280810202413235bc5c500022a7c5518b6b208e2d822e2c13f0782000424dcef716c1102e10a8b5e80bb016c73540018002017420583bb208a0e1468f803b160e38c46c083e31616126c10a8aff0bc23dcc57d449b8b3e0f6c29c899d0b89102e02e8001093600ec20585b78e422c2a205c03b1a622c1c28f838508161e4c7c98afb08422bfc10a8e5c893700ec0008b0480bb00041d1803b189a0172176c69106e21b9202ec00100762c04000849b151e00ec5418a7f160e009c176821300ba2bfc77b8eb516161e543078777072a0e4c29c8423045e3d042d785d9065610aa25cc38516410176109803b004e2c1c17785b702322c2c307822f1e8240dc00b8eb50f2a1ed43bb83950a720172176c00109362a3c01d8b070a3e009c25c8b0b0c1e0bb457f821d1d6a1e543bb8393140a27fc23f84690a5a11f44c48a0109ce28241628cfe85db000401d849b151e12e4585860f160e009c17781191d6a1e543da8777072a14e41178f41206e086400b805d8bb236143428679010238641768e8d00ba2c2224dc001074600ec626803b0002126c35b83f90c1e2c0401385231b42102a480c54b1db51ade35b86eb80762c2a35bc385074600ec626803b0972084c01d85b70b3e2bfc5808c370a861df43ba8779207e142c3cb806d0b86102c76186850a1e123c65945b7842a12e67c78b0089370004547431f8b3e26c2000c0010e420c7a210c22f20090c7e24d8001063e10841e0840f0f2e1bf43c98795005a00cc718844107ca12e45688ad5004608bc10b90330856015c106801b01860c9405544b980020f6c29c83d10882126c1e087811d52112c64e8033070a167c2e1802300ae030c0628485091215fc4808a570a5a1d5431a84e7097237d2210c3c1081e1e4c3c08ea908961e5c37e8033005a11041e8802300ae030c24482cd015202ac04b813087b700b422083d1073d0c7e698800187b6126c2db860f078200cc5588aad000208746f48b8100461f7c3cb86fd00ae016406181f5045e3d0481b826f0036004418f40018c1e0f040198b6f00022e0428f81190fbe1e5c3ce86fd0e6a08bc7a090370432005c011805903ea09bc1b6818f026602046c28d971e3900065568ab10c1e16ec1e083f9206e08642d79035003607142ee80010d2a344c31384350842104c2258f2b0f2516de1e083850bc62e145588aad0b3e103c3ca87930f023aa4225822f0b6e085c7ff8b5100da3dcc7a28fa917022e0c247812f080a10f421585250b7239ea2dbcb6f0782103c2c4c795193a0854735449b87b6126c39086ea89370f6c1c28ac1157a2dfc5cb822f0b3e126c10b8fff16aa01b424f8b93022a125c3a987b31a01127e016812f1a3e111c1d083f50b0215242a785891a2609bc27183310d320264056449b87b62dfc5b9821509362e4c5b986930b3e00b455e8ac1070a38c422083d107c60e7c29c85490a9e17243eb87dd187226cc5ca8f9f0c4e39d402e816505d63d5a24dc3db1a622dfa1edc3db1ede126c1df821d004a3d0481b8f3f0c1e006c0088ed10bc9126e01283bf0066126c74987df0f2a1e4c3cb87770f021bf44d683951e0a01642118655045e085c7ff8ef7159e2b4456a8b5b039e07440368fab0b3a179c106842b064a279224dc385025e3f545688ad5045e3cdc21e8b5b085616741f285b71da6143c2928ef31ed22e82215c2172066083400d801103860b7c05680a7052237721edcf6f077e3b447b783db07ba00941df8033135a0e54211853908561f7c3cb86fd045e3d0481b82190036005c0088ce302620404825442b95862b141178f41206e08643078d850036005c00881c30bb2)))) (q (q (ReplayFast.packedGroup 6 0x73c50a502f86ae02d46305029878633f2812c3e50b72359a3fcc7f90cc540863418cd8a02f12bc8214ec59d8a2cb26cfc35105b528a62d48d9e8cfb19f4616479f87c60f7c1ae835f0a1908263cf853b0ded07b651481c303da0822122d04305ce0912514c1c31452083a16ec35305b9400e00d8210a0030f7c1f185089a0f341c5bb45358a6a0f2c2b54ff386ba05c27f4c22b038628a41084fdb87c20fb426e4fad96da04fc5b14ec587ca405a679ccf316e52fa6603859a97bf2fa45ef8b7897d31a443478be8820f40bc0834ebf87de3a6e00f821083cb19e474d41e383ca078a3a0c75d0e81063609a87e90319265e22d87cb132e34f2682c1331aa9265e0ae899699f300c450e4c6d80d6305c3a98071091e3afa38dc13d14410bf601283bf00663a8417e87950f261e5c3bb87810dfa0e4c7548059084a02dc160871b08a102be01c80ae932f265c7ed4c3f819e3f02547c135151e01c261ec0c3091530ce3ba8779182e1e043cb8e39075213ac2064a2b98c617fa283c23119f1078e0f18020840319ec361418b8882062a0fecc3d044906f62038c3281cf1494251845b0f9634f4267804918d901860738a2b040207f4030815d02ae3ca47d6820680c328ac07380890a0e06f461f837700c23b1410340bd98c60dac0b781751a0a02f40864fd589a60cd43544fcd8b5e08322e4c7b5193a17227e5ce9901553f0e30a861f0aa13eae05d84fd02e13e966d087de9f1b116c1fe80dd0a523e7c1e58e25205228e424584430ac219a43138995095a3fa2733ce391cce3a827c5c43d0a4d39e63bb8e789d873b0c76e4f898a5212bc7f94f83a07210427bec03305f93dee2d88d809ef326ac7bac3f1136d10ee21d8c2a9ee70f8c71d4f6f8036043a749c0eb0a6619a47634e3b870e38ec6b34e4d87ca3a4a502ca05073d091e1238c0a98930bac66e4a799c9a312453c8a509ed335a47338dca9e7f372c7338f30888f0fd42234e4d8d5a3932000c1790001090e12190009e7b0e147a24e23887a3f2a11fc23f1ee917a610d85e882ab33140aa4dc1812e388a2e2c4a51b8112ae25885c488c312ac2304ecf88063b3a799c03d1ef5202602388089cf716d473d4ae38b562b8a376c06d0dd907a60f480749007053c04388028c0b0f1c06e84410c093cae01680dd08822032789c1351cd11f8e1e687e29cd300c47348ef2815f180c2fe821f0aa602ba77ec06b182e1d4c0028dca9ddf0e147614edb82ce0ba468b4ed39a2633426d0c7951b421e4a1bcc54706f13ade394814a99fb103c67e8dbe9d2716cc6b34d79804a1bf43bc8d791d9537c60068df085fb0f0417e4e8d877e26da740c205144539ee10b8f12836f036409481b69ceb17e41b486c49cbb167c7234e4d9892393453cc6d514f139363668a4e94f31b6c53c4e1596fa00e459f4dfd8952049426e42e789660b9a6f4ce450bad377623184869897312c0958d4b17c23f326e9c3bb09113696043813e9b4712bc1c48efc9b431c7c60b880a888f111c2934d1d82a634726c3c9a3001a361a697c1351c71172669785c88e6302d44e587308f9f195429787ce9b3f3c743014d97982e358a6c0c38707ea3a126bfc07d06ce01ea0aac40102a92ba62d58ae89ae73a047824d5f808e10041da4d4b825603746d64d1180520a0c14480d9204130be0148c2e95a328045684d038796158c2cc4cff878629fa27ac12109e933ee2d483f91d09338e69685aa93cb00b42d580dd13c932ce2a68d7e850f0a1c1428da2995733ac0c74ac38bf6166254fc0251ae52a6610d8a57850e0a1475b4999877a3bda2d5c9990b562a7a504c2051efd16ae5498a57050a2a645048e0715862a3c71c80db0b552c8609a80db151f305c542c7931475295e09a8a4b1c3638e42d5ca7f0b562ad2525cc170a463b7250cc287050a400a1a2c12f06892826099828505122a4c54c813d021e12bc56442a7854a0a9c1428289020e393479e4a058ade1222500c287050a086475b499993322a7a4f3c02d004127962208f8c93631c6454283c115cd1c661e18718934f176434284c4868b1a841a24999850e0a144d38ad102d626624d3c287206d267611d84070b52182c30049999b462b6235bc52d090916ae1c48287051200a46af44f589523cf224fc3f90b561a6c2ec43798a9636920b5c13f00760de40b5849f09ea1adc5c587bb94761e5464e83db0a723f8235bc59f1a3e111c1d083f5077614e42078795193a38542e144f596063be45be449f82d60de42cf813f171a3cc43ca87930f6a13d45be86b7171626cc5b8849f16a638c41f185e08d6f3cc43c9878b0f2a327428c859f088e0e841fa85390b861a1467d8b53026e3e2227ac03b1df22c0a14fc29f05520dfa24fc1150d6d05ae0238e2506f205ac291804708020f241da85531a220e240168cab198a167c20887950f3632743f385ef0bda087c356880f017e159c2b0802d0b3e385c22083db08b20f8c1f285390a9e15b42b985c30eca189c34282130d0609bc08183631f8605c408080ac82d7011c7128379007605ac584849f160e0f2c248851909e9127e01d8b090a32167c5808383161229fc0238401198a16ec40483cb087a15842b38d11089611646cf8afb024a381c7bc80e30152150c1488293058e266457f416b86f2127c3cd87e7008e167c40485530bda) (q (ReplayFast.packedGroup 6 0x1924429885105e22eec5d98749026a20e440a81b1178942668488855212e0c841c6838b0cb2426442d86d710ca426e13c869918e942668488855212e004c00e84cb0902029a84bc3ed07c2138443184e30db611d4430509592922534366894aa1271b4c4a4509187de007c848820b2102094c4185091a102416a847c01f1a31423612f907ea117048c092837f166e0d6c7ab508997c20292843c5f90421421627e8c62a107004c00e80a508ee02b2840c26107de007c12a820aa0ff094c1054c0990d2107c47345f7871a0e242fb8c08a0fb03c45dd503ba07607340e788c4a0f3238c83c858520b141ee83c90590b0a240a83cc5810afe2a62826d04d120d41de83a89530dae24ca83ac6dd0da224d2833d067129e1b7c4994a898026006454450738cb20a0c67e82cca0e31204055506f874a239a836c9510da2253a627c36b189d41ae83386db0da23bac4a8506991e623c436686d911ea3bac47442cf911e0b3c47750678db61b74498506590921b6c41e506391261b4444a5061927a417e0e88892a0bb196c3398cd8916f22dc456505395da224a4a1c9431289414612b903295db21fc36d88909287250c36d88ec9533238c48286db120d0c863078aed06422a6467f432187de0f8410e85dd0cb2196c1908aef929a252436a88ee86430c848294aed8c1e0fbc1f6838707ce414415182ad0cb2196c7668aef129a252435886d30daa2bb449788ef197a068c1bf505b84be20c282cc94b12921b6c4775057a0ae24ba828c60f07de0f848289026a0af252c36c8948a0a309e4828505591861b5c4675051a0a2414e1f7801f0432083a828c60f07c20e2c33c8c8d1b31413e4a686d112954136029884aa097009c1ca5049803e004c00c801d1639400e1f6900283cf079c2b550479cde1c0a195c32b041d39e63818e790e09383e70788e4a08b368451d5043991a1a542ee4fa38dfa3e8a67fc3ef07c2087467f503f819e0b5a81cc85511a20c044794ce7880a339a77ac3f508723bd22f4c1330bd13dbe2d782e304363dbc1075003803a0424194810e9d5b0b8c10d8eac899314742644fa18232408a6bacc831b8534ce0558d330599343e801810c80c700ac1e9806298eb19cc68748b989ae35d245bc8b90db622da4d8c2c518ea26c27c7c0bb06d613f40b88c631c0e14b24d8c62f0cc51c5605a834d18c110b620a89b10e2a10b25dcc0f1177129860ee8c60933702dc4cd4a3d94c2297436f8a3c8ecb04041b187649e4f134c63b4bb99e4e2ee27c3c3a516513dd64ca83b89e5b195c14c87af08a93c9e3b18727023530be0788c2e9d8f081c1eb8ec69bf337e40404ee59e663e1a38bc71701913b4e15b8c229987006c6614ec58caa07848174e8f803a004c0524e89804e3a9a637cc6f0c6107be32e81ef056139f652984f68e770d2c0ee82bb0e7517f62d486090bf939ae24684850cca3e82720c521099108fe11f8f809c5b117410347998a22124411d84070f3213dc0998081005e0eac72f8e828f331f0c3cc4e0d9a4e06f2073ca2501cd2cb63428c8e955b1a845968aad1d8936ee30785d89aff29bc53886db1489111632f865d07610ed669c83a087330fd425284a71a720e6422283b4932f14ac2518996876b0fa41f88d130ac214dc00b83b49a7f182c74445d385420a740ba45cd8b9a174c1f94d339dca029a693c4a507d20de267fccfd0bb90c96192820e99fb1a5c34e8cd899c712443468dba847b070c11e8da8990b0f043ef4c698a363ae2617c3531932052c39587628bd3047c2f44c1f8f6a1d5473e84c480c30f4c294806095e3101c2d88d329593100c3ba8f751591035630682050112349c06a4ae7824a12a46648dc102e92b8e2a4854f1da52b7e33782dc86670ccc1bf4ad9804e30ba564c3bd0eea1de44d587970a1e3a8255ec20b041a07141728d7a813b027479a4ab59e5a28d2122c2e3041e07141224aad87e211247064aa79afe05c2549c0251a7e3b2a2b4c04b0ad20ed2546ca151d16103c67e81f703f21e4c60b807106ae02d43a14a7f8b52182c7a44a7b998640cc6064749857e18bc0c087491d1d042e1bf8b3706b6042a3dfc62f082a1efa50cc4ad0a05033605b80cc93cb0cbc79349b1816e032a3f0c0b7082a114c63480ca8ecb0cac720466d840231fc2ee45418a822b4230dc3bf135115062a08abc8b8f00c47234541883a3be453f441d99c62af21a0c4231c590a161e8897a84f32804568827904260d0414285ab15790d0610a8aa6850b0dec142427995a209e44f28abc850b188c30d828505060d0419f812d0d4509e613c803b143210742a08aad00763e3c1de8a8c8a832bc457389b11f1d107650c8279184e021c0b58ae284f32af4671827915a2286420e87650a161e6c2078cff1559107613c8ad10a862ab213cca1919c609e4568859f14fe2a4c01883c9083a1c0c3ca87e100e21044099850f0a2e3214564441d95a216ac1428283193a171c7358685154e0dec10b834084f32b4413c8a7f152629ec55a831f00462b7c68d8d7300d60e1450183c10a8214ec3ca81df03f207247458cfd193a3ea400582230166171c336841d183d286650c8ad8985f0f0c50a428985060a24617476d906e16ce36a8832883f14041b580bf0d8e1884231439d8eda00341e48a3707ca16cc1cd839d083e34e281ac3c3004a) (ReplayFast.packedGroup 6 0xcdc19588e883ab0bcc83e41cb81ee04448488013003a23c40ea81cb099602b407b909111e207542658321060e0444009801d05e2029a183c6490cf20c9c35242f18596192414bc29704130fbc00f825c839703dc84888f103aa044419083ef003e1aa40e58eed0cf2097484141cb86421aa407b83ef003e072c33c820904bb0ce410742098222004c00e80ac83970c8407b8111002600740e586a283ab0444009801d066e196c339827919b2191c0e5c649015903de07b82f103aa072c09782cc839707540e580f705e2424419083ef003e082436d86d504ba416460c8e9d12a50976269833b060d08260ea81cb01ee0bc4190825d0412134c183c64918e60cda12ec3ef003e0c92104d09120b20fbc00f883304c6095c10541d5a1220c841c381d504120c1c82c8b85078a253c46585c11152074412e9052878b08240ea83070396424482c86db119a07440e9889304ba22aa183c209039603dc17884d3060e0e9e49786df12910c1e0e5820905e203dc26981d5074e1b7c46581d103a60c1c12e88a8874f230c1d381d111110e9e0e9825d11410cde19b89350daa24c219bc6df0dae2542183c8890dbe2242104c1cb01ee0bc4190820909a60c1c19b8c75074e163444486d711290e9e190833718ea0bc407b84d303960e064a686d7125d0cde32c80f705e20e341c3838b025a2ba434c4307841218f417880f709a6075429c81cb06420c1c31186a5067a40ea183c659071a0e2c34c8c7503a24152104c1d5041223345e2905e84130754104830706420e1c5c281d50b82074444b8263103d0c1e0e888c88413075431981cb0dba03dc25b82f104122324497846b099a247c489841508521e9437a83070902211a104c1d50c66072c36e80f7096e0bc41908387170a1a1c2c6887d111209ec266846b1106221432b8415041210a20eac1cb01ee0bc484883210026007419b81d507022ecc49e86dd124e13348384381a0b2414c2c1893d0db624ea19bc38d070e134c19b8fc5124e1b7c49d4337871a0e2c32c8bb3124e1b5c84d893e83ab075449c882d04c640ea0ead09106422ecc82c81d511960734194c8c11151075619081cb17661b6c4668ccb039a22aa0e5c0f721220c841f683e1071a0e1c0e585390aa22ecc322864d0c9641e447888f320b222ec26d86cd0db22e142c1856d0c6223d443f88ed0fea1ff40e681df10ca1f343c4855d1f060f120e5c0f705e242441c6838b11d6214413c832911e6134c47481cb10fe163447886d311ea196c34c83371176074c12e889883974244475832911e60c841c38b8505e2075419e81cb2075075684882f101ee0ca447984d311d2075419bd0910642192416686a511e219cc195c6d311e90ca6190838710a22e1407b82f121220e24319868f0d0e170444c832911e2194436686d911ea23a426688e504ba21fc12582c3115a07740978ae50a76074445d809f107a198c3fa87f7205e1efc6044329a122214407b82f10652163443f4329825e0b340eac1d11175072e19d833711e6170444c40f785e21d241f7909101ee0cac47940f7870e0c845ef909101ee2ecc47581cb10fe07440e788c68397163447740f7870e0c844468bdf0d0a42444088381071223c482c86cd170a23d43468aed0af2163c2c188ed11c623ac1d283a70b8216f44738899083e0cdc194900310d222ec4688bbd03aa072c07980f71ab92bb684888f10db223a436688f506420e1c3429059170a2bb459288eb20f215b443288ec964b17040e888c791320cdc45d486587764244190838707160e242a983a50b2e239c7e18c8890a342444774325866e0c923a4c2f1070e0c844288bdf0e920cdc43287490db61a1484890591183098c41948658642223436e8bb310ca24bc49c88c908d6247c0e8888f08fa15f448183a5128122361c3838917ca1a345f1486586422ecc36e838707122e143468be30b1a21942ba858b11820744444888d11020e9423588849183230c46388bd074a11ac460486587120e1c5f189270aea162c49b88fd074a11ac48e47498dba0c8484b88650b1a2ecc45389390b821d22432c3211766219444788a7039e24e2432c32117660e1c5c2868d164a21942e0903b11152c961c3801910f622842408f7f0b1620ec5928053113542660298b22a12f1b6c342909107de007c82c8e9d20d921461f7885105e20cae19086a9067a007c195485190a2253c36a8953212241641f7801f19963a7674e820aa0c30e341c381cd039e233449e864d0aa13a761f7801f1cea19fc1074ccba122306682c886384c620d2428c2f110a2218c60c8337059930665e288cd064241845d9c38d070e2eca5e2c58d12952eee2bf894a90c70bc4190838d070e21944318bb38c7e1542432c3ef003e0c94166486390a224f445581d311992146178832107de007c354863d0d4619e419e820e8e930e1c5c242f1a1220c8442a82f10e92218442886dd0dae218c43288538c7a3a72428c74910c2216c427c481003a004c41cc475014d1d26178909110aa0c8415f86db0dbe1b54431885b10ca1aa474e8c1905de191c324884f10ae21443a4883910a614b427384fb19962162429c85b03622052178d09110aa0fb41c68387071600641f3801d212e426443086df0daa216c432885f0996196c74a8c190ce609e442b80810212213c34c8cd9181a))) (q (q (ReplayFast.packedGroup 6 0x12042c6825d03320d3415d88831222210448582a911a90aee1c8888b126e211448e88d905530aec0ef80b7074a09f4796425d910223dc47e883f11f2234c47f82bb03be18d405b8657082a09f41a489f48497089c07b81cb0495089e1b6838d0716161c31f856f090215fc8278913111e211c4a0846b18b20aec32a81df123e236c20a80b704fa0d2414c87af08a60e9483d41fb814205f407b822703f611d412e82a9209e11f42bf830c855303dc1f783e708d6421477583370cd6120423e82a90ade15fc30042a98bc60aa4481888111ee23f447c88d30bea18d420a827d0f9e23fa154c1cb0bea0c941c888b3111624dc422891d05522362192c8af11062444420890b11aa0aa632a8053016e0aa212ec47d0b1a0974481430d921224fc1c8891883f71b741c49077067222c420f891b0b1a0ce444482bb03ba15d42bf858b1252249c47d832b074a11ec2ad88430faa1cfc0fd4227814205f436e8227067222c4437858d11120ce483b838d071615d42c5892911f61954195847b0c82210c62c80b500a6235c154c27d0e75089e050817d05521634050817d08ea0aa4113857f08fa03dc2ba830d121e22cc43888fd111624dc23582bb03ba247405c8415074a114c24087ad108a1cf40fd430d861a0e4415a430d839e220215ac1cf11050aa60be838d0716413c45a887308ea11ac1a58913123e195c15489390b0e18fc447848118b20aec0ee884711b6060413e82f50e2a1dba154c0f70722092e23e8902844f02840be847d044e226c1318826844f11d407b822710520e442bf882c844f03dc13182258afe11d4451839111390666438839110d505f636d836d10c2416414b817d11ba19fc73a832907de007c6b8417d82fa0db436d866f05ea06648328225056a027c4654225a0ce0b641b68297055241641128227049622a2113c3ef003e084c1074225844e09f443a834d06da0e341c488b71b3e1d7c3b0875d0e8a1dc41ba822503b607842b58942844b1c4409c8224844f21d41a6829706da41642f185f50bf2250c45b81e11b3e1d04113419984fa0db436d9067052e0aa40be8875069a416415e80b503321c44128c2510bea17e44a181e1116d09460ed9059071a0e242b5894303c2077c45b825120a50aa682c838d0712195432b8943124217d42b584fb05521b220ccc6db02fa21d417a834d0ebe314a0bec29720ce0db482c836b20d613f474885f9128622dc1b584fd0db6421446e906b0bf228341c4841f1d2229a449081991f1e1b6c0f082f504fa212415e80b70701028636e86db06da004c00e8111061a10a482c9067052e0bc405080a51092029c19282bd030a237413e834902fa21d41b5906b08ca13f474885f91242250c53488b7016e078462f417d816a2b7c38b875e8143044436e842920ce0a5c178830d0db6067c43a817d09760d3405088cb056a308c632877106e912ee0be830d0222004c00e80ad122a0c9425f88dd06922ee2214c42908f61204241832b11f510a6088838d00260e2c00e8db1014e11d423c846720ee0ce44218c9b123631642ba82bd030a222432b80b711ae24a40ef80c904fa0d2460e43818e221d7c62a419f86d6067c7d5433786d6303a195c0f7067224342bf83218722249a12ec0f70b0e16340e5c9390722244a0b9d07711ea23cc36788e8821b0e0447740f788520c841f7801f021a0c1c07b825d0d5103de0e580f702220fb41f08013003a10f4053848109b90436195810d02e6072c827858d20c615d42c58387002600641c48953120e251436b8933090211ac032904d1646248a195c10d02e60cac83a4173821a424447a88f30d9e0cac474410d839603dc088909106420fb41f0838d070e0e2c00e838902e60cdc47984290c86316408688d1065623a427084bd111a2ef447780f10b1615d443488e311da107c8374429839603dc08883c580260074056847b014905ce0e580f702220c84009863d0ce641740b986a2866f072c07b811106420fb41f083870026006400e83890656138419c858d0aea162c1e28065014e119c19b884b1246241c449909912890f1607b811107da0f8427081cb06420e1c1c4847b08e20cdc4918917120e24cc4a283a509762f8a19cc94b0dba24ba19bc6dd111a246c47d83a512510cae0e580f70222213a0eac3371a11072e07b811121220fbc00f81cb20b2075447888f30d9a1b6447a88e905e20cac33f8c0d1cea082c1919082865703dc088909103aa072c47988f10db223a436688f505e20c841c39059170a1a34343868f07de007c1958869210e41a2195c8d102220fb41f0838701e20b745de876309c61c9c08d817b064f11dc41e41d581ee04440e59067210603dc08881cb20ce0a5c178909120b20c940ea834304960a5c1928ebe83ab03dc08881cb20ce0a5c178909120b207543068eea83ab0e1c19386db11ba075443a4327870e237c0ea8876864b0e341c58c0d052a3162178c3ed003a04348428108852f41b436d86d512a5072e0e582f106420c1c07b9091052e082610486a8852f0a0c324905d003a04441f7801f00260a5c47a86d311d2132c053825d1ab50b2e0d88822852f0a0c324905d003a044400983370996029c165829685e303dc0888013003a02b421e82f085e7196c339827919b10bc607b811100260074056864721220c8435190830ce6) (ReplayFast.packedGroup 6 0x1ebc63387c711d6192c47240b1814205cc47a88f10db223a427d88e709fa21a405c84e7013e22ec15c84770f4e239204fc173014223d432d838d07160a0c08488f10c561b64474809f10aa061c66c8c590cd6234481c818911ce02c427384fd10d2046c16e80b902f61d7c41e87ab08ee1f1c47240b181420e2c1c6817311ea061c62c88d104fa017c08488f10c561b64474809f05e2194482c81a310d241a41b5819f02de178c2fc85f502e220f403788b7128602c4162835103c208a20d1c38b071a05cc05088f5030e316402f810911e218ac36c88e9013e21541f683e10266046c0bd883d08ee138c296418987160e340b980a111ea061c62c810911e218ac36c88e9013e21541c4841f08da21a408d817b1079061e050805f021223c431586d911d2027c42a817311ea03dc1f683e10c2a193c326833711ca138c4758869097e0e4454c84690a5a239c2738a1a813f02840b988f50146239404f8a9908d2239c0c386150c9a0cdc475886901720284478905902e623d42c790530586198c3d387f509ce1f3411386c2830f23c454c846911ce194482c82830cb60e341c58cd918b219ac468827d20f2163c2bb88eb20a6250c29782c30f7e28fa04fc0a101462394050828302e623d432d80f7071a0e2c1c888eb0c9a336462c88d1030e027c41e4187a0b2160c82981fb014223c41618651070e1cc443490690c123f0a084c0a1021223bc07b857f0b16028c0c488ea82130284477858b11c60eec050885500be03dc1f683e1002600642bf82490b1a23ac41e887f00ca0e4402988e508ea23a427084bd030e2c6202fc17301420fb41f083890346017c47a810911d223bc2ba88ed049220f40d388550372138425e841f11ce16342c58a8910fe238c0298f86834f028402f81a311de15fc47580f70366028c0d34189831223920d9c0a10346017c0d942498afe23ac07b847b11ca0e4424188e2836722ec0a9c15311dd069e47283910b16238a0a9c57f11d616340e8887e8213028402f825100be02840d184750596097202fc1a300be06b400e8475002606cc053405f80be05cc840894d06ee068c16980130032007408486c50d92054c7f48c5c82a70fb41f38157196d04261f7908f04923a6c02fc173210225341bd81a301ee0fb400f801300320f9c00e8389181a318c1b282311a3a054c61d8d191b26042412f8259034e017c125857b1205092e12586910d1e2ccc1df8bf284972de45b9868d077a0f0c59441a386020c7412586d902e6068c824431d84d606d482b430181424164180860d20d10c06050824b0db223a41808173014223d42948c62860305e408d82518356208a08dc0a110d2234433786d911d2215481c82dd01e21d7c3b18727023612fc472832706a609f40b980a111ea41641288ee883471b64192811102f20fb400e81a3036a06cc0848831102e20dc4098301063a2082180c0b506be20c413e866f06020d4c16e8c2f0ebe139c7748fa71d2217e441781e110390c9619281ad036a2052192c01f0026006400e885b03522c7218ec31d1819092e05088f1056e092c82b431d87de007c33f831d1cea082a125c1b5106505ce0b980a104961b3447886ad2102425215bc26b10650aa6163835b200d0976009801d014d092e0b980a111e61ab484a826b106905ce356817304ba0aa415b84750506092a15bc25d055211d448980f7119211ac23e8481123e240c42381cb056e161c2b7888f1282014c1d287e08553252c367892e84bb162c2bf825d127a1ab407b83ed002600641f38389120e0e4448b82a90aea163423d8467126625144498065209a248c28184e9074a2caa12ec57f04f205cc35686cf04ba249c23a824b090211d414bc013003a02aa12ec58b0d9e1ab432983ed002600641f3838904ba0a5c154890d08f6119c421858d1236140c2ba888900ca02dc494805305820e940ef89c9150e2cac3ea86b50eb10aa613c81730d5a11d41258475117e07442c68882852f23ec23a88f684bb1b3c13c81730d5a03dc211839111f61634440824b03a222f2125c65907de0fb4009801d0902190c66c868306b63a6405341738d5a028407b817308ea23bc472857f08fa23ac0c4c39111c5028607b836d01421ab43688173052e413c23e84750afe241c0bec917072224f2050c0a112a605f41b6894f057e062449e862d04963e5c113424b8142254c0be906706da253c15f8189127a092c54c8469124618b43288eeb06ca21dc46f834d04fa02e43a7905903f6163c829424b929e03dc1c889171e3e1fd440087cd18a2089c775887706ca237c12584651245092e32880b91396076e1c6838903b615ac4a181e1074a22dc22a84e71769089e82c85e30bf217d445b894303c2319a0c4c36d02fa028482c818920a6089c43188aa844f183c83041fba0b2077c0ee89430bee22da0c4c58320b105f60508bbb014203dc49e817d03120ce20bec0a1127a03dc0be8933031311f4483839108ea245a0bec0a112a615d44a2893d01ee0e341c5858d0b16224c4838391122e11ec320884b18b2062446f81df0caa0d2413e847b10960af40298467124602dc60e80cc81431b74050817d03f6216c19c857f124e1634444858b11f60cac0e880a3118507ee0fd80a102fa03dc23a8227049611f42fb830d08d60da42fc8e751dd61b24335867f09ce)) (q (ReplayFast.packedGroup 6 0x23ac1c882dd11c90b3e13c82c3059e0bcc833831d8c8a4172179c279124e0e4448682dd858e0282167c27920ce1b7c82e86470c8a02c2162c279059e0282161c90304aa220402f8907032e23f404f8263039e226a12ac269013d065e32282c28163095448a409f9062065c16280b1105209e404f864720ba1db417942c588ea0b1212ac905072224ea058c42301ee09540cb831d09020b74058431d84aa065c18e846b06420b7421182f301ee20b418683910daa2412190c197013e0e2c1c4867319110b7617985b3013e191416e431d84aa108c4188197058a122212ac2f3032e11f4234847f04aa0af415f884884ab027c12a831d0c8a20b218ec2f310620c7436a858112750c764188279013e41742c0893e85ef191432488c484ab09e404f825510660c7417b905c863b0bcc36a883684ab20cc31c82f31062065c04f86630fee1ffc6328c7b0de6074c31d82ef06e20c1412a88590496227a12ac831013e09544cd84b718ee20ea188c3a5164d0bc614186490c4d0b2e1a7834911c10b0e1c683870585065e0cb82f110460b2c4154301874e23ba178c09f0c7a0bc441542f78c92207a179c19710450bc60cb8823013e1b5c16ec2f3106d0b2e36f88328573239c27488f4856f0ae444a4197813e03dc2a082cb0c8e417441b82b7013e0b2c0098197003a1b4c419847b21110ade15b882a85b7424c49742cf8c7a417215bc197013e2f848414197813e065c7ea860f1061065e0cb882a84c30cd41f783ed07c20e341f382ad06b60d746858f56832f09840cb809f066a0b2c26b813107da422c36982d3056e2522130c09f066a098441b8673117220a2165c2611051065e0cb8830858f191c82e41ad877e2cba0cbc197035a027c19a811104c20fb41f38829064a205c45c80a309ae19e4339881f18ee208441b8509103613b417b8b7684c320c404f838d070e098432282c38b9e1542130c2c3105a073c130881a858b03dc2bf847d01610b0e21188191062160c07b858f01610ae615c84ed10cd0ae627384e9052e22120f3c38d0712079a14bc38b071202fc231428f8cde0d2417a82da8143028402f88f282e7017c0b98952851313ac492427b96ce1a4c5af41a3894a068a133c289195109662d78eac82ff00940bf42558c5e2682128c65b0cf9062e1e9818a84970cf47934229832e2792113c1eb0a6907ee29287f083b70fdc6be41cd87fe15a202fc68500bd06ee73b842a83670ab47c241a78a2a1ae20d1c62107d5067e27a869e8313402c299416b82f205aa0c3c3851f51054608c8f5a81e334440a840a589ea06ea04fc83500bf027c052805f20ae09ac00f80130032007441986d91639017e0c3805f013e099c130826b1032206c2c081cf1059017e0c3809f00be05cc00c894d06be11a40d18651123e062446482a91d32236c42f82f104fa11fc42382c5016e03c44398eeb09fa178c05e806f196a08ec13288b5111e077471f40f182f603c45a64189830e062423f88468313068c0b9894d013e017c1af819f06fe0bbc0c4419f8346027c16882c7108e232431887f718ca3b4c188905b114d061e0c3819f034702944a4419f813e05cc0528187129a0d7c02f80a1071a0e243158903033e0dfc17781a3111e0b0c33187f50eb6069c56188b4834f20c412f88a7039a315446482a911b5068e04f805f02e625341af80a10c56240c0cf837f07de007c1269032833f0e341c482d1059e211c33b81dd03be22d42fd8940831318c43fb8c651da5061e840809e821340ec445887d03a621ea058c82d104e0e4441440a58162017c04f8173129a0b4c1af837f021211ec320818707160e3462c83ef003e004c00e80a50666083a0c3c38b071a190462c83ef003e0cb4107410981620424481805f013e0b4c0b9894d0cb20d7c1bf80f70a8233fc5d981cb01ed054e190890c8213120c04f82d308f2017c0b980b1129a0d7c1bf8013003a0424464832f014d042614582968163027c058826b0b16209a058c09f05a60eec05881090afe09e432c809f00be05cc07b83ef07da0c34467864105524082084c09f00be09541f7801f06be40cc1bf40b1813e15fc2c680b103a2073413088a2816309ac40c409f8142027c45d81530142027c45d863704f605cc47a838b0712416447886d9057223a40588c6311a20bec08488e7083e118c2368869055620f43648e91051e17e44a187471d8a22da084c0a102e623d404f88bb0c6e416447882b90db223a40588c6311a20bec3378187021241a40cf85f901da22dc1a887f9193104260c380a111e2017c0b988f5013e22ec31b905905721b6447480b118c6234417d8109153203dc434847711ca0e44475856d12860e943f6874d0cc5061e050805f02e623d404f88bb0c6e23c415c86d911d202c463188d105f604246da88e5087a14b208dc14516990426234852d11ce12dc23988e5051e26843d1874a8163028447886d911d2027c45d82b90c6e09ec0b988f509ce13ec27e88e710d202e408488d105f602c441e811b153206243e381868313028447882b90de21ea20c3c47311c9046e05088f104f60ae408488d102361ebc3ff86308237028447880b90ca241640b988f508aa0e9447687310bea076a084c0b9014223c4328905902e623d41c6838b0cfe31641b28e750bc617d445b894306ae07843a882990fa2) (ReplayFast.packedGroup 6 0x92a126cb6b0e422d8c12685e304aa2cec12783c1081a2a8454e822516cd09561e0899d0aa63c143c28797081a093e28e8b66849b2d8c0268fad01160864307802307823b44124853904970e545b042498046280c4b581cf130108a62758ea8841301ac01183c1070a1e543c98c170f02306c71c8f051d52280c11085e7044602e40fc8755192e0822113c06b070a1e543c987970eee305c3c086fd18363c1471a85e70ea50896035802300660f041c287950f261e5c60b87810dfa306c71c8f051d5201640f08357017207e438887590e521f542ac85310eaa336c24b814a84131c4424b8eb683fb35dc6b941f1880e199433481b303cf382c6fc41d580660f04032805f0aa6199457841d3890a162c24341cb99f62da20d7c68d0dc106b60fc87d28357004c2d4840707f238346c841a98062008c54641a187863c6a0cdd01f1e3505ce2468173091506661139036832f100c66941958026025c4f3417d84fe0a0437441738c9633da0a9c2eb1acd0436012839682130b247224021802607ac0f8802081ef12a468740cd80820ffc1d940b786b207f2058c2e3023e028e7978210814326ac76f401381ee004c84880a0813f144473340659d42397c1d5405f953e103200fc0252051006601c8a1c8027006400f8013212204342c581d4803b3eb45cc80011711004e00e805f003211fc0098473014d017e00f801909a6027c0d5847d00be0fb41f384690a5a14341148aef0676183c354405f803211fc009801d08e602aa00fc0a300be027c1f7801f049d017e03280a300be02dc05883ef071a007c1c482f30b2502de1c683871f8902c616780a3813e098c02f86730032028c31e8c750d460cf423c847d1fb5028e32d867305e2006404f8013003a097c2a08301058e11fc055405f87c2183c2a0831d1b31006602f80b10146120400e8019002620e405840a3803a02c431e86590a82336433c83890586042400c80a3013e004c0b981ad016e04340d781a10512119c05340b785860e240d68019014602c404f858d0afe15d405b81a10512119c0cc830d09da054a05bc0b7037211c414440b782f2027c0cd829702fa210c48d88d71252222449a80530582195c05b80cd04fa0d540ef8c1c82fb0e2428b82b705721b5c4268925128e014c188417381620b0c04f83ed07ce28642848467034204342bf81728213027c04480a280bf02c402f80658c7a150482e40198162017c31e80a30586027c0098019071206a40d281ab0212161c2bf8065021a0c8482e41098146027c0d58195034a06a4058805f0c7a0b0c1f6801300320f9c1c4810900ca0c8482e8509035a0a24233817382a6074c7074109816218f416183ed07ce1634086905d054a3a1c28284670395017e05083ed0146027c0d481a1036a06bc0588659058600641f3838900be05cc499887706be3a3c141825d08ce3b94491850509d606b2051c09f00be028c050826b1295028e0f3809f07de007c0cb907f04aa02c412581090b1a15d40514109849202c2051c24b03ce065c16180b10c7a05f432c838d0716165413c86270cf2028c70782090596089423584d30a5a139c15d82b5121d028e12581e7032e028c084424b83ce065c0be80b10afe0934130810d08ea092a130c63d20ba295c63a424d8cb22ecc52b8cfc849704342698013003a1aa483980aa832f02c404f833d04be092c0cb85d50afe1aa463a84d30219092e19e84751172135c3398c770219065e058863d0a824174104824b060505f605882c308f605f40cb824d0baa17440e5424d813e097c0504197849a05f405882d503ce0fbc1f081970a820cd4130837e835b06b41de83c3165506b60d68bec849b05f4058847b014218f42408a5720ba08242bf810c82fb0934058847b00be1964161838d071615043138bb30c7a05f212ac2c501610936058847b00be0b0c3118615049a41745d9817c849b02c4240847b17660826161809f061a054c36b82dd0395079e0f382088493043423a830284130f1405841e7813e0fbc00f81e7211a02820f3c0b10026007483981e7198e1964141838d0716190c31386790411079e05883ed07c211ec24084dd01621964141838d0716190c313867305861aa4198810d0afe09240a981d38dae0c320cbc5df0afe1772058c1d3013e065c577826503a6065c2a080b105b6027c57781b502e60fbc1f383892016079c1298de1053e06220f3c645071a0e1c67e8550832f02c40e9819702e502c60e981e715de09e405882f70c8e0e2c1c6824d0b2e19742fb86270cf23afa126c25515dd079e0e983ef07ce42042cd81e7049a180a16dc2db12990a261928935051221e2192c32510de13a4436432589da13c448d42f783a605ca058c2c30606074c18680b1013e1b5416ec26b1c1d079e2cd81e70b21074e16e81d305ee166c04f826501410c8638c8ca6860b081c2cd430383960b0a178c38d07160bc217bc2dd03a60b0c2a082c703950b7616e854106390bce2fd820a849f093c10542dd80be252c0e9c09f04d6074a167c3ef003e3a5410541d384f20b0c04f82cf01424174163831d0c9202c470782dd117e243c0e9826311390b7616182dd057e18a41c88c6f05ed0b7632482f3072222fc181830505ba2272179c2f706060c1445182dd8496215c1c8885c859f09e4167831d01410b3e16782c304f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2d140b58b9f078216d420987930f023c142a989c083ab074403181d51691026e7c080eb040e117404d80c083ab2e740ea8b8506b21baa14bc5ab01d63e042c3829686b332143c98781027e3c145d285531ff238c20eac51f15aa16ac1de803b1d6a2c2c09f87950f2600cc5d287770f02019430689ad1d52154c69a81d50846112c1f88c9086ab08541a8c6930a3e28ec3ca87b5193a350a198c54306610c7671084c2857728ec3c98c17006a306c3c080391e7e01ac28f8385077a0cc4013806519c20ea429e817d0caa07843e38c210f5a12543e882bb144d0b3e2da8403059e0c721a7c0671c4226ca1a6cc850f26305c60d87811e0a078432a83c11d521e5c37e87950f6a1a0409c813b00723da4035851f070a008c7658dbf02fa07e40bd8dee869308547cc433d8476093219dc69319990cb668d83c100723da4011806b070a1e4c3cb8c170f0205f437e8c1b006a26fc7828ea91d9619540f081f90eb21f543d884510c221064777855886531e146ac42bb8b4e15620e8c32903a2018c19682ba8673003c72742bb8b5637cc55882ba86230f5c188432d9d6a0ef4307820507ae009c188d01906690746194806303a20ce418885a90c1e0f040198c850f261e5c3c086fd1e0a154c011899d00b207d46598b3f1ed20cb219cc3110c1e0f040198c850f261e5c60b87810dfa3c142a9802300b207d46598b87027e022c59f8c1b043e40f20e8c06306523ad43ca87770f260ef4307851f0b560cc4013839308460cec2d481d106722be401c8f69136e100c584433995060ef4307823b080e267472485530aca1ab40328799005e2c2460581f11e9a038c70541d1804e1e5c37e83bd0c1e00cc02f833900b211f42bd81cf03a2267419e433b80c63ad43ca8777077a009c1c983310a7a1e4c3c08c17070a0cec53e8a81161a04fc57c806b00723da460d803509ca0ea461085e7092a1d5219dc0631d6a1e543bb83bd004e0e4c21283310a8a1e5c37e87930f021e6c3c7860f0a3e00cc02f83391e0a3b8c02c866108fa031c06281f7039e074419d813f067b022c4b4902b12e10cee32a8c6715ae1f543e787590d121abc1b786e286731e5c37e8033004a366c19a4331877a0cc475a432980c60ca43078df31702009c1de803b168a00e410283d708260cd63ca87930eee1e046c783948653018c583860f078200cc19c83350b520cec5a283290f26148c750433b933a154c291806486732c1c5cf813f168a0ccc19ac72117010cce01983c11ed20cbc79d42db88060b6c18e43318f2a1ddc825432f804a0ef43ca87930f2e1ddc3c086fd135a0e547548ee30a8a3ec2196c9b708062e0a195c1191c810ca601c8f69136e100c5cd40df81a20ac406f8fbe864f376460a844b0846030c35b43219baa054218ec4031d9a30b416243118e422c02182c68b0f9d0a5e1eb85ab091a1224296865f1c5909ee296897884ef01b472d41cb8b52100c7cf8e490c021aec360855f191a189c332830480c7018c5b1418b805618341ea8205201639346b0844101c2315c14b83df002a34cc61d8d510911018e13b81cb15fa16ac0318cc116ce00ac5518e4d00762cec01c8df316d60f54102860d07b6358422080e11efe0c4414b853907be0054205827b1a6630ec657818b0912154c088850f089617243c183ac8623085c18e8e8085cb0b94106406384ee0c4455183d5040a00ac2d58321045a095c031432184ee0c446f98b6b16da33045b3838506420a22192cc491a710c866f98b6b04260c842054257840a095c115822d1d250c866f98b6b0b3e3c2434687950f2632747c985c3169a14e44de83e50f410c761028d611efe0f9400b9051052d0c460e58afc861b100c17840138026339a181c0130b99078e00981e2837b004c0de43018026322a17bc01306f10bce00989b885e3004c66842dd802636f216dc0130ce90b560098e84859f004c70f42cb80263792164c01318510b1e0098c34858b004c1f942c38f26275a144cff100b7016c7844277851226645b042718f2a3cea06bc60b043a0814161827704e2035c12042c3840a38ca0d5c0130c1216a41fc81bd0356349c30b855f1db214da144c2891792072c58b8ae10b560aee30785af04320a5a15bc219056d0ae60098cfa856f0ef4013860f1fae374215ac0171b250a7e4db851d0f263a82144c1cb15fa0a245b54297840a0f5c62b8017007e082c68c822d031219a4691428980762cec01383bd1e763c6c3c985390f021394102860f201d0a0e28b8edc85030ef40138f1a84fb051404f42759e121a4428e87d884c31c8c6a440438476101c03f8cb5002e3b542da8211008618346038cd31ff609d433f81651881072e5b1827d0396098213fc3d11a4909862f183c115422a740d48b3a83972d8c0e5827d080e09842d5827f00260fd45518ae3074109fe20383c116ce39fc124c7930f02092213ecb6304fa3eb459d8d3116da0f042078aa1153a08245b3427d96c6072c130c3c1093509763478b351a3509560118033070a1e4c0be8793044a1e0432a8f04849f004c0cb8dbd1819093632e8fde8397072c5b542499e0a154c6e241cb8b560934124824b167639b40098b61049a072c28b8e69026605146648b4c849716a43078407133a3b342af81aa84932d8c7d6804d01160864307802307823b4412485390a9a) (q (ReplayFast.packedGroup 6 0x183c10c82311b26141c137801700220d6c11f407d810e3d0481b822f002e09cc03e807906f63c740a78dae86f308c461d85ff07d231d426d40d58c1a09e4102802b201603521bac08718950d7e28b852b12f90d663f987728587325c1614083968e020c584434f87f214ac350812d1b1a175a128c5050916199412843338d1a112c67184f108461b843308488865f033c6bd8e6a865b124428887d913ad0c7e354895884ab095473f41c78016071c0e4831e86230b6428342bb85b23f32156c51f00c509667c581779c4605dc5e94249828a399a0fec2310a0e30342ff41d59e463a0a0e8c4051c2106ae20282ba82db370415840b7804a3c5a033c2af055a05b465e405d880e0bc2009c06300ce017405b801300c6019c02e80b7035634c45c18e151e7e2cfa0d5c06300ce017405b85ab0946100c2928cbb0356018c70a85230a4a07441f28edd167e100c2518c170f0238e460d8133043e141422583ad0aa632e20d5c3f508720f441d0839b0a9e003c6e18f7a8027004c03141a387ea0752009cd3100262e0c0d58407078209246b44013880e16ac25185251976068c1fa843907a20e84009839b0a920ed40078d748347068c0d5c03b1601068e203860d03f902de4cc80b683173a843ca87771df502de29185ab004e0ef42f184b71d42068c0c580b700762d243048205062102de5858af9150606aa02ec06700c602dc4cc8259065e0cb401c8f3f0b3e017466083d116123d744c4405d80723cfc5c184a30a4610443c98c171a5e38e460d8b510266087c192805d16dd0cbe4cc82591a6205ac59f42599a622e1a05bc32f00ce02dc6988b84816f019c197825900c616ac1998523016d0cce7368ab10c1e0fe403784091b32240416340b79cda2ac430783f90a4a02dc7a48b6f12fa0dc452282191b32094c2ee854704161a5400d8d7519190cbe12c8067065e018a198ccc916b90cbe01c83bd1ed212dc15b8ba106660a042928b0b07ae0814291897913ba29640e7829784c627f2093c4a9024d096612c8297174a04fc5a4429780ce0cc4033813f1cda2e1a12cc06300ce0a5c1de8259169610245a38d690f261e2c28c8b490d620b1c24784a909ee04dc59c425980c6019c14b803b00ce12dc031813f065d049e0938258865f2c345d1851903150a5e14b832f069b2d24198ce6d167d0cbe20285ab065d0a5e1de8525052e00ec5a483d70a46183c52c42978b560a5c202832f857604fc5d242bb8a4a128c65d83f9016e0b1214bc4e7096e2be41978eae816f0fe40c380b683ab128c17841d18b6a0b520d1c3bd00723da40138e671d42019409c87950f261ddc60b878107260e5460d83a90a7a07843e387eb0ab1062e01180330782019475087950f261e5c19787770f021bf478b89ad1d5201642a28f94830f1a6c21d40b7834616b2033c063016e0aec0e881d5030e0d341988039151e16ac14b835900c60cc473d835f04620d342d5834f06ea019c382878503150dd60318e7b06aa2dda1a7c039151e2c241a7837686bf2dbc1a78b8286b316d416483fb080608c42da860d1d9a0d641aa8376852f00e45478b5115f62a6c1ac8f3f16b1095e34681cf1fc9077e10a8693023217220c3c0b700c6075415d81df00c60d3401c8a8f0a3e16ac1e8818704ae3cfc2088b0916b22b343ca802b204a32741ba834916ed095e1e88039151e2c3456e8b5d174600ac812834f06ea2dea0c3c063069a00e4547851f00d616ac1af84110f2a1e4c64e8187182e0d242478e39183604cc10f8377052e095c5548cbd042e33ba14bc02b0b562a6c5a79025042e40cc1068abd002e070c16f829719450dde57d8a8315fe085c575435f87a2018c2d58b0d15ba2d74015902506ea0d545bd41df866200e4547851f03be2e1c79f841117061e543c984af193a305c1a48e3918362dbc099821f064b085c17189f28577018c05b81d505760c9456280390b560d7c1ac8f3f17350d7e1968b06864b26645c042bb83aa02dc031832d160e2e7c4cc8b810056018c56285ab07a2409415d837516ea017610a805d1d5d095e10283d10056288c1ed8c571f3e095c2a7801706490aee5ab8a4b1a5d075605b81d100c62e7415d81d517090c9e193801886b308c4770802b1c9a18341ea81970d7635ec65184030c0237842b2856f0d8203ac24484fb09190d460708097024632ba0eac06300723cfc5d08b9d208a2d6c2d58f0915aa1e4c60b8e3902660f6c7cf8d1705d634e20a6ccc3021d02de0ea8359016e0d440a6835f06f20dda0c5c2052032062a1bcc0631cf60d5459e4377952e0f5401580630a3e16ac5a584110f2a32741a48b3d204a0dd61718217137a083c12b8c2486bf018c1b48b3886a30d640ea8063029a0cc459f414d807602de03183590a3e075405b808b15f20f04642833100461e4c59f8f7d0f020f440618ea908960f6c22084890afe25ea05bc06306b2075405b835f00c60dd457d814d0f6a0d4458489b31cf62bfa1a8c1651cf6090c57f821306a10dd60318369829a125c08a87b51a010d7e20382491909077e1988b50816f147c1af813f161a2b5c56d83c100663214011879b0f261e5c7be878f0f021bf406180c7018a0f447828ea900b2077c225844107b61224330857f045e1a3437080b7141d0d7e09f8331170d0d660ea8063168a0d6401d8b0686b3) (ReplayFast.packedGroup 6 0x2d405c8754834b0fe47c540b988323952032c05f01060f041d1801300ca069405c827902b614a41e88b45169618347dc41a581720fd42518ff7061a2d2a05cc1d3167d019602f80830746004c03280b904f2056c0d240b980460f0413c815b1692103c5018795193a0972032c05f01060f041d1801304f2056c1a68b3f0b3e103c1e88795193a262202fc3a3002605e4041805f00ca02e41e081791dee2e8415b8b9b01eb147417e40b980d6008c01983c1070a30cc1ca80b9182e1e040be80f5183638e44d48ea91d4205240a3865503c213bc3ca87970eaa1bf42f3805918ce07e46c140b98782008c6198395135a18e40358033070a1be43c98ee300b23a0c0fc81c9013f09c420b800a80cb017c035808307820e8c0098179013e01945cd825515962b1c1048f0880cb020c03280b8835b183c13c852b07f204846c68d98813f027c02f814b8172020a07acc170f0208a471c40b980d6008c01983c1070a35cc68d86550f2605f40d4409f80be0e8c009809f03aa01bc1d185e308120fe430785e30a56145c3588a730d86080425382c4813f017c0358083004600cc1e083a3002605e41c2809f17422b1c5658f71081e3a2c50a87950f26088c11081f9182e1e0471c8ea901720a64395814b01ea071a04fc05f0106019603583c1070a35cc68d8793182e1e0460d8e391d52179c27584ef144d017e041802300660f041d1801302f2027c02f81af050a09f413f8e830a221e543c9879700ca3df43bb87810dfa0e5475480590fca113c0d6428586ee0f0477b8023006605e45d08b9d159e2b4c741851109221e543c9879700ca3df43bb87810f161bf42aa8557135a3aa402c8427084a113c0fc80c90e261ac463086f709ee169c34483530ce106be0118033078205e45488a95168e2d1474185110f2a1e4c3cb80651efa1ddc3c086fd0aa630dc1ca8ea900b22d2429c844f03ea07e40fb860f0b26032419a847d0e261f346308c67068e1ad42f186c914e5017e02f83a306ea004a02fc09f01060f041d1801304f22a5c5a381af169618344cc8b490b52145c1a7805f059a352a0d7c3c1168e14ac2f18ef71692183c28b86b100be29cc52c84790b0a31fc7a3409f81060e8c009809f034a06bc0eac721170506be1e081af03a909fe13c8ac502b22e7a0eac1d3010e183c14241d384f209fa0d7c023010e183c2f186b1130e280c5da8fa71add06963908b3e813f020c1e083a3002609e404f8b8516922b545d0808702b22e940d28b9d1d061e4c3c083d1135208bc412896f0bce07520d2c3a30026021c5d080830782145c29583d112f1027e041802307820e8c0098279013e06940e981af010e25ec1e8827f956205645c3427d84f209fa0d7c1d300660f0459f8b47168a2d2c74185110f361e4c3cb83d10f1e1e0437e89a900b208c42a981f50bfe16643568661035d074e1e0860d1a362e1c5cf8ba30f2a1e4c288868d09221ed43c08f7d09823aa4061842307a2112c244857f07b5069604f808300460e8c009827903a6069413e835f04ff2b340ac8ba284fb0e8c00980830046027c0e983c1050a2cfa0d2c3a30026020c011809f03a609e40438b3f152e2d2c1fa852b07a20e8421c854f0a92344c623812d034a12342b7837883a70f043068d1b170e2e8c3c985170f023df475480c30a5610e422581d2813f020c1d18013013e0f0420787930f023aa43ca8c9d0046280c12e808704fa095c5cd427d8b3e103c3c983851e8a1e5464e825717022d5c1e8814f104a25742778f7084af095c7f8425d968a095c144409f8746004c041803300460f0420787970dfa015c06187930f023aa4225809f010e00cc01183c1081e1e5c37e805701861e4c3c08ea90896167c295827f13de2dbc10a825c813f2cfc295827e8107020c1de83a300260bbc04f89991616183c7fb8af9056e2c1c13e8b0d0b52100c14f427d813e26645858ff715f20adc5838039077a0e1428e8e7f00ca1e543c98c45182e2bec60d85e704ed09266188d28813f009c1de8b0913322c2c307837715f201ac01c8c330726108c1248b071d06144404f827d03aa1e4c032813315f6167460b8d5518360fa42f389b7161909261fc852b1ce2145c1248afa86ef183c03ec21900f90bbe1d18d2d002506ee15c8b4a81070e8c00980831a5a16dc58040838746004c1c281bb007609e45418159161a167c580806f02b6020c1778b070586275c0368795193a08bc1a4837685df00ec580827902b601bc0418a8302b22c341c383a1042a14e428b8f8283770e8c00981bb07a234b458041bb87160e8c0098d2d16020bbc57f83a300260dec6968b0715f22a0c13c821703762c2466f8afb092e0e34586860d1fde16d42018231157a37141c08272871b01ac1c2851d1d8506ee10b83a3002634b457c806b160e2a0c13c8385092214447618b0d0b6a08c455e812903750bbe6968b0705de1a4c10a8391074e0e3458443a79a5a2c1c2dd85290d521474503897f04c629c21c8c111022e32b457d438d9a5a2c1c349832c87170e8c0098d2d1a3e2c021c3c2791a5a14ac5808a8315fe0fd41c383a087133acc6914327807205e42738326870f15240968f66865f16d4770860d07a209e476785290806065c30086bb0d82159419741ff880a07fc10181e68703096c2b98cec86ff181c0ac423f840a))) (q (ReplayFast.packedGroup 6 0x29443698a4c858b11641d842bb8706171a15cc51d0a2e2f9a15bccc51f91071e24a81c6835f04540d740b7878602da14fc52105d9010e303804285330474845412f868a04ba12ec62104b903561ea80d485270f0c549418787f2061a142c43d09bd0a0632f8ec684ff195c6fb427d9cee2af2138c657184104be0978aac84c30f2c4cb425d8c3a312212cc3c9073109560358e0884a3185c30f86a6848f318c1b085fe848b09141238bf717a1092e08d8ba9175d07e60fc8bb7178e04d45df41f982362eb409b8ba6839b0ffc02081f9079a073477f42478a36144c5e742458a46147428b8bd6847f29cc53886d1148908a64ca8e370561089e4b989830daa261a112c98513061b6c4b94209945a287c17d8a4e83ff110c05441fd82c6091a0fcc65f1e95074e0e98b7283ef0dac1b3860283a7074c5c941f19726144c5ca41e594e629bc36a8a4482b306cc0ac41d58a3e3e72022c36b1d0d006602280191fa62e220d6c02f0771027e348815106e204cc4528316808b027c00c804503ca2c0a050c52b0141011602285bb15a200640f2824b035a0f0c7368b7c835b00645a082b9171a29fc0188f6900c6075455c81ac83cb01141ff85a90c12158c2fe8c7905e5078628083b883b7112c27941cb82523efa022cfd3008906f67148049132a301c3348d02808b06f400c8ab9080e16ec56885a90c1608ec4ce860303962e3436086bb0aca157c0f38f9f03e2038c313804508863d3460541cb89ce07920dec09f00322d045598ab717162c0c011872116fa05ee1e1817b16a63e9428e8ef31cd20c3c3cb814102861bf40f08eca836705142888e6882f70f0c0118ab7156603b40ac8b8d095e31145b186810a3e1f7c099830f0f2a1e5c68b900d02f606043b48d7905b227c45b8415987860e0c011803100d614447418e690f2a1e5c0a381490eee1bf44d683951d9610940fc81f703921cda03dcaa700f5035e397872d0e3e305c6f640cf80821f8a057c5d3166d027e2dd8ad10379020e10f82ba80cb1ce43e44059825200a404f403d8c9a166a00cc2790c16004c00c821d158200f45a1823b080e267472485650106004c01e81e5168500f600980cf172a100c01c806f00ca2d942d4860b00323d2410e81db16fe009c5c980d7095e00f4582808b077e3a3405786f90eea0b9c8068059072a0cdc29081cf12d100f600980cf172a006456082790079035e009803900ca2d942d4860b00323d2410e8b9303662d5201ec60b040a0f5c06b8f7f01c200f40e5824104a60a4416b40cf802601945b285a90c1600647a4821d1726033c08a8e7b16a9033e28a813d092200e46e587070f8613dc356870300d6182c1c285a9183e0c9c1ef83bb015d01962d4860b0032004c10e81db16fe009c56082791e3205641bd8b05168600cc1df812900ca033c37c877502fe01641c980c303ea108c1378529015206e4148815704810196032801881071b040ff899f03cd01961bd821d0c1608c42838fef18c6334c2ff85731b0900660ea80650e42004c00c82091685006601c801316e62e4c5bf808316ca0464013860b0b52178c00c8b95080607f458283bf1d1a1be43b3877500b20c641ca41fd80262b040fe40198072004c5c9811915760c9c09e8dcb003230541dd83d70e061c142268427160a1ed43c28c951dce386418283aa8107004c5608279046208646c98507003600440e282eb023a0374041420983ca059410c824283fb09e411f41e58c1608642838c630ee506f6305820507ae402c11f406580260fe40ea84a9037a2d0c01c85a905aa2e545b9860b00ca2d946e5813d0e0e1ccc28d83710242064408880c3202a33242e98e451b59048628d8f5880cb09e4254812113d60fe430585a9046208646e88d931a1e34fc2a5854703860ba4032865d0ae60ac41be826e835f00e40d741e1858203240fb8c1c82b3101c7668158819f1e0460b860b0b52100c7668279007226dc71c8c1b077604cc10f86011c92154c2b2855f0d820eb42258529019e09420eac60b046208640fe8507181a334c5148d8503ca3c920e9c11716a9046e09e811a838f148434484c4808b01140068015080e3e7c36086bb03ce189c2218293015506ce09a8115036506ee1f48d0483670c4413041af826a09820d2c5e1048a0b9c25784430c320a5425a817d812e048c056414b880606ca010c0210ad503d622080e10151037e2888fdc817316bc10d89bc81672c3401d8b4a81430fe421e8dfd04b1027e06f84731e41020e6d88e4b014d0196118850705b628aa02fc36b048d004e04183a30026017c032814b0046028405980f500d6183c01983c102f20e1429480b9159205f44d683950df21e4c2a28ee300b23a840fc81c90a3a027a0a5c05f0746004c0418065034a028207ac0f504f2056c0dd40b389ce052c01982810782008c7d1805903923b8c2a2806b070a103c7448f071ae61e543c9865500161e0411380b31bea3aa20a5c0a107ba03d6273827902f2056c07a8b4481430f0477b84e702f2028407a8b9c81430f0477b827902b62d2429484a31d12028421183df0a4d02e61e08ad715b606bc5cf40658172052c03241af844a39fa0bec4031ef102e6032805f010601ac273802300660f041c28fa300ae01640fc81f71a3635cc3ca87930caa305c3c0817d183638e475482230bce) (q (ReplayFast.packedGroup 6 0x2be2d782192086374203ec03704f2007403e8b69015e2ddc5c180b302262d62059cb7706e22d640a48b4700762c2410c80b28293148c09a8cab1d5d02ce56680250786004c7538f1b171a108c29c89cf1b2a127a057cf4f006f00745ca80af006e01f42968245003a00645d180b316ee0dc40a48b9b158e1a445388c81023226ec3598371148a004c757897d04ea1e543ce826504a6123c3da873513be284414c84c902a2064c2f581dd05420acc16982d1084602d453583af1e5a2992059c019003a01f4122852d006e02bc10e8181024626ec356852d048a004c4be8b8d0166094c7ff40b3948a07940c2898d01c211c42418a35011502be03e801d16d100de03e852d048a007401b8d07026226ea01bc07d003a2da4122821d172a2e0c5cd8b59022a125c8228b4700762c2401283c31de63c6c3ca85390f6a269a00ec19100fa00dc05980af036212a400c84a1003906c610c8f4f19e600645b98b99027e1ac41b883f90a3619b40d88b55093a04dc27b81cf0f8227a438f89af13f63d0c26982ff14a906c600c866d149227a44e981371ffa2f02057c0370166064403e8219036207e400c8f4f16e62e64358837107f219b45a1813d1b92022c4bb80af12cd07e600c8f4f17321ac4679824b02de08640e7c3f90cda263c2698c8e8363086400c8f4f16e62e64358837107f2146c3368a49168604f405789d2832302cc01b819116e601f45c981b10d62146c00c84910232408c3d9878b09ee04cc09e8b431ffa00720dac13d1cb237540904191806e02cc03e852d003206c4358851b036a29ca0c0c14914e60db463f8bb51afe404c13740b380fa2d9401bc037007609740c083f900fa00640c8820901661ac409f822306e2073c15f86c90d9608047d38c7f053a37a40fc42bf94a2097c4c341cf80fa060412e8037032200ec10480b3027e088c00c86b107f219b450586b106e2294401d85170822261c0ed82651606278c0e780b68447145c16b8b70841308747a88539016e2a0c097419180320afa01bc18100fa00640c88f4f0446086401b41f986e2082201bc3f90d62145c00c866d08221e6c3c78037167a0dc459686e4806f1ac409e803703f20dc45524223843200640c88f4f16be0fe433686b10a2e29cc5058aa31676018c2d584110f361e4c3c7878b01823ae44e28b4d09a612ac2ec8f1d05ed064628b8b6d1696104479f813d0f3a00c439a8b0d04462dec1b881210322044408980c306622d7401485d31b55088e56e822284bb006403e8b8704ba04fc28b82d716f9097600c807d03022e1c3588517167e2d8409e8f4f16de0dc40a481f91f4e3bac4e641f993aa02bc52840b380de0fe400c80b3203e02da0c0c07d003214b40fc825d0a2e0afc0c082da857f145c03182d716d9097628b8b61170e06063588a7302921b243658fa70d8631fc1b8836f06d628c43358d7f030227420fcc51703f209743588a730292196c36486cb1f4e1b0c63f8bb5068e0dac518866b14e235fc4e882f5057e060609b81811932004c4c6875f08e211ec3d58a650fda298a15fc9d10b56018c1e58a5907860b5415f811a84bb2db428b84110f26305c3ca87b5125a24ac5cf8b4b05da4114161813d00ea08745ae859d1e1d07e628b85ab170e1ac4539865b0d921b2c3618bb506d6185430f89d103f23cd400d825c85b72db403785ab05b602cc28b8b6d1de61e543da82ed973e3e845bd42db80de02cc10e80b70a72176434e869700262b745c888090796158455a42d78822076e20080470d62145c3c981db13b21e2c10f8553101e3b041dc4223843a04ba01bc51708221e4c3c58c1700261ac479f813d006a00dc4ea807509ee13e42e98b370446126432b845314a21ec41b9875885ab2eac7868b10857f187c30a80971e690ae624b827483b7100402385170d621e6c3c989d90fce1e2c2a985f107720f640ed427380262c0a0f8c01316f9030618983090dc901f603e80c0836b1b245da8f00836300645cc414994e63e9c52240c1818202841fc86a1025a08747aa8d6c818334b406040df8d962ed47e640c18032037c0608fa703e22e645ca86b114e606d44c340c181be09e400c8149160a07c45c98b4317322e545608147092200c43588b55043216bc15c8c170f16036c03984f30266087c22582731f9a082c137836505d2006c00b8a73180e06c406042b996e62e4c3488b95092207c43d9902309820444211809701ba264c0548d9d18d61b0c53c414981be09e400c821d160a07c45a18b99172a2b040a38b55023e176a0a3cef114a63ae206fc0130032037c0a4814705722cc457f8b09160e2c0c20886910d6212443ca879b0f261ed43c7878b0796130437084f30846198422580dd09110ae610c82b88293037c10e814905722cc457c8b09160e104435884910f261e2c75c84f70bd22bea15cc027002600641e1840f1e361e5c29c85d918fe0ae45a38b8d1af20f2c4ff42b98786103c3cb80130d62297c5058d7907962d020a4c019028f2b5c5a58b0d15b62e7c0ac8ba281bf004c00c82b905aa2e1c20887950f361e4c3da878f182e1e2c5b78b8116022cfc5578b8315561a4424880310d62036c06f86e10dca01cc2798149028e1fb415f82211bb50b5615c84110f26305c5808b3f17063bc406d85e916a107960f282d50dbe1b5c53b42d583ca) (ReplayFast.packedGroup 6 0x94c0f7856f1bbe3eda027c51f005a0e7c29c8ba116b601b408a81371ec6069c0ec87c10186103438f805100a6013c6fd80070012075a032ce1707c6019480640e982aa03a40e5405b82a60f1c6af82571a820f1c51a845908be373c2dd8cc5096e00b470b844107c6016c0cac02d078e11041cf85391c2e0f946af8401008e33140ca809702c607ac1148ddf0cd2390c24681010a1e08bc0c8820c84af154c407821f0bde1f9c14641539a82054a0ecc7930f160a645d04153878e28d422c845f1b9e331425b802d1c2e110475283e31ffa019402dc17106c60dac02d4065826600b41e38441073e14e470b83e51d4a28d422c844b1abe373c0238cc5032a025c0b181c103d6377c69c80ab05d60a2c117820d04262e8401181d900ca0a62087c3c91b721534233859a80b70e6c1cf83e51a721aa4341405583be0154087805b16762cf475283551691016e0a980310bc6016c5af8b2114763cfc5a7879304ae2dda0a9c0310bc61c84144410f80aa077c13c8153021d082e0e2820a82a70f2403f805b16ee275c3ca8c9d1fe2084c0a9405b80b60d22146c79b1e1109d621b8460821f01540ef827900fe1c845bc8ba1092209d40888117195a2d6a02ac1df021e0a3413c8055167628ec13c82170f2a1ed454b83c92082054c59c8b4705c6268c0068017204a083a02ac7bb00a909f632e8a3880ab3c2410b8aa300621e543c98c9d182e01cc10f83c91fc2015429c89a319da0034812827c851b043c0ef828d03022d22146c0310bc60604144cb6b208a28ec79f8b5b0f262e8412bcc171b9a0bf20a7c11f1ebd043e08781df04f20f2403f814f168e085c4eb81538f361f9c3ca8c9d0f6a167c6718fe10be2108c29c821f19d9053e13c807f00ab008c01883c90a3a0a2478482130f2a1e6c3c987970f6a32743c78c170f161bf47f0825700e201cc29c8055043e030c0a78acd1b6e33b46bd85b904f9053e24886b1066613ca087c1df04f2060403f8b49174200c44eb82170f26305c778807316b6087c08f8a1680ff0f241fe89a308b614a4222804b062e057461f822880f3053c03c807f002a00341ef83e902a6043a0efc1a107b614e47f541a18e4208220c0c60f0301028e058827901460a340d0830f06322db419a83c70a3e0f6c29c833716f6077c3e081ce866f0f1c51a8459198a0f6c69c833505ce0cdc5ae43359b9e2e8a187c293034302c405188050162028c146830f0342018c0098279066a0da45a94335802608ec203860d049a2e340b28cf50102003419a8e4d087e10c43018ce90c01068613c81a100c6004c5a98337822a0cba0d0c06300260684197c68d0659068611d860d049a0f44203811102322dc40168441012e321c72680a7065e034c0d04335849a0f4400a800d1b8639341cf86030d7634e2198c0171fd90cbe11d8407010200341cd83e320190c3e402830e864f3e7c69c83da861f004c00c8b8e851b0a341874325810e353a187cd4105250a662888e02851b09e41bf40a381620a6418780a300262e443028ba30a2200b406e8441101a2d741468ef086331c845d2431787fa14a44d1845b1a7a00346528f7283730dec0dc4313846216d476b832f19a6055c0d08501061303a47e040a38032004c13c8313061209e400980310a3a18341868b8d046216d4346832d082204443c98c1700e23bc40998b530146318c66983df1c610c4e01882990a3a10443c98c1700e601c410f8133065d0c3e058831316950a6613c8299061e004c5c88ea517490c3e00c801306130c345c7429981160c241878b6d00262e441e48b2116ba00c41ed854f05323cfc2b68a3917450c3e184808b061e018c590801316a618341ed854f053316ec25b868d05310c4e0098b41061f09e4186c3ff078e11143068563073a31e40de43099696004c7e98b408473399411c407b8802011c22f845b00f50c1609982fd87fa0c220fccfa5151e0eec0fc42fb89223bf211cc3ff04720f2c22242479fa6018a11cc60d0ac60ffc71481bd002a08e41238c790bfe0fc44c840b184f22c0417d85e305fa2cfc009803116fa3c243ca8793193a305c038813301620ff41828b611b422d44184ca2f1c490c1660b80b100262df45588f8c816300c4039821f00e204cc5c18dcb1de22d845a880b116de0d241768b8481630c941f880b085ff047c10b8a1685fb004c5be8e2700262df45c185111e121e4c3c5822f04010bee5c382f780263f4c5be42f58476203c023840703c318342b181e10bfd0bce1fe83cb088a3e320e7c22f039d0ad615a8e2485df087c05c42ed8c1e007216dc6930a86379c16d877d07b23d9216dc4c71bcd0b5e1ad835d1a2d0b567558d9c857f004c5c54299930a0a0635482e70d4507ce24684850cd2117414082411a460ac4103801103e506fe06c81be83ff0a540ff429380262e42068c12501a1099622580cc837f04a40df425d8cba0eda125c407008e158c40783b90bfe0dac7a94223962204dc587417580262d02068cc431b8203440ba420980262e3a100c3cb039d07e60178d8883ef004c5f941cf946a3eec40741b1825232c20d0c60103ee316a0c8c2131f0506161e585631a0616440fa85390525060613c854d0ed60f44059c65d0cb2164201bc721003b007401b8b9480fb00940d04037803a00dc03e8acd07f209e40098b8d0956)))) (q (q (ReplayFast.packedGroup 6 0x2c7c15c8b28816f2c1c08b8afe80fb0fe408781fb087a056a027c27905e5007e0d282e31d91002e00f800b001e013c18080b4809f007c005800f009e01f4009811f171e004c05b8b8c823f003c005801f009e01f408f8ba11fa601445d2411f9fa605ac5d180b78a8602da03ec07d06ea018a03ecef9078635047318bdd17b6076c207404f801e013c0098ef9171d013e713801f809e003c03e838f1df2007a03ec04f001e01f401883c31df202d45d08f6916d501f6027800f00fa02d61c782ec80fb004c027800b001e0f0c0a780b50016003c1e182790a56047c1e58ba30a2e01f44bc8a59206a0a5a0a7c3c30bc63be41048ba10a560f2c3588517028e29747348b5b0d963d82027c04f0016053c0ac415b989e30aa0acc1d902e9053e027800b001e09e40ac8f1515aa053a0acc2090c1e0fe401283c30335053e087852503f6389422d83cb06d604cc4ca87010cd230f208fc56307fe18341e58185088a0b143328fb30379002e007800b04f2047c0a781591cc6004c00c802507862e3464f8543171d0566009823b06fe2e2c023860d0ac6092c60885ff03fa3f3a0a7c14f0026006417a8b8f05ea30141568ebc829f004c203823b1716011c0f0880e823f004c00585e3001e0f0c7e98b41016b2adc55981a88127116c286400b8016013c0078279016a047c0a78013004a0f0c30780931572018c3ef87950eee0e4c1ca84230a7205641c7801c82b310141178f41206e086411e801b002e00442ec80810eca390c70540938c1e024a0a7c00b001e013c05a8377023f004c1e18b8f023e2dac28f87df0f261e2c0238e250796073c5d0411f802635045c740b5973a183c0098b8b0127011c1c78e250039002e0058ad7001e09e45a58b9f00262e4456d8add02b22e8c28e8e6902660bf47c68b5d1e262db2005c00f0016004c5a082bf00262adc559802502f5002e027800f078609e40a7800b0116024c0aa8b488127003c0278279029e002c04583c3023e003c0278279029e002c04583c302aa0f0c5b58fa50d020c145ad400b871e09e4179800b003f0bb45a4400b82f200c4035802507860e0c2078f1b1d4e2b6400f8f070f2a1e4c21282c1182e072406d807300160d5c05a822101921c4c630809303662b2a0a7c3c3173a053c04581558c1e3f620a7c38f0c1e00745628f8c823f0f2c28e827a809f3be4007c04f001e2c02027c04f001e047c69880131651047e007804f19262c1a082caf900cb047c586400f809e003c03282f680f312a402e406584f234c418682be801f013c13c800f00f20192052c4011ffa3d0408282c680f32e045c380a516c205ac5c2813f00f22df2052c377170e2e140438ab102b614ac5c180a516a212740a783bb07822df474b8809146a087c2a9844b0d62145c2f9414f82b62e0c24e806d170e053c5be83850a2e3e420a7c15b1706021c5c381551d2e0f2c1be8669176a1ac451e4065801e013c13c8064821f1494519407184fa0982032cb81167e2e1c032801316fa01c403c8b8480e32d840098b7d0062167c79f8b830796149422d81fb1472133c09985530d5a01c470e85ec80cb004c5be8b3f00ca2ac43078261003901e63078f15003901965c2801316fa2ac41308b83170e01940d38b6e80cb2ac41bd8217033e2d447788c170505003e0278279001e0194698872103ee043c5c583c1173e04fc5cd8ff50b3e369456287931e7a2d5c1178078821f004c5fa816b1fee2f2a032c00f009e019413c8401198a096474f83c9146a3bd422c854f19e1019613c8065198a100402383c9146a06840a7810f08be060412d8d3a834335046e78c0317b20144600414f8406043e307810e80cb2e7c0b58d4116cd003e027827900ca053c15f81750342004c5c8859f00262ae401883f507420f4421c85390a9e30ac1cd800f0022370c0e583b4829f013c032814f1b0e2d120a7c279029e361c03f8b9f0116167c01883fd1b0e2b144d1800d204a38ec0258017078e28e422d827508820c9c1ed86150a7215b42b781cb0912377c3cf822483b33c545a4414f9b0e268c6f88b9c80cb013c0328d31057d0196027814f192601920e5c6850cf2170c66e8d970fad01960e585bb168a2e7c5cd80311e7e2d9c28b814700ca2d5a0e5cb75173e2e6c0d3c517032b162420841918cbe09720c0c54d078e3614222870c82a7148c28b8b68829f1c846498b9c80a3076c757404f809e014413940b182320cba051cc1701450146058804f029e2014028414f8162013c0288d41161a3a9408fcb0b02d62bf2028c27900a20c3458640e996162c2457d8693022e0cb2051c13d03d20bea03dc11b0445019608f837b042e0b8c0a7833f0c921a8c2dc82d480a32be413c805103022c2c2cf805b1612019457d904500fe2bf2032c05115f20604585859f00b62c242f1806515fa28ec3c98c1713460bf40178dcc80cb0604585859f00b6337c584405b80d60b0c4eb80050f263cfc60b8afd1b1601cc57d821f05fd01460288aff15fa3a9402ac355161501460288f2b15fe2bec3498117065a181458440538b5e409a028cea51615013e05880a300aa077c13c805b088203a41e38d5f005a0e7c2b98539146a117c6e78cc5009e095c0ca807b1fe601442b6826f0a3a0642027c44101d20f1c7528a350896373c032804f16d501462b98233046e) (q (ReplayFast.packedGroup 6 0x2ae2017c45d02c23cca009c0130016011c00c802f00a60a4a009c00b008e00bc00980539c5e0bb2009c05500a6004c15f80b714761e4c0518b8d095e015451d8793182e00d43ce87350f361e3c3ca87b5001602dc28f804d00b201c408c805a80b3011c02c8f6e80b70dc4195869102b5014e0059009008e0fe410c8055002616ec568802f1572183c6e88f4f00a600742a5854700e21a5431380b108ae17145a9405982660bbc03a4047808e002c8048208808f0154023800b00b200ec02d8519001608140c58f0b1681016e005820500aa011c00590191e7d011e023800b002640245c64059808e00bc5c1802f00b62d8428c800b00762cfc04d813d1d462e1c2cf84111e7e1e4c0028c1701463d1403a8b8116a2087c2f28b6f005e002c04d8ea3032a2e1a027c0a51fda070c02c404780b6004c005803b008e08147178063057e2d040278b71016a1e4c6d08c1716a63dfc091800e816b002c7178eaf00c5013e0058e2f06aa018a020c41d00520102023c04700b6002c2d583d70c1a100c2518525197637140cb85650abe1aec3608c8301d607ca023c00b008e38bc1494047801638bc009859f009e016c017806316fa150c2928eaf0f2a327402385c2809f013c02d806300e2026c1498543042a148c7c1409b805e07c202dc00b0112016a032c2150b95016e695800a808302241bd81b7025203640ae80b5176100be02d802f0016033422f809b00820f4c0c8827900ca029410340658016016c04d802f04f200ac05281cc80b7002c017805b013600ec0328063057e004c5a08e7b016f41140098b52816b00541c440a5842e0b7c283409b80ca016c13c802f00320c3403182bf00e20d54104407180262dc2032c02f01aa002a02dccc1001500be0058cc1001600ec02882bf001637cc0178055801601446968062805f00bc0288292805f014401780130a3e10443c9817501462e32017c05100262d04822851f08221e4c60b8795193a004c0bc85ab001600ac5c78ab916a60d245b88055043e08ac116807500e604cc017809a80ab004c1718217157205e42d5800b005640941064051801601041028f7f0015013e717800a808f1a14142400f802a00bc6e68cbe8017016c02a804f0016003c1c1804700a24044584806515f23f4c57e8b09027a146408b84110f26305c03a821f0bc9019657e851900c9014602380550016003c1c1827900a22bf45838b0903aa12440328af900d6056457d81f9022d01960378105100e053a028c01915fa2c1c5868b0902f62c2400c8b0d00a22bf2023c0550016003c0238e651e2a043c356852508b60e0c57e8b0b161a04142cf8eaf07fa1e6c3c987e718da01942f6404780aa013c005800f04f22c1c0238071077601ee3e5804b001a00541fe8445202e048c1708c87045101c602383bb144a2bf457d904515f1011e7d7901b160e011c05b8afa808f006422d83fd008e28940cc83b880ab015402dc00b04e50156027800b00aa2a0c0724055809e002c007827900aa3f4c1c1903100b601c457d8b0d16162c24036849d0a2e3b0a02dd0311f5d01567e98d41009e002c13c8055160e2c341798af916162c242cf805a80ab003c13c82f30169013e009800b1606013c03d82790471013e009800b1606002c57f800f0016013c02a807b02262bf40528b0d16162c242cf8f310f2a327409540a58952029410c808b15f22c345848153027a1ac475780e70f3604443c78c43017a03044b6411380f6015409280971db63674362810e81cf3abc67581208163044c0a4407b8026002c0b9801300162c0c02780e700aa002c007838300f602c408bcafb15fa2c345848b0b00da127428c8ec28163003c005804f00aa039c03d8b0b01623bda03dcf1515fe08640b7808b15f62bf45848af90226127409b851900f6035c4b0895b031e134c185896481cf004c005817300aa013c0058013160601bc052810481630eec07340658aa606b202ac00b160e045c027800b001e09e457f838f00aa00642da83fb0592091c58480b116150156032805515f901960328155161a2bf4584817b95f2028c542415595fa046413985af04320194045815507761f2c17e860f002e083c080895680cb004c03281739fa62c0a032c06500262c0c1179037002e07440e28f4105d20bac10c823d15fa33147fe82b702be05ec1dd860f180e09bc5e682d30a5a05cc2cd417b8a3e08bc20687930f160804584407b811605bc4aa807b16362c5409a8b1282b7064c4d886e682930dc40a44117809e002c63e8b0715fe0ae457d40b795f23e9457e404f801e013c08b80b7016a381c7f183071a9504ae10a8d56822f013c05b837502ed02de08b8c45016d045e0058afe816f003c05b804f001609e408b8071871e0eec0388c4c822f085461b877d0a16172a05bc00b1616002c13c804f04323c5405b85af07f2128c09585270892328421a80e98d2a092205bc0131515013e027800b001e09e45838aff01d202dc08b8af9161201ac288849102b32c2c1c180131d862c0c11c8b0c829f39cc5854117801e002c05b880316162c245818511031502de00980b681d3003c005804f04f22c1c08b80e9160d045e0a783bd022d053e5858693023f08547bb411785e62c0a027c00f071e0bb4622800f071e013c17640b79f122c0a027c00b15f6002c05b8013009e) (ReplayFast.packedGroup 6 0x182015c2170a0d007e00f827900560214294840307a218341894085803e18341e8802b01aa02146988d65016e036405a80eb07be0f94778868d0e061ed466b80a5001502160158f2b003d013e13c83d10c1a3b8469c8fc717d1013622c81848057039c02680c5096e00640378117035a02140a981310d2600ac045831e8057007c01583d30882038407a8ca3009e029a042c04d018a007c04280ad00b60cc44d140ad81b206bc10b8310809b01340628019003e02140378053011600b422080ad022e054c3498119012e12dc354852106e225fc4ac897505ae2f347e540ad812e110401684af04f2405c091900d06c6390c65780ad02c209046ef831b0646078c136404d818a12dc00c801f010a01340158e2f0882025c0708351194602ac6578153022e04dc0a7805b0516193408481110d2600e4140837100ea04cc09d81391a2e0b6415483151316276c3b382c1182e032c0398a610e25031605b80850806068c00f4085810a01bc07380b5016e04f4062816f01ae022c06840d781ce02dc06281ad01b2013428a8491027a007c1c787e901ae063408387b3031e1c7c2618e19057a26d431a8003085a2872062c27900a6006408b80e7003e11040168097018a03ac72c8cf90e06112c3da81851366054c1738123195e02b4061829500461c6c31383bb0a920e7a062c019022e007c1a8815313661ed408340859a62007a03ac3211c7101a603480ea807b371c01e404f82120ce2020c0d301c6377c1208d44807b03840148525087a02147da401f803e09e401e8529188a006406e8055022e01040a9804f016e0fec00581950846100c178860d1b8a065c2af84ff059e1994243404f8032045c0a982150a5203746a5843d1fc60b34342848d07763dda020c0530032045c02a801f04f200f47cf840301ba010409481ff01d616c4179860d00b63a341df8fbc807b015400f8075007a054c69680eb009e02dc00c81170d263f4c02d83bf023d013e0378176807b01d406c80b5003e04a402780eb028a127406d87030e3e08c47f680ff00223f4c01e805a809f0dec02982790112013c0df407580a6006408b801f00ea03ac06280e5016e006408b80c502a61a4c01282790a860854306823900b60efc3ed8c370b3a1dd460b89b70376036a072c0dd1a9614ac21e8cc9059a04cc24680db0776411a062c05301c9020e3fd80b680eb047406e808904ce03c46a38f10803f015400c801e80cf02b472183cf1c8a270a032ca210e061c1429f80c50eee019201ec031077e39e471c401f80ce00f400f80e707f6045c732805b05ba06a406c4067807a007c08b80e702e6149425b802509ce3994306805b036e0efc0e48c951c721dd4062853f0e0a01961c98df5065100f6073801f0a8201bc01e80650c1a39941c180eb00b602dc1fd80d907ae081401c8c570336005c2ce82311fda093c10840658c1a100c2518525087a019c07580e107ae0814246848518ae19a4332845d1a460904041403d80ca025c3068f9f01d6014c1fd802901c20f5c10282cb0886199401e80aa80cb3724075401f8032039c05a80751cb21c0c64e801f022e01940a941a9877e073a090c05b077e30da052ccd3046202940d486c6803f01d40908031070601ac05a811701ce02dc6e584910e061ed43aa859d003e410406c401f993a09e4029801f042635aa090c0e7087a12dc018804d070601bc04580b5022e053c0b980db0a361c1c3e18f3702de03644af89611c8e3d8c2d085a3089609fc317853f12c6325423e8a3700b501d600c807481a314b4122896080eb01d407580b7022e02d407381070f6a26cc0a98383092201ac3aa813d00de03440b781ad1c32085c2df860d138d041e09e87030f8238e4702826500b5034607387b51366041a067cf0b04d2033a03ac06f087a034403a80eb016a039c06c8117024207340e7d0471a5d048609081cd9d46016a090c3bb01c234bc38382050e660ce45218dc7022204840a940d181a203aa0e5c5151cf906de20183bf036d072620183bf02fe06dc37c41759a463e0203ac07502e906f630c8fe6836f26ac1f88e8c836704cc09a900d01b1041e0838152835b045406c4075826a01d2083c21705c6178409183f1054e083c0088217012e178480282e702460b8c1f884b1045a041c686820f055e394a0d4c21705c9069e6eb80da834b150c7f041a18f720e5a0cfc71d13da01da0cdc27703331c0c7304181854606020bdca0102f5004e0138012832b085416d41919cca0bf201bc4e7006d010e14380428317070c6d941858962269204fc119013d060614d903e803f3cdc00f414b880a079a041c2a5029501de60b871d00ee020c07d417b8b5e08646d48db31aa5046e0998cc9023505d608d80b080eb04f403a40d1895203420b9c133026a332406c400b8016074a0adc00b19e505660058af482ab002c5ff415380162dca0a7c00b157505260058b98826f002c55f411780162e5a089c00b17a904160058af281d7002c58240e780162d9206cc00b16a903360058af68183002c5f740bd80162fea05bc00b172502d60058b948163002c5e840a380162ff204dc00b17f101d60058bc280e3002c5f8406380162fb202dc00b171101660058bea80ab002c5bf405380162b02028c00b1685004e2a182151a41002e028800b0076004c0ba4047998a))) (q (q (ReplayFast.packedGroup 6 0x5440998d1706ca024c02d83bf1af1009e0a98691005a039c1b88119004e14840078117005e1cb43b387b3098a123c24b80d9012e00a4075803101b6064c04f80730266030c109821f1a2e0b646d4902d062900a604b802d0d22039c1b88119004e38bc070802900b602ac145831505b2345c0998074805f1e0438e8007005a003c08b872100aa0e0c00f80e709ce12dc0358219009203642578097004203ac018802501b600d40398133043e345c1b28da90126070402d86e91ab2106c3878e56804f001c01680e7096e003c08b872100aa108c013815306561ecc3db8c170e3a1de402480d9012e086401080eb004a036c1c98133077e064402d4021803e38bc01483d70c1e08142ca85d904a20082013c423005a039c290802701d6406c06c831d1c35009e016800f022e039c717805b004e00e406c81ad092e04d426187b3043201da013c02900a609e42578097024600bc7598dc100c2348c0f18f7e800f00b400781170e4201540738539000e016c71780eb004a009c211810d007e1dd40a98c171c36036c06c84af0365009e016800700b638bc075845b01ce148400781171f3e014c13c8027191a0f2c25682e7147206cc0d6856f1ed6069a013c02d001e045c003805b1c5e01bc04584b701ce054c08c869101ce054c1b8845b07fa14e47cf805304f2323471283cb095a00540068a3900ce0c0c2b7813112ea12240ce8190800f14e4016800f022e1c8402a8f9f00a6007c0a48279029e04dc07384e70746152c64685ad004e001c04b82e702a600fc2118425009603ac1df8e3d00ad012e2a380e100520f5c055802102120b343078598807f06841954007807200b400781170e42015407380d9035a04d464a80eb033200a40708497005a003c08b872100aa009c25680e70a420e0c029827900d61ed438f84c3098a378c4fb84230d0a1a44046800705b2054c05581d70d06086c14881f50d7e07b40ba400f805a003c01f805b00aa007c0a48f9f00a609e40738e3107b60f8c1f285391a72153c2dd84b700d63f843eb87dd1dde1e3424b80d920360bac14081530d061ab414f403f80aa11040528f9f00a609e40378e2f08b6268c70b83c70116012c51c839f0ade34e42b684891bbe1e7c35f8226801f00fc075800f092e03640298279005a039c048805b08b6064471283cb0266059c025899500f6036c6ef866902a61c0c24481190f6a0d02048c03f01d600b40078493003e05240a7813701ce139c1df8e6f00af0efc01280310df61c0c3c18057006a306c4df8d59018e088472a403f801e38bc014849701b200bc247801f00a609e401680e7096e282401f806102a61a4c76d8153141200fc74083d7040a00a42dd805304f205d4334818904d6098c3548371042a27e2030c0970246321c0b6400f8706007c0a4859f00d61d4c3d982550e4a1c2c37f802d01ce012406c84af001e03ac06d8133036606440a9805b0676060c0bf400f8706007c0a482550e161c94035859f009203643a987d71412003c09181530d26018203fc0eb1c5e016a024c02d1016039a016c02d0706007c0a48049022e167c035807f092e023e3a987d703490126024807f988a0362024c0491a5a03aa024c02d0062125c0248025003e05240a7813702f2139c25b80a90b4e16940778091011e03240a1807f0eee0e4c21382710eae1bcc06b86f9182e1e040398d59043e0ad402d40d780623b2c75d8056819312dc01684970a520124077808f0122007c0a480a90b4a169c06e8219004a03b40a7813702f2032406b819f0eea0e4c21387570de63b9c75d8a20819312dc0168497009203bc0478091003e052405485a50b4e08642d7818b004a03b40298279029e04dc0bc815d02ae0ac415980f1033e1be43ba8393084e1d5c37980c91b7d03c6029827905620df401280f3001503be06e82190b5e062c0248025006203b40298279070614a407780f10016035c1bd901d02ae0ac4079cee7052207d40c040f18dda03e410f8c1281df037401880ed003e05240a781370a5205e403581330286050406b807f0e3e03f206bc1110372002a054c02d0062125c02485af043200941c1806b04ee1e4438180a90dde07046b18da8815300b41c182770e0600c406b80ef0151035e16c80f31c5502a6047802d004a01ac24b8383003e05243c8872504ee053c09b817901f6050c03fc7030df600c40398ecb00ae0884237404980a614a41dd83bf00b6116c712801700920c240bd4061842a3f42016c05500c23114018827900fe016c00f814901520e142cf80d904ee1c0c1e8805300e6036c10f8133005902a6390811680c3015403080ea81270ff4049402d988a03742948f9f088200b46b2801b091a0e7c800863f059a303417c8cdc81130224625404d8866013204cc52b095210f47038d4b1fc63394183409589223ac200dc44101ba06c410b812903fe006c04c8095015233c4781829101ad0396350828481c7087c72840d783160ac206ac42f1b4d03460c385ac8197025c11782191e8240dc7fe823d056e04040088e428183055409f80c0818b039c08b816b029102b6210815280c7052409f805a800302c4051800100c5029e662840104323d0481b8ffd020600441b18171054202ec05f8a41146a3dd42b88dba814b00b402a4085827a072c72c401f8032007c08b406184f2) (ReplayFast.packedGroup 6 0x360018007005a021c73180c480130a846ff400780060ddc0018019000a000413c80a700060064713800580c6000a000c003064a00140258005000209e40208003035639b400e40058006398c001860d047600042548005000e1dcc63180450299001e001800504f208ec306824d080e00fc00084a9000e00241f286031a6a318c2b2856f0af605340b1802e8013000c03c8000800f000c00084a900ba000c0028007047618341268407000212a41f2860318c631040a68039083e0b4400480f709aa121a004c00307ca08ec25484d11a1d001e3068001003e29e2002c003047618341268001080e12a413c8165004e149466780d503a21fbc35d8047002a37e433386ab05ba090c26c825f1afe001436e86d91499001652786df14e900060018001095e001400c80290012000a002c003018a000c0008e2700090006003800d0c1e00dc000400d80060314003c003000e18343b98c63001a097c283400d8086000a003c003000e183430780c4800f003405a4001800609e4000800710120f2c51a845f003a159c2a68031005d003600180350a5a09e40068e6310120f2c51a845f0ace00c436482b10cd20792018c00304f20a7411b82b6801b00d400682450a5a09e401b803103ca35fc63f81bd1d0e19cc02382ab0c8e3772018c003006e00d413c8665009a318c01886c30d8e011c0b18625013900c64298c630cd200d431084b30cf600f411a84630072000c0188fad009e05ac0244039800619ec13c84071a6a1af42b28038809f000c2bd8d3501890136332852d006e0914140823e801b000c117800d0c1a012e3078041818a000a006c003001a11c40208483146a000401b80c4801b000c122852d1afe07940228c7f0ce6302c00c86a3001a1aa4323864902f901260018a35048a14b404d811302aa04140ac80a30d1a284c5238a6714b601c41b9834b074a113c3a18a6d03ba15f44f04041800611ec2388185006a09e420386650b62011c30186bd0081001e00180070179011e00186270b62157c69a403f80060a84155815f1bf100f6001815f1ed900e60018d151bf100167d680050006026c09f8058806b000c023813f067a0332018c0c1000500be0598e00805b309c001402987f60172013c00302ca10146a640259fee000a010c5b514f5007e6318e06801f039c28a80b48007000c0284005807612dc0bc80048013181c11781691f3e33d476d82eb009d0016002872100a9001611782790012014c08b8019206e3d0410c8149002e04fc02d8e25000a029a004c0eb001e00243bd80138b7603147e98120801f039c0d681190159002661c838f0b760fec004805d091e340407340098b760312003c0b102d6028a002c04d01960bac221800e8007009c00480b50052016c00280e7002601540b9800307ae081407083390079000e0738009000e000c0758025077e325403280da802734c40134005804e001402a8009088e02d2002c0050052016c0108d2d01d60efc00382170026054a002c02900b6008469680eb077e001c2cf8543186e1df43ba850b0f023aa422580050256054a002c021000e009c00480b50946149400f812d06f63f943428ca106860f7c0024029804e002405a80071c5e03ac0fd8133021e1ab4010859f01b61c243f383cb1c2628e2013c003016d00260018009016e34c402a4009803e05240038383001200c42cf8e47004e00242738007000601bc05b80d9087a046c06d8ae7024a332438180d3017e1ddc6d68f37059a374c61b40278006009c05b809901b1009e003859f05760026003801f000601ac0a480b701d6167c6e48089198203640738055093a0e0c3aa87c118d1001e08b8003016e001c073806f20620282003c0090b5e08640038003016e0fe40298279030e009c21e8f9f01d230aa013c003202202da003c003016e12a40038053003e09e403782c7081203541fc860f015d001e0bc8003016e014c00f814904f201bc0038153004e12a401480b50432037c1b886b11b923324092808b0ba6042c4bb402989560fe40688da2804f001c0a98179000602dc0ad8f15016a000c05b81b501d63304067801c800f000c05b8053003e052410e800701b20394097807d0a1e033c05a814701d5001e0018127016d000e016800300b600e41c28007016a009c0108e5d022d000e010802d022e001c05a8027028a000c07380291de201a2016c007001100a638387c30129009e00380b5004e039c28a813d0922008425b806b0a5a1ac404a80850f821f1407587b5193a1f9c3c78029022e167c3468d3719c63f8410287550dc2088431c8c71110d00a60108007004e02d407386b1027a02543e287c90e1600a43c780d9053e02e40a9402981ce038c05a402781b2001c0048007016a1244010806b022e167c79580550706023a004c72105d900161b285028007001424b859f0336095400187251bc5001600280091bd5008600f8148801f33c41058626800f00b40738007001e406c06c8e1b1a5e01fa007c02d001e045c3908055003e052407387070e661c0c38f87b50a420e0c0a78137203603640d68497026a130c4fb8277038e063c2628427084a1694309828e800f00b4073852102a6046434880270e061c1438387b50ed21ccc262848f092e036404b8153005a039c00384b7001e045c3908055003e086401080eb013e)) (q (ReplayFast.packedGroup 3 0x16c00a800104f200ec0758c3b19a600842a980170022070c040805f001205c479480bb001e26a430d83bb00aa1104502400f80060034002840719a6000411d8021002e005405a80d9093a001c08b803b01d61e0c3c387770f86004c79c8055001e34c405b4015800600ec075800d00b600cc003811700a609e40008025080a001411d80150a4a334c2da80210d761b046c08017038a070c01180550102320c0a583bf186e107c334877f090e1bfc66a4015800602dc01280e7000e045c00080d920821ef439a87b30e3a14840068005092e045400a815306e2063c0998358802b000c00080d90056085c16c8f9b0485) (ReplayFast.packedGroup 2 0xc0038005018a009405a800d00010016306800d002a02d400280018006021c02d800101b212740368007022e014c13c80090086006c0a48c4b02a6002c2cf80b701061a4c3d98cd68013000c01d80eb00aa0efc0038117010e000406c806d008612e40a4400580060034002823b080e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25535 : (runProg 6 (evenMask 217) (s25535,get4 s25535 0) p25535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h18 h38 h39 h56 h64 h70 h74 h85 h88 h104 h108 h116 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1032 88),(R Z5484 u56 56),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u101 Z1997 101),Z7834,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2855⟩,⟨⟨(R Z352 u69 69),Z4276,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5955 u6 6) u70 70),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u108 Z2268 108),(R u121 Z3150 121)⟩,⟨⟨Z647,(R Z4573 u56 56),Z647,Z647⟩,⟨Z1510,(R (R Z6721 u6 6) u70 70),Z1510,Z1510⟩,Z2427,Z3382⟩,⟨⟨Z783,(R (R Z4890 u8 8) u56 56),Z783,Z783⟩,⟨Z1659,(R (R Z6995 u6 6) u70 70),Z1659,Z1659⟩,(R u116 Z2685 116),Z3642⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4004 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1167,Z5605,Z1167,Z1167⟩,Z2112,(R u121 Z2940 121)⟩,⟨⟨(R u74 Z501 74),Z4344,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1381 91),(R (R Z6043 u6 6) u70 70),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u37 Z2296 37),Z3204⟩,⟨⟨Z701,Z4640,Z701,Z701⟩,⟨Z1530,Z6836,Z1530,Z1530⟩,(R u64 Z2451 64),Z3445⟩,⟨⟨Z811,Z5120,Z811,Z811⟩,⟨Z1763,(R (R Z7028 u6 6) u70 70),Z1763,Z1763⟩,(R u37 Z2706 37),Z3708⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1189 85),Z5725,(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u108 (R u74 Z2158 74) 108),(R u121 Z2975 121)⟩,⟨⟨Z560,Z4440,Z560,Z560⟩,⟨(R u27 Z1402 27),(R (R (R Z6072 u6 6) u70 70) u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2350 u38 38),Z3257⟩,⟨⟨Z735,(R Z4696 u56 56),Z735,Z735⟩,⟨Z1548,(R (R Z6892 u6 6) u70 70),Z1548,Z1548⟩,(R u18 Z2559 18),Z3538⟩,⟨⟨Z830,Z5180,Z830,Z830⟩,⟨Z1825,(R Z7362 u104 104),Z1825,Z1825⟩,Z2771,Z3752⟩⟩,⟨⟨⟨Z189,Z4180,Z189,Z189⟩,⟨(R u88 Z1242 88),Z5787,(R u88 Z1242 88),(R u88 Z1242 88)⟩,Z2207,Z3052⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4512,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1476,Z6312,Z1476,Z1476⟩,Z2379,(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨Z763,(R Z4777 u8 8),Z763,Z763⟩,⟨(R u91 Z1590 91),(R (R Z6936 u6 6) u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2623 116),Z3594⟩,⟨⟨(R u27 Z954 27),Z5401,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1890 101),Z7702,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2805,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5503 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R Z2009 u104 104),(R u116 Z2886 116)⟩,⟨⟨(R u88 Z396 88),Z4288,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5994,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2273 108),(R u64 Z3161 64)⟩,⟨⟨(R Z666 u69 69),Z4588,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1514,(R (R Z6726 u6 6) u70 70),Z1514,Z1514⟩,Z2432,Z3388⟩,⟨⟨Z796,(R Z4962 u56 56),Z796,Z796⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z7001 u6 6) u70 70) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u116 Z2689 116),Z3656⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4016 u8 8),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1173 u24 24),(R Z5649 u56 56),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R Z2138 u44 44),Z2946⟩,⟨⟨(R u74 Z508 74),Z4360,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1387 91),(R (R Z6060 u6 6) u70 70),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u101 Z2311 101),(R Z3208 u128 128)⟩,⟨⟨(R u74 Z709 74),Z4656,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1534,Z6850,Z1534,Z1534⟩,(R u108 Z2468 108),Z3463⟩,⟨⟨Z817,Z5139,Z817,Z817⟩,⟨(R Z1787 u39 39),(R Z7060 u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u101 Z2729 101),Z3718⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4112,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1229 88),Z5737,(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u74 Z2162 74),(R u121 Z2979 121)⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z4456 u56 56),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1422 91),(R (R Z6082 u6 6) u70 70),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2355 u38 38),(R Z3262 u128 128)⟩,⟨⟨Z744,(R Z4712 u56 56),Z744,Z744⟩,⟨(R u27 Z1554 27),(R (R Z6898 u6 6) u70 70),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2570 116),Z3564⟩,⟨⟨(R u18 Z887 18),Z5236,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u116 Z1847 116),Z7450,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R Z2778 u38 38),Z3757⟩⟩,⟨⟨⟨Z193,Z4212,Z193,Z193⟩,⟨(R u88 Z1246 88),Z5829,(R u88 Z1246 88),(R u88 Z1246 88)⟩,(R u108 Z2254 108),(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u108 Z610 108),Z4528,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u85 Z1487 85),(R Z6538 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2388,Z3317⟩,⟨⟨Z768,(R Z4806 u8 8),Z768,Z768⟩,⟨(R u91 Z1597 91),(R (R Z6941 u6 6) u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2639,Z3599⟩,⟨⟨(R u91 Z973 91),Z5433,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1895 101),Z7756,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2821,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3930,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5568 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z424 1),Z4304,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u74 Z1345 74),(R (R Z6029 u6 6) u70 70),(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R u37 Z2278 37),(R u64 Z3174 64)⟩,⟨⟨Z671,Z4604,Z671,Z671⟩,⟨Z1518,Z6733,Z1518,Z1518⟩,Z2437,Z3410⟩,⟨⟨(R Z802 u8 8),Z5080,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1726,(R (R Z7007 u6 6) u70 70),Z1726,Z1726⟩,(R u116 Z2694 116),Z3670⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4036 u8 8) u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u85 Z1178 85) 88),(R Z5689 u56 56),(R u88 (R u85 Z1178 85) 88),(R u88 (R u85 Z1178 85) 88)⟩,(R u108 Z2145 108),(R u57 Z2950 57)⟩,⟨⟨Z512,Z4396,Z512,Z512⟩,⟨(R u91 Z1393 91),(R (R Z6064 u6 6) u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u101 Z2320 101),(R u64 Z3219 64)⟩,⟨⟨(R Z721 u70 70),Z4664,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1539,Z6869,Z1539,Z1539⟩,(R u57 Z2499 57),Z3471⟩,⟨⟨Z821,Z5150,Z821,Z821⟩,⟨Z1812,Z7079,Z1812,Z1812⟩,(R u101 Z2738 101),Z3724⟩⟩,⟨⟨⟨Z156,Z4140,Z156,Z156⟩,⟨(R u88 Z1234 88),(R Z5749 u56 56),(R u88 Z1234 88),(R u88 Z1234 88)⟩,(R Z2193 u44 44),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 Z593 74),Z4472,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1426 91),(R (R Z6090 u6 6) u70 70),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2370,(R u64 Z3268 64)⟩,⟨⟨Z753,Z4728,Z753,Z753⟩,⟨(R u27 Z1564 27),(R (R Z6922 u6 6) u70 70),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2592 u82 82),Z3574⟩,⟨⟨(R u18 Z898 18),(R Z5294 u56 56),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z7463 u104 104),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z2794,Z3789⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z4232,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u88 Z1250 88),(R Z5848 u56 56),(R u88 Z1250 88),(R u88 Z1250 88)⟩,(R u108 Z2259 108),Z3129⟩,⟨⟨Z621,Z4544,Z621,Z621⟩,⟨Z1501,(R Z6570 u104 104),Z1501,Z1501⟩,Z2401,Z3331⟩,⟨⟨Z773,(R Z4831 u8 8),Z773,Z773⟩,⟨(R u64 Z1622 64),(R (R Z6983 u6 6) u70 70),(R u64 Z1622 64),(R u64 Z1622 64)⟩,(R u116 Z2676 116),Z3615⟩,⟨⟨(R u91 Z982 91),Z5447,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1901 101),(R Z7774 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2830 u39 39) u56 56),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3988 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u85 Z1125 85) 88),Z5595,(R u88 (R u85 Z1125 85) 88),(R u88 (R u85 Z1125 85) 88)⟩,(R u57 Z2076 57),(R u121 Z2933 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4328,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1377 27),(R (R Z6038 u6 6) u70 70),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u37 Z2287 37),Z3194⟩,⟨⟨Z687,Z4620,Z687,Z687⟩,⟨Z1526,Z6787,Z1526,Z1526⟩,Z2444,Z3437⟩,⟨⟨Z807,(R Z5098 u56 56),Z807,Z807⟩,⟨Z1759,(R (R (R Z7014 u6 6) u70 70) u104 104),Z1759,Z1759⟩,(R u116 Z2698 116),Z3692⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4052,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1183 88),Z5710,(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u108 Z2154 108),(R u57 Z2954 57)⟩,⟨⟨(R u27 Z531 27),Z4416,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1398 27),(R (R Z6068 u6 6) u70 70),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2335,Z3231⟩,⟨⟨Z729,(R Z4680 u56 56),Z729,Z729⟩,⟨Z1544,(R (R Z6885 u6 6) u70 70),Z1544,Z1544⟩,Z2541,Z3496⟩,⟨⟨Z826,Z5172,Z826,Z826⟩,⟨Z1817,Z7304,Z1817,Z1817⟩,(R u101 (R u85 Z2746 85) 101),Z3746⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4160,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1238 88),(R Z5770 u56 56),(R u88 Z1238 88),(R u88 Z1238 88)⟩,(R u108 Z2198 108),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u74 Z602 74),Z4492,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1447,(R (R Z6094 u6 6) u70 70),Z1447,Z1447⟩,Z2375,(R u64 Z3276 64)⟩,⟨⟨Z758,(R Z4766 u8 8),Z758,Z758⟩,⟨(R u27 Z1571 27),(R (R Z6927 u6 6) u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2616 u52 52),Z3579⟩,⟨⟨(R u18 Z908 18),Z5366,(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R u37 Z1885 37),Z7476,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2801,Z3811⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4252,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1254,(R Z5871 u56 56),Z1254,Z1254⟩,(R u108 Z2263 108),(R u121 Z3138 121)⟩,⟨⟨Z640,Z4560,Z640,Z640⟩,⟨Z1506,(R (R Z6713 u6 6) u70 70),Z1506,Z1506⟩,(R Z2407 u39 39),Z3351⟩,⟨⟨Z777,(R Z4861 u8 8),Z777,Z777⟩,⟨(R u88 Z1643 88),(R (R Z6989 u6 6) u70 70),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u116 Z2680 116),Z3635⟩,⟨⟨(R u18 Z1003 18),Z5462,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1939 101),(R Z7806 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2841,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 (R u88 Z1033 88) 116),Z5488,(R u116 (R u88 Z1033 88) 116),(R u116 (R u88 Z1033 88) 116)⟩,⟨(R u101 Z1998 101),Z7840,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2856⟩,⟨⟨Z384,Z4280,Z384,Z384⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5956 u6 6) u70 70),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2269 108),Z3155⟩,⟨⟨Z656,(R Z4576 u56 56),Z656,Z656⟩,⟨Z1511,(R (R Z6722 u6 6) u70 70),Z1511,Z1511⟩,Z2429,Z3384⟩,⟨⟨Z784,(R (R Z4898 u8 8) u56 56),Z784,Z784⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6996 u6 6) u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u116 Z2686 116),Z3644⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4008 u8 8),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1168,Z5607,Z1168,Z1168⟩,Z2117,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z504 74),Z4348,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1382 91),(R (R Z6044 u6 6) u70 70),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u101 Z2304 101),(R Z3205 u128 128)⟩,⟨⟨(R u74 Z703 74),Z4644,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1531,Z6839,Z1531,Z1531⟩,(R u64 Z2455 64),Z3446⟩,⟨⟨Z813,(R Z5123 u56 56),Z813,Z813⟩,⟨Z1765,(R (R Z7029 u6 6) u70 70),Z1765,Z1765⟩,(R u37 Z2708 37),Z3713⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4096,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1190 85),Z5732,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u108 (R u74 Z2159 74) 108),(R u121 Z2976 121)⟩,⟨⟨Z565,Z4444,Z565,Z565⟩,⟨(R u27 Z1403 27),(R (R Z6078 u6 6) u70 70),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2351 u38 38),(R Z3258 u128 128)⟩,⟨⟨Z738,Z4700,Z738,Z738⟩,⟨Z1550,(R (R (R Z6893 u6 6) u70 70) u104 104),Z1550,Z1550⟩,(R u18 Z2560 18),Z3539⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5181,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1831,(R Z7372 u104 104),Z1831,Z1831⟩,(R (R Z2774 u38 38) u56 56),Z3754⟩⟩,⟨⟨⟨Z190,Z4184,Z190,Z190⟩,⟨(R u88 Z1243 88),(R Z5798 u56 56),(R u88 Z1243 88),(R u88 Z1243 88)⟩,Z2222,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4516,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u85 Z1481 85),(R Z6318 u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2380,(R u64 Z3287 64)⟩,⟨⟨Z764,(R Z4781 u8 8),Z764,Z764⟩,⟨(R u91 Z1591 91),(R (R Z6937 u6 6) u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2626 116),Z3595⟩,⟨⟨(R u91 Z964 91),(R Z5414 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1891 101),Z7735,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2806,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5505 u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R (R (R Z2032 u38 38) u39 39) u56 56),(R u88 Z2889 88)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4292,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1307,Z5996,Z1307,Z1307⟩,(R u108 Z2274 108),Z3168⟩,⟨⟨(R Z668 u69 69),Z4592,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1515,(R (R Z6728 u6 6) u70 70),Z1515,Z1515⟩,Z2433,Z3390⟩,⟨⟨(R Z798 u8 8),Z5010,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7003 u6 6) u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u116 Z2690 116),Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4024 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u85 Z1175 85) 88),Z5656,(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,(R (R Z2140 u10 10) u44 44),(R u57 Z2947 57)⟩,⟨⟨(R u74 Z509 74),Z4364,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1388 91),(R (R Z6061 u6 6) u70 70),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u101 Z2313 101),(R Z3210 u128 128)⟩,⟨⟨(R u74 Z710 74),(R Z4657 u56 56),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1536,Z6851,Z1536,Z1536⟩,(R u108 Z2474 108),Z3465⟩,⟨⟨Z818,Z5140,Z818,Z818⟩,⟨(R Z1788 u39 39),Z7071,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u101 Z2732 101),Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1231 88),Z5741,(R u88 Z1231 88),(R u88 Z1231 88)⟩,Z2170,(R u121 Z2980 121)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4460,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1423 91),(R (R Z6083 u6 6) u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2367,Z3263⟩,⟨⟨Z747,(R Z4716 u56 56),Z747,Z747⟩,⟨(R u27 Z1558 27),(R (R Z6899 u6 6) u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u116 Z2578 116),Z3569⟩,⟨⟨(R u18 Z892 18),Z5261,(R u18 Z892 18),(R u18 Z892 18)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z7455,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R (R Z2779 u38 38) u56 56),Z3763⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4220,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u88 Z1247 88),(R Z5843 u56 56),(R u88 Z1247 88),(R u88 Z1247 88)⟩,(R u108 Z2255 108),Z3105⟩,⟨⟨(R u108 Z611 108),Z4532,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u85 Z1493 85),(R Z6540 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2389,Z3319⟩,⟨⟨Z770,(R (R Z4809 u8 8) u56 56),Z770,Z770⟩,⟨(R u91 Z1598 91),(R (R Z6943 u6 6) u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2646,Z3603⟩,⟨⟨(R u91 Z977 91),Z5436,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1896 101),(R Z7770 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2824,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3976 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z5570,Z1095,Z1095⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),(R u57 Z2929 57)⟩,⟨⟨(R Z429 u10 10),Z4308,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u74 Z1349 74),(R (R Z6030 u6 6) u70 70),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u37 Z2281 37),Z3178⟩,⟨⟨Z674,(R Z4608 u56 56),Z674,Z674⟩,⟨Z1520,Z6743,Z1520,Z1520⟩,(R u64 Z2438 64),Z3432⟩,⟨⟨(R Z803 u8 8),Z5085,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1734 u38 38),(R (R (R Z7010 u6 6) u70 70) u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u116 Z2695 116),Z3689⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4040 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1180 88),(R Z5704 u56 56),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u108 (R u74 Z2147 74) 108),(R u57 Z2951 57)⟩,⟨⟨(R u27 Z515 27),Z4400,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1394,(R (R Z6065 u6 6) u70 70),Z1394,Z1394⟩,(R u101 Z2322 101),(R u64 Z3220 64)⟩,⟨⟨Z724,Z4668,Z724,Z724⟩,⟨Z1540,Z6871,Z1540,Z1540⟩,(R u121 Z2516 121),Z3472⟩,⟨⟨Z822,Z5158,Z822,Z822⟩,⟨Z1813,Z7118,Z1813,Z1813⟩,(R u101 Z2740 101),Z3742⟩⟩,⟨⟨⟨Z161,Z4144,Z161,Z161⟩,⟨(R u88 Z1235 88),Z5751,(R u88 Z1235 88),(R u88 Z1235 88)⟩,(R Z2194 u44 44),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4476,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1427 91),(R (R Z6091 u6 6) u70 70),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2371,(R u64 Z3270 64)⟩,⟨⟨Z754,Z4732,Z754,Z754⟩,⟨(R u27 Z1565 27),(R (R Z6923 u6 6) u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2594,Z3575⟩,⟨⟨(R u18 Z901 18),Z5297,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u108 Z1859 108),(R Z7465 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2796,Z3791⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),(R Z4240 u56 56),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u88 Z1251 88),(R Z5849 u56 56),(R u88 Z1251 88),(R u88 Z1251 88)⟩,(R u108 Z2260 108),(R u121 Z3132 121)⟩,⟨⟨Z630,Z4548,Z630,Z630⟩,⟨Z1503,(R Z6621 u104 104),Z1503,Z1503⟩,(R Z2403 u39 39),Z3337⟩,⟨⟨Z774,(R (R Z4855 u8 8) u56 56),Z774,Z774⟩,⟨(R u64 Z1625 64),(R (R (R Z6984 u6 6) u70 70) u104 104),(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R u116 Z2677 116),Z3620⟩,⟨⟨Z985,Z5451,Z985,Z985⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7784,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R (R Z2831 u39 39) u56 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3992 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1130 85),Z5598,(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u57 Z2080 57),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z443 65),Z4332,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1378 91),(R (R Z6040 u6 6) u70 70),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u37 Z2290 37),Z3201⟩,⟨⟨(R Z694 u10 10),Z4624,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1527,Z6788,Z1527,Z1527⟩,(R u64 Z2445 64),Z3439⟩,⟨⟨Z808,Z5099,Z808,Z808⟩,⟨Z1760,(R (R Z7022 u6 6) u70 70),Z1760,Z1760⟩,(R u116 Z2699 116),Z3694⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4064,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1184 88),Z5714,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u108 Z2155 108),(R u57 Z2955 57)⟩,⟨⟨(R u91 Z544 91),Z4428,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),(R (R (R Z6069 u6 6) u70 70) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2342,Z3251⟩,⟨⟨Z732,Z4684,Z732,Z732⟩,⟨Z1545,(R (R Z6886 u6 6) u70 70),Z1545,Z1545⟩,(R u18 Z2548 18),Z3508⟩,⟨⟨Z827,(R Z5174 u56 56),Z827,Z827⟩,⟨Z1818,Z7343,Z1818,Z1818⟩,Z2753,Z3747⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4164,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1239 88),Z5772,(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u108 Z2201 108),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 Z603 74),(R Z4500 u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1469 u21 21),(R (R Z6095 u6 6) u70 70),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2376,(R u64 Z3277 64)⟩,⟨⟨Z759,(R Z4769 u8 8),Z759,Z759⟩,⟨(R u91 Z1580 91),(R (R Z6929 u6 6) u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2618 u52 52),Z3589⟩,⟨⟨Z936,Z5371,Z936,Z936⟩,⟨(R u37 Z1886 37),Z7480,(R u37 Z1886 37),(R u37 Z1886 37)⟩,Z2802,Z3813⟩⟩,⟨⟨⟨(R Z348 u69 69),Z4256,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5879 u6 6) u70 70),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2265 108),(R u121 Z3142 121)⟩,⟨⟨Z642,Z4564,Z642,Z642⟩,⟨Z1507,(R (R Z6715 u6 6) u70 70),Z1507,Z1507⟩,Z2414,Z3352⟩,⟨⟨Z778,(R (R Z4864 u8 8) u56 56),Z778,Z778⟩,⟨(R u88 Z1646 88),(R (R Z6990 u6 6) u70 70),(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R u116 Z2681 116),Z3637⟩,⟨⟨(R (R Z1014 u24 24) u52 52),Z5463,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R (R Z1957 u70 70) u104 104),(R Z7809 u104 104),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,Z2850,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3867,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 (R u88 Z1034 88) 116),(R Z5490 u56 56),(R u116 (R u88 Z1034 88) 116),(R u116 (R u88 Z1034 88) 116)⟩,(R u101 Z1999 101),Z2857⟩,⟨⟨(R u88 Z385 88),Z4284,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5990,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2271 108),Z3158⟩,⟨⟨Z660,Z4580,Z660,Z660⟩,⟨Z1512,(R (R (R Z6723 u6 6) u70 70) u104 104),Z1512,Z1512⟩,Z2430,Z3385⟩,⟨⟨Z789,(R (R Z4899 u8 8) u56 56),Z789,Z789⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6998 u6 6) u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u116 Z2687 116),Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4009 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1169 u21 21) u24 24),(R Z5634 u56 56),(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,Z2122,(R u121 Z2942 121)⟩,⟨⟨(R u74 Z506 74),(R Z4353 u56 56),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1383 91),(R (R Z6057 u6 6) u70 70),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u101 Z2307 101),(R Z3206 u128 128)⟩,⟨⟨(R u74 Z704 74),Z4648,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1532,Z6842,Z1532,Z1532⟩,(R u108 Z2462 108),Z3449⟩,⟨⟨Z814,Z5124,Z814,Z814⟩,⟨Z1773,(R (R Z7034 u6 6) u70 70),Z1773,Z1773⟩,(R u37 Z2712 37),Z3715⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R Z5734 u56 56),Z1193,Z1193⟩,Z2160,(R u121 Z2977 121)⟩,⟨⟨Z570,Z4448,Z570,Z570⟩,⟨(R u27 Z1404 27),(R (R Z6080 u6 6) u70 70),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2353 u38 38),(R Z3259 u128 128)⟩,⟨⟨Z739,Z4704,Z739,Z739⟩,⟨Z1551,(R (R Z6895 u6 6) u70 70),Z1551,Z1551⟩,(R u18 Z2561 18),Z3540⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5189 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7434,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R (R Z2776 u38 38) u56 56),Z3755⟩⟩,⟨⟨⟨Z191,Z4188,Z191,Z191⟩,⟨(R u88 Z1244 88),(R Z5819 u56 56),(R u88 Z1244 88),(R u88 Z1244 88)⟩,(R u108 Z2250 108),(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨Z608,Z4520,Z608,Z608⟩,⟨(R u85 Z1482 85),Z6493,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2381,(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨Z765,(R Z4782 u8 8),Z765,Z765⟩,⟨(R u91 Z1592 91),(R (R (R Z6938 u6 6) u70 70) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2627 116),Z3596⟩,⟨⟨(R u91 Z970 91),Z5418,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1892 101),Z7738,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2817,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3890,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5529,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R (R (R Z2033 u8 8) u38 38) u39 39),(R u116 (R u88 Z2892 88) 116)⟩,⟨⟨Z406,Z4296,Z406,Z406⟩,⟨(R u18 Z1318 18),(R Z5998 u104 104),(R u18 Z1318 18),(R u18 Z1318 18)⟩,(R u108 Z2275 108),(R u64 Z3172 64)⟩,⟨⟨(R Z669 u69 69),Z4596,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1516,(R (R Z6729 u6 6) u70 70),Z1516,Z1516⟩,Z2434,Z3401⟩,⟨⟨(R Z799 u8 8),(R Z5038 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7004 u6 6) u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u116 Z2691 116),Z3663⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4028 u8 8),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u88 (R u85 Z1176 85) 88),(R Z5659 u56 56),(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,(R (R Z2141 u10 10) u44 44),(R u57 Z2948 57)⟩,⟨⟨(R u74 Z510 74),Z4380,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1389 91),(R (R Z6062 u6 6) u70 70),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u101 Z2316 101),Z3211⟩,⟨⟨Z713,(R Z4659 u56 56),Z713,Z713⟩,⟨Z1537,Z6853,Z1537,Z1537⟩,(R (R Z2485 u104 104) u128 128),Z3469⟩,⟨⟨Z819,Z5142,Z819,Z819⟩,⟨(R Z1791 u39 39),Z7072,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u101 Z2734 101),Z3721⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,⟨(R u88 Z1232 88),(R Z5747 u56 56),(R u88 Z1232 88),(R u88 Z1232 88)⟩,Z2181,(R u121 Z2981 121)⟩,⟨⟨(R Z590 u44 44),Z4464,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1424 91),(R (R Z6084 u6 6) u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2368,(R u64 Z3265 64)⟩,⟨⟨Z751,(R Z4720 u56 56),Z751,Z751⟩,⟨(R u27 Z1559 27),(R (R Z6917 u6 6) u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2579 116),Z3570⟩,⟨⟨(R u18 Z894 18),(R Z5264 u56 56),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u108 Z1853 108),Z7458,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2784,Z3784⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4224,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u88 Z1248 88),Z5845,(R u88 Z1248 88),(R u88 Z1248 88)⟩,(R u108 Z2256 108),(R u57 Z3111 57)⟩,⟨⟨Z618,Z4536,Z618,Z618⟩,⟨Z1496,Z6552,Z1496,Z1496⟩,Z2392,Z3321⟩,⟨⟨Z771,(R Z4812 u8 8),Z771,Z771⟩,⟨Z1606,(R (R Z6944 u6 6) u70 70),Z1606,Z1606⟩,(R u116 Z2674 116),Z3613⟩,⟨⟨(R u91 Z979 91),Z5440,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1898 101),(R Z7771 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R Z2827 u39 39) u56 56),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3980 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z1113 18),Z5587,(R u18 Z1113 18),(R u18 Z1113 18)⟩,(R u57 Z2067 57),(R u121 Z2931 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4312,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1352 74),(R (R Z6031 u6 6) u70 70),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u37 Z2284 37),Z3192⟩,⟨⟨Z675,Z4612,Z675,Z675⟩,⟨Z1523,Z6774,Z1523,Z1523⟩,Z2439,Z3433⟩,⟨⟨Z805,Z5092,Z805,Z805⟩,⟨(R Z1735 u38 38),(R (R (R Z7011 u6 6) u70 70) u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u116 Z2696 116),Z3690⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4044 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1181 88),Z5708,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u74 Z2150 74),(R u57 Z2952 57)⟩,⟨⟨(R u27 Z518 27),(R Z4408 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),(R (R Z6066 u6 6) u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2325,(R u64 Z3221 64)⟩,⟨⟨Z726,Z4672,Z726,Z726⟩,⟨Z1542,Z6875,Z1542,Z1542⟩,(R u121 Z2529 121),Z3475⟩,⟨⟨Z823,Z5165,Z823,Z823⟩,⟨Z1814,Z7125,Z1814,Z1814⟩,(R u101 (R u85 Z2742 85) 101),Z3743⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4148,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1236 88),Z5752,(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R Z2195 u44 44),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z596,Z4480,Z596,Z596⟩,⟨(R u91 Z1430 91),(R (R Z6092 u6 6) u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2373,(R u64 Z3271 64)⟩,⟨⟨Z755,(R Z4751 u8 8),Z755,Z755⟩,⟨(R u27 Z1566 27),(R (R (R Z6924 u6 6) u70 70) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2606,Z3577⟩,⟨⟨(R u18 Z903 18),(R Z5309 u56 56),(R u18 Z903 18),(R u18 Z903 18)⟩,⟨(R u116 Z1860 116),(R Z7466 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2797,Z3792⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),Z4244,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u88 Z1252 88),(R Z5869 u56 56),(R u88 Z1252 88),(R u88 Z1252 88)⟩,(R u108 Z2261 108),(R u121 Z3136 121)⟩,⟨⟨Z631,Z4552,Z631,Z631⟩,⟨Z1504,(R Z6623 u104 104),Z1504,Z1504⟩,(R Z2404 u39 39),Z3339⟩,⟨⟨Z775,(R Z4857 u8 8),Z775,Z775⟩,⟨(R Z1627 u24 24),(R (R Z6986 u6 6) u70 70),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u116 Z2678 116),Z3632⟩,⟨⟨Z989,Z5454,Z989,Z989⟩,⟨(R u101 Z1936 101),Z7785,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2837,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3996 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1136 88),Z5601,(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R u57 Z2083 57),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z450 65),Z4336,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),(R (R Z6041 u6 6) u70 70),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u37 Z2291 37),Z3202⟩,⟨⟨(R u74 Z698 74),Z4628,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1528,Z6790,Z1528,Z1528⟩,(R u64 Z2449 64),Z3441⟩,⟨⟨Z809,Z5114,Z809,Z809⟩,⟨Z1761,(R (R Z7024 u6 6) u70 70),Z1761,Z1761⟩,Z2700,Z3696⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4080,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1186 85),Z5716,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u108 (R u74 Z2156 74) 108),(R u121 Z2973 121)⟩,⟨⟨(R u91 Z550 91),Z4432,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1400 27),(R (R (R Z6070 u6 6) u70 70) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2345,Z3252⟩,⟨⟨Z733,Z4688,Z733,Z733⟩,⟨Z1546,(R (R Z6890 u6 6) u70 70),Z1546,Z1546⟩,(R u18 Z2551 18),Z3512⟩,⟨⟨Z828,Z5175,Z828,Z828⟩,⟨Z1819,Z7356,Z1819,Z1819⟩,Z2758,Z3749⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4168,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u88 Z1240 88),Z5773,(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R u108 Z2203 108),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4504,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1470,(R (R Z6096 u6 6) u70 70),Z1470,Z1470⟩,Z2377,(R u64 Z3280 64)⟩,⟨⟨Z760,(R Z4774 u8 8),Z760,Z760⟩,⟨(R u91 Z1585 91),(R (R Z6930 u6 6) u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2619 u52 52),Z3591⟩,⟨⟨(R u27 Z941 27),Z5375,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z7486,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,Z2803,Z3814⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4264,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5953 u6 6) u70 70),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 Z2266 108),(R u121 Z3143 121)⟩,⟨⟨Z643,Z4568,Z643,Z643⟩,⟨Z1508,(R (R Z6716 u6 6) u70 70),Z1508,Z1508⟩,Z2418,Z3353⟩,⟨⟨Z780,(R (R Z4885 u8 8) u56 56),Z780,Z780⟩,⟨(R u88 Z1649 88),(R (R Z6992 u6 6) u70 70),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u116 Z2682 116),Z3639⟩,⟨⟨(R u88 Z1021 88),Z5466,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1995 101),(R Z7810 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2853,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1035 116),Z5492,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u101 Z2000 101),Z2858⟩,⟨⟨(R u88 Z387 88),Z4287,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5993,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2272 108),(R u64 Z3160 64)⟩,⟨⟨(R Z665 u69 69),Z4584,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1513,(R (R Z6725 u6 6) u70 70),Z1513,Z1513⟩,Z2431,Z3386⟩,⟨⟨Z790,(R (R Z4900 u8 8) u56 56),Z790,Z790⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6999 u6 6) u70 70),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u116 Z2688 116),Z3647⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4012 u8 8),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z1170 u21 21) u24 24),(R Z5647 u56 56),(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,Z2134,(R u121 Z2945 121)⟩,⟨⟨(R u74 Z507 74),(R Z4356 u56 56),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1385 91),(R (R Z6058 u6 6) u70 70),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u101 Z2310 101),(R Z3207 u128 128)⟩,⟨⟨Z707,Z4652,Z707,Z707⟩,⟨Z1533,(R Z6848 u104 104),Z1533,Z1533⟩,Z2465,Z3456⟩,⟨⟨Z815,Z5138,Z815,Z815⟩,⟨Z1775,Z7058,Z1775,Z1775⟩,(R u37 Z2714 37),Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4108 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1194,Z5736,Z1194,Z1194⟩,(R u74 Z2161 74),(R u121 Z2978 121)⟩,⟨⟨Z582,Z4452,Z582,Z582⟩,⟨(R u91 Z1421 91),(R (R Z6081 u6 6) u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2354 u38 38),(R Z3260 u128 128)⟩,⟨⟨Z742,Z4708,Z742,Z742⟩,⟨Z1553,(R (R Z6896 u6 6) u70 70),Z1553,Z1553⟩,(R u116 Z2568 116),Z3563⟩,⟨⟨(R u18 Z884 18),(R Z5218 u56 56),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨(R u108 Z1846 108),Z7448,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R (R Z2777 u38 38) u56 56),Z3756⟩⟩,⟨⟨⟨Z192,Z4192,Z192,Z192⟩,⟨(R u88 Z1245 88),Z5821,(R u88 Z1245 88),(R u88 Z1245 88)⟩,(R u108 Z2252 108),(R u108 Z3094 108)⟩,⟨⟨(R u108 Z609 108),Z4524,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1483,Z6534,Z1483,Z1483⟩,Z2382,(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨Z766,(R Z4783 u8 8),Z766,Z766⟩,⟨(R u91 Z1596 91),(R (R Z6940 u6 6) u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2630 116),Z3598⟩,⟨⟨(R u91 Z971 91),(R Z5427 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1894 101),Z7754,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2819,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3891,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5547 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R u116 (R u88 Z2898 88) 116)⟩,⟨⟨(R u1 Z417 1),(R Z4300 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1330 u10 10),(R Z6000 u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2276,(R u64 Z3173 64)⟩,⟨⟨(R Z670 u69 69),Z4600,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1517,Z6732,Z1517,Z1517⟩,Z2435,Z3403⟩,⟨⟨(R Z801 u8 8),Z5072,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1712,(R (R Z7006 u6 6) u70 70),Z1712,Z1712⟩,(R u116 Z2692 116),Z3665⟩⟩,⟨⟨⟨Z88,(R Z4032 u8 8),Z88,Z88⟩,⟨(R u88 (R u85 Z1177 85) 88),Z5660,(R u88 (R u85 Z1177 85) 88),(R u88 (R u85 Z1177 85) 88)⟩,(R u108 Z2144 108),(R u57 Z2949 57)⟩,⟨⟨(R u74 Z511 74),Z4388,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1392 91),(R (R Z6063 u6 6) u70 70),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u101 Z2317 101),(R u64 Z3215 64)⟩,⟨⟨(R u74 Z716 74),(R Z4660 u56 56),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1538,(R Z6858 u104 104),Z1538,Z1538⟩,(R u57 Z2490 57),Z3470⟩,⟨⟨Z820,Z5147,Z820,Z820⟩,⟨Z1799,(R Z7074 u104 104),Z1799,Z1799⟩,(R u101 (R u85 Z2736 85) 101),Z3722⟩⟩,⟨⟨⟨Z150,Z4124,Z150,Z150⟩,⟨(R u88 Z1233 88),(R Z5748 u56 56),(R u88 Z1233 88),(R u88 Z1233 88)⟩,Z2188,(R u121 Z2982 121)⟩,⟨⟨(R u74 Z592 74),Z4468,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1425 91),(R (R Z6089 u6 6) u70 70),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2369,(R u64 Z3267 64)⟩,⟨⟨Z752,Z4724,Z752,Z752⟩,⟨(R u27 Z1560 27),(R (R Z6921 u6 6) u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 Z2581 116),Z3572⟩,⟨⟨(R u18 Z896 18),Z5265,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u116 Z1854 116),(R Z7462 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2790,Z3786⟩⟩,⟨⟨⟨Z300,Z4228,Z300,Z300⟩,⟨(R u88 Z1249 88),(R Z5847 u56 56),(R u88 Z1249 88),(R u88 Z1249 88)⟩,(R u108 Z2258 108),(R u57 Z3112 57)⟩,⟨⟨Z619,(R Z4540 u56 56),Z619,Z619⟩,⟨Z1500,Z6564,Z1500,Z1500⟩,Z2395,Z3327⟩,⟨⟨Z772,(R Z4816 u8 8),Z772,Z772⟩,⟨(R u64 Z1616 64),(R (R Z6982 u6 6) u70 70),(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u116 Z2675 116),Z3614⟩,⟨⟨(R u91 Z980 91),Z5443,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1899 101),(R Z7773 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R Z2829 u39 39) u56 56),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3984 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u85 Z1123 85) 88),Z5591,(R u88 (R u85 Z1123 85) 88),(R u88 (R u85 Z1123 85) 88)⟩,(R u57 Z2074 57),(R u121 Z2932 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4320,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1355 u82 82),(R (R Z6032 u6 6) u70 70),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u37 Z2285 37),Z3193⟩,⟨⟨Z681,Z4616,Z681,Z681⟩,⟨Z1524,Z6783,Z1524,Z1524⟩,(R u64 Z2443 64),Z3434⟩,⟨⟨Z806,Z5093,Z806,Z806⟩,⟨(R Z1737 u38 38),(R (R (R Z7013 u6 6) u70 70) u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u116 Z2697 116),Z3691⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4048 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1182 88),Z5709,(R u88 Z1182 88),(R u88 Z1182 88)⟩,(R u74 Z2152 74),(R u57 Z2953 57)⟩,⟨⟨(R u27 Z522 27),Z4412,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),(R (R Z6067 u6 6) u70 70),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2329,Z3225⟩,⟨⟨Z728,Z4676,Z728,Z728⟩,⟨Z1543,Z6881,Z1543,Z1543⟩,Z2537,Z3489⟩,⟨⟨Z824,(R Z5168 u56 56),Z824,Z824⟩,⟨Z1815,Z7132,Z1815,Z1815⟩,(R u101 (R u85 Z2745 85) 101),Z3745⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4156,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1237 88),(R Z5757 u56 56),(R u88 Z1237 88),(R u88 Z1237 88)⟩,(R u108 Z2197 108),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u108 Z600 108),Z4488,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1446,(R (R Z6093 u6 6) u70 70),Z1446,Z1446⟩,Z2374,(R u64 Z3274 64)⟩,⟨⟨Z757,(R (R Z4764 u8 8) u56 56),Z757,Z757⟩,⟨(R u27 Z1570 27),(R (R Z6926 u6 6) u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2613,Z3578⟩,⟨⟨(R u18 Z907 18),Z5320,(R u18 Z907 18),(R u18 Z907 18)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7474,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,Z2800,Z3810⟩⟩,⟨⟨⟨(R Z326 u39 39),Z4248,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u88 Z1253 88),(R Z5870 u56 56),(R u88 Z1253 88),(R u88 Z1253 88)⟩,(R u108 Z2262 108),(R u121 Z3137 121)⟩,⟨⟨Z634,Z4556,Z634,Z634⟩,⟨Z1505,(R Z6624 u104 104),Z1505,Z1505⟩,(R Z2406 u39 39),Z3341⟩,⟨⟨Z776,(R Z4858 u8 8),Z776,Z776⟩,⟨(R u88 Z1640 88),(R (R Z6987 u6 6) u70 70),(R u88 Z1640 88),(R u88 Z1640 88)⟩,(R u116 Z2679 116),Z3633⟩,⟨⟨(R u18 Z992 18),Z5457,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 Z1937 101),(R Z7803 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2839,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4000 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1148,(R Z5604 u56 56),Z1148,Z1148⟩,(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨⟨(R u74 Z497 74),Z4340,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1380 91),(R (R Z6042 u6 6) u70 70),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u37 Z2294 37),Z3203⟩,⟨⟨Z700,(R Z4636 u56 56),Z700,Z700⟩,⟨Z1529,Z6830,Z1529,Z1529⟩,Z2450,Z3443⟩,⟨⟨Z810,Z5116,Z810,Z810⟩,⟨Z1762,(R (R Z7025 u6 6) u70 70),Z1762,Z1762⟩,(R u37 Z2703 37),Z3707⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4084,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1187 85),Z5718,(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u108 Z2157 108),(R u121 Z2974 121)⟩,⟨⟨(R u91 Z557 91),Z4436,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),(R (R (R Z6071 u6 6) u70 70) u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2348,Z3253⟩,⟨⟨Z734,Z4692,Z734,Z734⟩,⟨Z1547,(R (R Z6891 u6 6) u70 70),Z1547,Z1547⟩,Z2558,Z3515⟩,⟨⟨Z829,(R Z5179 u56 56),Z829,Z829⟩,⟨Z1822,Z7357,Z1822,Z1822⟩,Z2762,Z3750⟩⟩,⟨⟨⟨Z188,(R Z4176 u56 56),Z188,Z188⟩,⟨(R u88 Z1241 88),(R Z5785 u56 56),(R u88 Z1241 88),(R u88 Z1241 88)⟩,(R u108 Z2205 108),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z605 74),Z4508,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u85 Z1475 85),Z6134,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2378,(R u64 Z3283 64)⟩,⟨⟨Z761,(R Z4775 u8 8),Z761,Z761⟩,⟨(R u91 Z1586 91),(R (R Z6935 u6 6) u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2621 116),Z3593⟩,⟨⟨(R u27 Z945 27),(R Z5399 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1889 101),Z7691,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2804,Z3816⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4272,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5954 u6 6) u70 70),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u108 Z2267 108),(R u121 Z3144 121)⟩,⟨⟨Z644,Z4572,Z644,Z644⟩,⟨Z1509,(R (R Z6720 u6 6) u70 70),Z1509,Z1509⟩,Z2420,Z3359⟩,⟨⟨Z781,(R Z4887 u8 8),Z781,Z781⟩,⟨(R Z1655 u128 128),(R (R (R Z6993 u6 6) u70 70) u104 104),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u116 Z2684 116),Z3641⟩,⟨⟨(R u116 (R u88 Z1022 88) 116),(R Z5469 u56 56),(R u116 (R u88 Z1022 88) 116),(R u116 (R u88 Z1022 88) 116)⟩,⟨(R u101 Z1996 101),(R Z7815 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2854,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25535 ok25535)
