import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s24248 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 107213927677976) (lf 155655) (lf 155655)) (node (lf 134153036562613) (lf 9150593959243499175976) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120868889) (lf 1622086) (lf 8120868889) (lf 8120868889)) (lf 16443547829)) (node (node (lf 1216014783430770703) (lf 13087637616) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 139101174472861) (lf 1144039663100477540) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699612319) (lf 120957285662756) (lf 140202699612319) (lf 140202699612319)) (lf 70927023726687)) (node (node (lf 121508719730843) (lf 139651400097918) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027736546106338197510) (lf 8191246156226359771144) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074083391570215076) (lf 8560289158177139441734) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178761)) (node (node (lf 31338833158153) (lf 7895918118056491204636) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040730831) (lf 8781587004781436207116) (lf 16040730831) (lf 16040730831)) (lf 1135037413930598572) (lf 3342667))) (node (node (node (lf 1335435) (lf 878300893853155356) (lf 1335435) (lf 1335435)) (node (lf 3825639449) (lf 1135012670757371968) (lf 3825639449) (lf 3825639449)) (node (lf 14967070875) (lf 114361826410556) (lf 14967070875) (lf 14967070875)) (lf 8389615675)) (node (node (lf 14161240211) (lf 954870335466537012) (lf 14161240211) (lf 14161240211)) (node (lf 8523341871) (lf 1144037459111051360) (lf 8523341871) (lf 8523341871)) (node (lf 8657838161) (lf 140750642741316) (lf 8657838161) (lf 8657838161)) (lf 1148555359906676926)) (node (node (lf 105014032031887) (lf 1144031966183538774) (lf 105014032031887) (lf 105014032031887)) (node (lf 128106595131529) (lf 7674485122781442850828) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071983720075411622) (lf 9445732885811436437596) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391763)) (node (node (lf 15637881001) (lf 900818891990007836) (lf 15637881001) (lf 15637881001)) (node (lf 14027448521) (lf 127552879132686) (lf 14027448521) (lf 14027448521)) (lf 140203773452495) (lf 3375461))) (node (node (node (lf 4764852231) (lf 1116999920441557020) (lf 4764852231) (lf 4764852231)) (node (lf 16711622809) (lf 1144024268192858158) (lf 16711622809) (lf 16711622809)) (node (lf 12839492372788973043740) (lf 127556637229126) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889492573)) (node (node (lf 1677910025) (lf 1116999922454822970) (lf 1677910025) (lf 1677910025)) (node (lf 1441222253865320508) (lf 8190993954647226564616) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 15369789603) (lf 140752387571806) (lf 15369789603) (lf 15369789603)) (lf 70926889525313)) (node (node (lf 55528088969251) (lf 1135032459752079460) (lf 55528088969251) (lf 55528088969251)) (node (lf 1695939) (lf 130851279847436) (lf 1695939) (lf 1695939)) (lf 136904835915977) (lf 3309867)) (node (node (lf 130304812884109) (lf 9150593952646429409308) (lf 130304812884109) (lf 130304812884109)) (node (lf 5704933445) (lf 8117306060842591354894) (lf 5704933445) (lf 5704933445)) (lf 70926084153425) (lf 3408241))) (node (node (node (lf 13490266249) (lf 1026913083346157608) (lf 13490266249) (lf 13490266249)) (node (lf 33539064504349) (lf 1008922878186094676) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034775) (lf 129757271130206) (lf 53332690034775) (lf 53332690034775)) (lf 141304224719085)) (node (node (lf 10404369013426501148690) (lf 1144019867797536832) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1859779) (lf 108860778528776) (lf 1859779) (lf 1859779)) (node (lf 130307497681093) (lf 8191291225207982391364) (lf 130307497681093) (lf 130307497681093)) (lf 141304224555201)) (node (node (lf 8412526037914533249156) (lf 8264843990133075312664) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15906611405) (lf 8781388846397831544844) (lf 15906611405) (lf 15906611405)) (lf 15906726115) (lf 3440961)) (node (node (lf 1433773) (lf 1035922483570327592) (lf 1433773) (lf 1433773)) (node (lf 122609976631495) (lf 8781641049076476379150) (lf 122609976631495) (lf 122609976631495)) (lf 8121131093) (lf 3539321)))) (node (node (node (node (lf 548899) (lf 963877532842246168) (lf 548899) (lf 548899)) (node (lf 516135) (lf 9150611973642008690728) (lf 516135) (lf 516135)) (node (lf 1794139) (lf 1900648) (lf 1794139) (lf 1794139)) (lf 13872528070710125199416)) (node (node (lf 1171597) (lf 139651064365182) (lf 1171597) (lf 1171597)) (node (lf 139100905906333) (lf 139651399532656) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918371161129118) (lf 130852890460196) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358985967)) (node (node (lf 120958896808090) (lf 1026937276360065108) (lf 120958896808090) (lf 120958896808090)) (node (lf 127008023044231) (lf 8707800026287440527368) (lf 127008023044231) (lf 127008023044231)) (node (lf 13208337187768711561254) (lf 8781695123058330501190) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3178765)) (node (node (lf 10920940896786378440712) (lf 8264898035527627112476) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13893165199) (lf 8781641047976964751372) (lf 13893165199) (lf 13893165199)) (lf 1135037413527748780) (lf 3260753))) (node (node (node (lf 1597603) (lf 109964250284060) (lf 1597603) (lf 1597603)) (node (lf 8120705081) (lf 125357748748388) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 129754989428796) (lf 1810525) (lf 1810525)) (lf 16980599019)) (node (node (lf 5838725143) (lf 1144021519816441908) (lf 5838725143) (lf 5838725143)) (node (lf 12953575583) (lf 9150621013826612281444) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474257) (lf 130855172161606) (lf 141302345474257) (lf 141302345474257)) (lf 70927023841377)) (node (node (lf 122608365592719) (lf 123152819290179) (lf 122608365592719) (lf 122608365592719)) (node (lf 1044945627757707400) (lf 8707502790911056789516) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 57731273498665) (lf 3440927)) (node (node (lf 163834346455074) (lf 864776897878818844) (lf 163834346455074) (lf 163834346455074)) (node (lf 5839167571) (lf 8117261024846317568014) (lf 5839167571) (lf 5839167571)) (lf 1144045712696983726) (lf 3408231))) (node (node (node (lf 13355786375) (lf 94568604327966) (lf 13355786375) (lf 13355786375)) (node (lf 11585104751533025091610) (lf 1144024268595511348) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 139103322218709) (lf 120960238452816) (lf 139103322218709) (lf 139103322218709)) (lf 68726792364093)) (node (node (lf 12349284502) (lf 954870336271843392) (lf 12349284502) (lf 12349284502)) (node (lf 12953559225) (lf 114358336749576) (lf 12953559225) (lf 12953559225)) (node (lf 8634112179769926238370) (lf 130857722298476) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926620958785)) (node (node (lf 125905424130211) (lf 126456924340326) (lf 125905424130211) (lf 125905424130211)) (node (lf 1794243) (lf 90169349013516) (lf 1794243) (lf 1794243)) (lf 136904835899561) (lf 3473717)) (node (node (lf 7449468967) (lf 9150611967044938924060) (lf 7449468967) (lf 7449468967)) (node (lf 121510330785989) (lf 9445579720543152078862) (lf 121510330785989) (lf 121510330785989)) (lf 1007733) (lf 3539313))) (node (node (node (lf 1269899) (lf 1116999921246863400) (lf 1269899) (lf 1269899)) (node (lf 68723839311901) (lf 1008923977697722454) (lf 68723839311901) (lf 68723839311901)) (node (lf 52232909938719) (lf 107762474844186) (lf 52232909938719) (lf 52232909938719)) (lf 141304224653501)) (node (node (lf 6862900449933387776138) (lf 123158725681248) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 178127595151426) (lf 127552476479496) (lf 178127595151426) (lf 178127595151426)) (node (lf 130307766132933) (lf 9445723865418042146884) (lf 130307766132933) (lf 130307766132933)) (lf 9482770506747171569856)) (node (node (lf 3154452519) (lf 963880281621315608) (lf 3154452519) (lf 3154452519)) (node (lf 5436465223) (lf 7674728317161321299980) (lf 5436465223) (lf 5436465223)) (lf 1941613) (lf 3178821)) (node (node (lf 1417385) (lf 1008916278968844328) (lf 1417385) (lf 1417385)) (node (lf 122060220809366) (lf 8781650056275731136526) (lf 122060220809366) (lf 122060220809366)) (lf 8389566517) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 1035935126880305176) (lf 1204357) (lf 1204357)) (node (lf 1515671) (lf 837768498280611892) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 103365099356196) (lf 6376087579) (lf 6376087579)) (lf 140754200461544)) (node (node (lf 1712269) (lf 109964250431534) (lf 1712269) (lf 1712269)) (node (lf 9298010295745849426076) (lf 9150548947436481200212) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332690051153) (lf 127555966140476) (lf 53332690051153) (lf 53332690051153)) (lf 141304358756543)) (node (node (lf 1302559) (lf 1135023667417153620) (lf 1302559) (lf 1302559)) (node (lf 8486466154191170060422) (lf 8560289124092278980616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777063) (lf 8707854109065387671632) (lf 131407277777063) (lf 131407277777063)) (lf 3293453)) (node (node (lf 128104447402149) (lf 9150341751067296202780) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 9445777877827245113356) (lf 1712209) (lf 1712209)) (lf 69826572574767) (lf 3539291))) (node (node (node (lf 11074117765) (lf 1008892087766876188) (lf 11074117765) (lf 11074117765)) (node (lf 12953526453) (lf 1008922876307046484) (lf 12953526453) (lf 12953526453)) (node (lf 68725718605853) (lf 114362363281476) (lf 68725718605853) (lf 68725718605853)) (lf 17114816731)) (node (node (lf 14429659287) (lf 954870335869190202) (lf 14429659287) (lf 14429659287)) (node (lf 17114325179) (lf 76974940848136) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564942032) (lf 122060555403356) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023808577)) (node (node (lf 999903581552459918) (lf 1135030264486920288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 876623) (lf 103363488743436) (lf 876623) (lf 876623)) (lf 66528037642341) (lf 3309861)) (node (node (lf 11611185293) (lf 1117002669220626460) (lf 11611185293) (lf 11611185293)) (node (lf 14430150867) (lf 107761669537806) (lf 14430150867) (lf 14430150867)) (lf 70926084202605) (lf 3178861))) (node (node (node (lf 13355901063) (lf 107213927809064) (lf 13355901063) (lf 13355901063)) (node (lf 137451705696443) (lf 1144024269400817728) (lf 137451705696443) (lf 137451705696443)) (node (lf 139103053717661) (lf 130855843250256) (lf 139103053717661) (lf 139103053717661)) (lf 114852675792889672121417788)) (node (node (lf 32437673615379) (lf 1026926277485690944) (lf 32437673615379) (lf 32437673615379)) (node (lf 1153027620231151800) (lf 140746616209416) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 59930430971973) (lf 7305793462074738245692) (lf 59930430971973) (lf 59930430971973)) (lf 141304359002361)) (node (node (lf 99517145063557) (lf 136348770959472) (lf 99517145063557) (lf 99517145063557)) (node (lf 1925259) (lf 120955675049996) (lf 1925259) (lf 1925259)) (lf 1049465172316979368) (lf 3408183)) (node (node (lf 61027123585039) (lf 1134992876326748188) (lf 61027123585039) (lf 61027123585039)) (node (lf 134155184283858) (lf 8560181040999756775438) (lf 134155184283858) (lf 134155184283858)) (lf 2007251) (lf 3473779))) (node (node (node (lf 17985404941) (lf 107214464712756) (lf 17985404941) (lf 17985404941)) (node (lf 139101174472891) (lf 1035951073020133472) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664121374) (lf 7674728324857902694426) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139104127525053)) (node (node (lf 8043618172539877081226) (lf 126457260564582) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8412670172896167502018) (lf 7231970428395444469768) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108474179749) (lf 8191291226307494019142) (lf 128108474179749) (lf 128108474179749)) (lf 3162371)) (node (node (lf 11745419427) (lf 7896161310237346398232) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 9445615748240659480588) (lf 6375989319) (lf 6375989319)) (lf 1639371844329750628) (lf 3293509)) (node (node (lf 1482805) (lf 1117002670025932840) (lf 1482805) (lf 1482805)) (node (lf 6510272597) (lf 1261594) (lf 6510272597) (lf 6510272597)) (lf 16980582645) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 1144021517937393688) (lf 1204359) (lf 1204359)) (node (lf 104465954029718) (lf 864793394579767354) (lf 104465954029718) (lf 104465954029718)) (node (lf 16846135515) (lf 127554355527716) (lf 16846135515) (lf 16846135515)) (lf 140754200363192)) (node (node (lf 1812127763) (lf 107214061568046) (lf 1812127763) (lf 1812127763)) (node (lf 4362592287) (lf 1035951067114553440) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329681) (lf 122058944790596) (lf 70925010329681) (lf 70925010329681)) (lf 1153061709118554334)) (node (node (lf 52228882882575) (lf 1035945575126450262) (lf 52228882882575) (lf 52228882882575)) (node (lf 110514274869385) (lf 6051171644292049518604) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071984270166999238) (lf 8781650092559614853200) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3244303)) (node (node (lf 15637749925) (lf 954857689472204828) (lf 15637749925) (lf 15637749925)) (node (lf 1513271053890756686) (lf 108861181181966) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 110620845065368920025317422) (lf 3342685))) (node (node (node (lf 1006706695) (lf 1035935127148740636) (lf 1006706695) (lf 1006706695)) (node (lf 12953526425) (lf 1135030262943416416) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 130855037943876) (lf 68725718556701) (lf 68725718556701)) (lf 9372081034554964132026)) (node (node (lf 14429708439) (lf 1035935129162006586) (lf 14429708439) (lf 14429708439)) (node (lf 1581121) (lf 78074452492296) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 140752253354076) (lf 7181492323) (lf 7181492323)) (lf 70926889590897)) (node (node (lf 11208532131) (lf 125353654616164) (lf 11208532131) (lf 11208532131)) (node (lf 1679555) (lf 120955675049996) (lf 1679555) (lf 1679555)) (lf 13282196226605860044900) (lf 3424553)) (node (node (lf 15906218125) (lf 8265105201110486532124) (lf 15906218125) (lf 15906218125)) (node (lf 14430134419) (lf 127552879132686) (lf 14430134419) (lf 14430134419)) (lf 70926084202577) (lf 3342701))) (node (node (node (lf 145137145552902) (lf 109962438205480) (lf 145137145552902) (lf 145137145552902)) (node (lf 1548349) (lf 9150593972437638709312) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811278492) (lf 129757136912476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224768189)) (node (node (lf 10404224882845128286226) (lf 107215269527616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 811075) (lf 8191047997842755108872) (lf 811075) (lf 811075)) (node (lf 59930162274341) (lf 8781541995173441486908) (lf 59930162274341) (lf 59930162274341)) (lf 141304358969537)) (node (node (lf 125906229436549) (lf 1135043458626453624) (lf 125906229436549) (lf 125906229436549)) (node (lf 15906513101) (lf 130851279847436) (lf 15906513101) (lf 15906513101)) (lf 7449976939) (lf 3522875)) (node (node (lf 16040583343) (lf 1008916278297755678) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 8560226076996030562318) (lf 1761367) (lf 1761367)) (lf 137455329886418) (lf 3408249))) (node (node (node (lf 1171471) (lf 116561320181844) (lf 1171471) (lf 1171471)) (node (lf 139100906021021) (lf 1144037464077221984) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025162911) (lf 9445777885523826507802) (lf 123710025162911) (lf 123710025162911)) (lf 9445872513899808129212)) (node (node (lf 51131384569883) (lf 136352864755832) (lf 51131384569883) (lf 51131384569883)) (node (lf 8412670172895966150788) (lf 7674728314962298044424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134705543946405) (lf 9445669823322025230406) (lf 134705543946405) (lf 134705543946405)) (lf 3318163)) (node (node (lf 15503515783) (lf 9150548914451132366872) (lf 15503515783) (lf 15503515783)) (node (lf 6375989263) (lf 8707754992490189996044) (lf 6375989263) (lf 6375989263)) (lf 139104127590605) (lf 3227975)) (node (node (lf 103916265447589) (lf 9150539916047970631720) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510272537) (lf 140747824168986) (lf 6510272537) (lf 6510272537)) (lf 16980549861) (lf 3309953))))) (node (node (node (node (node (lf 286727) (lf 878307490654584856) (lf 286727) (lf 286727)) (node (lf 134152768102564) (lf 9298167911833444024360) (lf 134152768102564) (lf 134152768102564)) (node (lf 8120967193) (lf 1704016) (lf 8120967193) (lf 8120967193)) (lf 16443416757)) (node (node (lf 11745353871) (lf 136350985707640) (lf 11745353871) (lf 11745353871)) (node (lf 103915996946589) (lf 126457259884646) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202699579551) (lf 122056797306916) (lf 140202699579551) (lf 140202699579551)) (lf 70927023726655)) (node (node (lf 121508719730829) (lf 963886881576763476) (lf 121508719730829) (lf 121508719730829)) (node (lf 127008023060679) (lf 8560181037701221892104) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 8707863110767084290118) (lf 1892455) (lf 1892455)) (lf 3211529)) (node (node (lf 57727112224777) (lf 8264852999531353325596) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448463) (lf 8191345237617185357836) (lf 14027448463) (lf 14027448463)) (lf 1067481769849749676) (lf 3178833))) (node (node (node (lf 1597579) (lf 878304192388087836) (lf 1597579) (lf 1597579)) (node (lf 8120639541) (lf 116561655726164) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 120958896275516) (lf 14698569883) (lf 14698569883)) (lf 8523833403)) (node (node (lf 115459056910483) (lf 1026919680415924276) (lf 115459056910483) (lf 115459056910483)) (node (lf 8523341855) (lf 9298276029010826690656) (lf 8523341855) (lf 8523341855)) (node (lf 123710025212113) (lf 120959567364166) (lf 123710025212113) (lf 123710025212113)) (lf 2105473)) (node (node (lf 122606218076303) (lf 1026943869671735392) (lf 122606218076303) (lf 122606218076303)) (node (lf 1044949476249747652) (lf 8117206980551277395980) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1908841) (lf 8781713150650979549278) (lf 1908841) (lf 1908841)) (lf 3490073)) (node (node (lf 15637749897) (lf 900822190524940316) (lf 15637749897) (lf 15637749897)) (node (lf 15101206735) (lf 129751902421006) (lf 15101206735) (lf 15101206735)) (lf 140203773452463) (lf 3391845))) (node (node (node (lf 4765048839) (lf 1135014318951071772) (lf 4765048839) (lf 4765048839)) (node (lf 9150449853405299277976) (lf 9150593962542034059310) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441811996) (lf 129755660517446) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926889492541)) (node (node (lf 3825410057) (lf 1135014320964337722) (lf 3825410057) (lf 3825410057)) (node (lf 1441222253865320504) (lf 84671522357256) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15772475619) (lf 129757942218856) (lf 15772475619) (lf 15772475619)) (lf 70926889394241)) (node (node (lf 55528894308389) (lf 1135032463510175844) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794255) (lf 140746884644876) (lf 1794255) (lf 1794255)) (lf 136904835915945) (lf 3375413)) (node (node (lf 1062952877763625100) (lf 9298167905236374257692) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 51132995625029) (lf 7305757407988951777294) (lf 51132995625029) (lf 51132995625029)) (lf 13577380161132323242088) (lf 3441009))) (node (node (node (lf 7379454317793297612932) (lf 1026927928699289640) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 68723570860085) (lf 116561655234644) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 140753058660456) (lf 69825498701911) (lf 69825498701911)) (lf 141304224719069)) (node (node (lf 102815008792731) (lf 1144021520621748288) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 114358336749576) (lf 1613893) (lf 1613893)) (node (lf 130307497681061) (lf 9445669822222513602628) (lf 130307497681061) (lf 130307497681061)) (lf 141303956119745)) (node (node (lf 8412526040113556504708) (lf 837764098891923480) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14832738445) (lf 7231970430594467725324) (lf 14832738445) (lf 14832738445)) (lf 16846266603) (lf 3473729)) (node (node (lf 12953444521) (lf 8264952085320225423400) (lf 12953444521) (lf 12953444521)) (node (lf 118211661586583) (lf 9445723835731228196878) (lf 118211661586583) (lf 118211661586583)) (lf 8121131061) (lf 3187075)))) (node (node (node (node (lf 1161964990027153414) (lf 1008913529116033048) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 1396149973103722518) (lf 1035920280788975656) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 6376104027) (lf 1933420) (lf 6376104027) (lf 6376104027)) (lf 141303956283625)) (node (node (lf 1171593) (lf 878300895061114926) (lf 1171593) (lf 1171593)) (node (lf 7084401006900703232156) (lf 1144050658216755320) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371950412022486253726) (lf 140748495257636) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358985951)) (node (node (lf 990895282651873420) (lf 1035944475614822484) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8486466157489772093634) (lf 8191345235418162102280) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131407277777123) (lf 9445777909713082318918) (lf 131407277777123) (lf 131407277777123)) (lf 3195149)) (node (node (lf 10920940896786378424328) (lf 8412471988117571960860) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16040845519) (lf 9445723834631716569100) (lf 16040845519) (lf 16040845519)) (lf 1957999) (lf 3293521))) (node (node (node (lf 7158066364012550996100) (lf 954848892238331932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541145) (lf 13423181936) (lf 3825541145) (lf 3825541145)) (node (lf 53332555817045) (lf 130854501072956) (lf 53332555817045) (lf 53332555817045)) (lf 16980599003)) (node (node (lf 10268893331) (lf 878307492936286266) (lf 10268893331) (lf 10268893331)) (node (lf 17114341567) (lf 1117018059967430756) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 122059750096976) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023841345)) (node (node (lf 855771350710796430) (lf 123158389456992) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1044949476249747592) (lf 9445372553860781031436) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 66528037642343) (lf 3178789)) (node (node (lf 163834346553390) (lf 9150449837458353291292) (lf 163834346553390) (lf 163834346553390)) (node (lf 6107603027) (lf 8559982882616152113166) (lf 6107603027) (lf 6107603027)) (lf 1076488969238724782) (lf 3457383))) (node (node (node (lf 10134610055) (lf 837756401438113822) (lf 10134610055) (lf 10134610055)) (node (lf 138001528627387) (lf 8486511179185817124916) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709890928797) (lf 122059750096976) (lf 123709890928797) (lf 123709890928797)) (lf 114852675792889672658419804)) (node (node (lf 101165338640520) (lf 963877535526600768) (lf 101165338640520) (lf 101165338640520)) (node (lf 141300197728441) (lf 120955406614536) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 140753327095916) (lf 1876069) (lf 1876069)) (lf 70926084087873)) (node (node (lf 125906229436579) (lf 1117019164512288870) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925315) (lf 103363488743436) (lf 1925315) (lf 1925315)) (lf 128108474212521) (lf 3506485)) (node (node (lf 4228243471) (lf 1035913683719208988) (lf 4228243471) (lf 4228243471)) (node (lf 134705007206597) (lf 7674728318260832927758) (lf 134705007206597) (lf 134705007206597)) (lf 1666398940121808978) (lf 3359091))) (node (node (node (lf 1155085) (lf 1135014319756378152) (lf 1155085) (lf 1155085)) (node (lf 68723570810909) (lf 1117010368754810966) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418591) (lf 120956614574106) (lf 69825364418591) (lf 69825364418591)) (lf 139104664527069)) (node (node (lf 8043492070650799079562) (lf 125357748478052) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377215173) (lf 129751499767816) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307766132901) (lf 8560289157077627813956) (lf 130307766132901) (lf 130307766132901)) (lf 1157564759124213952)) (node (node (lf 6912548903) (lf 1008916277895102488) (lf 6912548903) (lf 6912548903)) (node (lf 6376005711) (lf 8191237151226128269324) (lf 6376005711) (lf 6376005711)) (lf 62129722712165) (lf 3195205)) (node (node (lf 1581229) (lf 1026930677478359080) (lf 1581229) (lf 1581229)) (node (lf 118211594469526) (lf 9445732842930482954254) (lf 118211594469526) (lf 118211594469526)) (lf 7852564565) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 107212585173016) (lf 1335429) (lf 1335429)) (node (lf 1564839) (lf 864790096044884020) (lf 1564839) (lf 1564839)) (node (lf 104576584825608357357961242) (lf 108862657576996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153058410180968632)) (node (node (lf 1712265) (lf 1026916381881040942) (lf 1712265) (lf 1712265)) (node (lf 9298023808193998979228) (lf 8486511196778003169364) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010329693) (lf 108864805060676) (lf 70925010329693) (lf 70925010329693)) (lf 140204578824415)) (node (node (lf 52228882915351) (lf 1144030866671910996) (lf 52228882915351) (lf 52228882915351)) (node (lf 8486466157489704943750) (lf 9445732839631948070920) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 9445723872015111913552) (lf 128108608413863) (lf 128108608413863)) (lf 3326221)) (node (node (lf 15637749927) (lf 810742501396086812) (lf 15637749927) (lf 15637749927)) (node (lf 1513271053890756686) (lf 8781713105571002810380) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 61030076833839) (lf 3195229))) (node (node (node (lf 13221601413) (lf 1008913529384468508) (lf 13221601413) (lf 13221601413)) (node (lf 12416622761) (lf 1135023665873649748) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 120959433146436) (lf 68725987057749) (lf 68725987057749)) (lf 17114816699)) (node (node (lf 10671546515) (lf 963877535123947578) (lf 10671546515) (lf 10671546515)) (node (lf 12819226783) (lf 76974940848136) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668560) (lf 127558113624156) (lf 140752589668560) (lf 140752589668560)) (lf 70927023743073)) (node (node (lf 999903581552427150) (lf 1144037459983581280) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 876635) (lf 107761535320076) (lf 876635) (lf 876635)) (lf 62129454227497) (lf 3326245)) (node (node (lf 15906218149) (lf 1135017067730141212) (lf 15906218149) (lf 15906218149)) (node (lf 14698586323) (lf 108861181181966) (lf 14698586323) (lf 14698586323)) (lf 62129856946257) (lf 3195245))) (node (node (node (lf 13356032135) (lf 878297596123529256) (lf 13356032135) (lf 13356032135)) (node (lf 1126004373065261210) (lf 8412724209487914467392) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9298167940976811344076) (lf 140751448047696) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 114852675792886373586534460)) (node (node (lf 50029859659795) (lf 1026927930309902400) (lf 50029859659795) (lf 50029859659795)) (node (lf 565315) (lf 7231817306008113594376) (lf 565315) (lf 565315)) (node (lf 59930430971941) (lf 8560172059089269456956) (lf 59930430971941) (lf 59930430971941)) (lf 141304359002337)) (node (node (lf 125906229469349) (lf 136352529055856) (lf 125906229469349) (lf 125906229469349)) (node (lf 8634058124478226382986) (lf 122055186694156) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 1117020816129196200) (lf 3424567)) (node (node (lf 11745419407) (lf 9298275991627431346204) (lf 11745419407) (lf 11745419407)) (node (lf 134154714497220) (lf 8707754993589701623822) (lf 134154714497220) (lf 134154714497220)) (lf 2056419) (lf 3539315))) (node (node (node (lf 17985404941) (lf 107214867365946) (lf 17985404941) (lf 17985404941)) (node (lf 103916399665325) (lf 123158725001312) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025195735) (lf 8560181047596826542106) (lf 123710025195735) (lf 123710025195735)) (lf 9445872513900345131228)) (node (node (lf 1286173) (lf 13422911600) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 7305757404690416893960) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134706081079493) (lf 8560226107782356140102) (lf 134706081079493) (lf 134706081079493)) (lf 3195139)) (node (node (lf 15503515811) (lf 8265096191712208519192) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 7674737324360576057356) (lf 7449731143) (lf 7449731143)) (lf 1639378441600868458) (lf 3342661)) (node (node (lf 11363716799950966136868) (lf 1144024267790204968) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8120885333) (lf 103364428267546) (lf 8120885333) (lf 8120885333)) (lf 16712114405) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 878288799225069596) (lf 1335431) (lf 1335431)) (node (lf 1515577) (lf 109963646435386) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 130852890460196) (lf 14832853147) (lf 14832853147)) (lf 2056315)) (node (node (lf 1234031379621265427) (lf 878304193998700596) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 8523358271) (lf 9298194964217533874272) (lf 8523358271) (lf 8523358271)) (node (lf 6510321745) (lf 127556503011396) (lf 6510321745) (lf 6510321745)) (lf 1153061709118554302)) (node (node (lf 52231030431759) (lf 117660831318102) (lf 52231030431759) (lf 52231030431759)) (node (lf 128107132035271) (lf 6936615359831718608908) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071984270166999206) (lf 9445732879214366670928) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3260687)) (node (node (lf 101716168319113) (lf 1008900885000749084) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271053890756686) (lf 114358739402766) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 140203773485287) (lf 3162463))) (node (node (node (lf 1543577607) (lf 85771236016156) (lf 1543577607) (lf 1543577607)) (node (lf 16711688377) (lf 900825490267832366) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861204) (lf 140750642741316) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2072701)) (node (node (lf 14429642887) (lf 102263910432826) (lf 14429642887) (lf 14429642887)) (node (lf 1441187619047702584) (lf 7231763262812585050120) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6913024035) (lf 127558247841886) (lf 6913024035) (lf 6913024035)) (lf 70926889590881)) (node (node (lf 15235063971) (lf 125357412712548) (lf 15235063971) (lf 15235063971)) (node (lf 1794253) (lf 122055186694156) (lf 1794253) (lf 1794253)) (lf 136904835916005) (lf 3457321)) (node (node (lf 103915460010125) (lf 9371909845535072895004) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 129751902421006) (lf 14698569875) (lf 14698569875)) (lf 70926084186217) (lf 3285391))) (node (node (node (lf 145138219294726) (lf 109964250382376) (lf 145138219294726) (lf 145138219294726)) (node (lf 35738222026805) (lf 9298167925027583557696) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298154428528259072156) (lf 130856648556636) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139105067180253)) (node (node (lf 10404368998033204142098) (lf 1116998270033264704) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1614019) (lf 90169080578056) (lf 1614019) (lf 1614019)) (node (lf 107598678076773038304280612) (lf 8560181070686570725444) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304358772929)) (node (node (lf 6641602578041397330052) (lf 1144050654123114616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14832738501) (lf 140746884644876) (lf 14832738501) (lf 14832738501)) (lf 893035) (lf 3350935)) (node (node (lf 16040452239) (lf 8486511167091189219358) (lf 16040452239) (lf 16040452239)) (node (lf 5839151175) (lf 8707800029585975410702) (lf 5839151175) (lf 5839151175)) (lf 2007157) (lf 3424633))) (node (node (node (lf 25840603750407) (lf 123158389948512) (lf 25840603750407) (lf 25840603750407)) (node (lf 106115557138589) (lf 1035953272043389028) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862863) (lf 103365099356196) (lf 140202833862863) (lf 140202833862863)) (lf 9335178535360133824700)) (node (node (lf 51131384569869) (lf 136352865214584) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 8117450172732132589576) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229124) (lf 8560280150977884684358) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3514795)) (node (node (lf 8486285992611741450374) (lf 8486511163792654336024) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731087) (lf 8781541968785162420236) (lf 7449731087) (lf 7449731087)) (lf 139104127590573) (lf 3342663)) (node (node (lf 134702859460773) (lf 8265105207707556298792) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120885273) (lf 1343524) (lf 8120885273) (lf 8120885273)) (lf 16980549845) (lf 125353654517827))))) (node (node (node (node (node (lf 548871) (lf 109964250251288) (lf 548871) (lf 548871)) (node (lf 134153036538020) (lf 8486529186987256873000) (lf 134153036538020) (lf 134153036538020)) (node (lf 1549291054145634328) (lf 1802332) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 2039929)) (node (node (lf 7600842271574514024582) (lf 136352529481848) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 139100905971885) (lf 1117019164847833190) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161194702) (lf 127554355527716) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 14093889002893577404478)) (node (node (lf 103364630364300) (lf 1008922877850550356) (lf 103364630364300) (lf 103364630364300)) (node (lf 127007083520135) (lf 8707754990291166740488) (lf 127007083520135) (lf 127007083520135)) (node (lf 61029942616135) (lf 8781650087062056714310) (lf 61029942616135) (lf 61029942616135)) (lf 3227913)) (node (node (lf 10920940896786378440740) (lf 9371657643955939688476) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14966972615) (lf 8560280119092047478796) (lf 14966972615) (lf 14966972615)) (lf 1135037413930401964) (lf 3211601))) (node (node (node (lf 1335443) (lf 878307490923020316) (lf 1335443) (lf 1335443)) (node (lf 4362543145) (lf 117661167353942) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 122058407919676) (lf 16846119067) (lf 16846119067)) (lf 8255135803)) (node (node (lf 2080579607) (lf 107214464221236) (lf 2080579607) (lf 2080579607)) (node (lf 12953575611) (lf 9372063005305799114848) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490653) (lf 122059079008326) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841401)) (node (node (lf 122608365592731) (lf 1026943873429831776) (lf 122608365592731) (lf 122608365592731)) (node (lf 936859236700815496) (lf 8190993956846249820172) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129454243941) (lf 8781713156148537688168) (lf 62129454243941) (lf 62129454243941)) (lf 3162395)) (node (node (lf 3959808035) (lf 8264979100320919928860) (lf 3959808035) (lf 3959808035)) (node (lf 15101206729) (lf 130851414065166) (lf 15101206729) (lf 15101206729)) (lf 140203773255855) (lf 3457381))) (node (node (node (lf 10134560903) (lf 1144021518205829148) (lf 10134560903) (lf 10134560903)) (node (lf 1531963) (lf 837768494254080052) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 130855172161606) (lf 139103322218715) (lf 139103322218715)) (lf 70926889361469)) (node (node (lf 1261038683667218440) (lf 1144021520219095098) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1441222253865304120) (lf 1114120) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 15504007331) (lf 130857453863016) (lf 15504007331) (lf 15504007331)) (lf 70926621089889)) (node (node (lf 1315106069458231330) (lf 1144039659006836836) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1925327) (lf 84671790792716) (lf 1925327) (lf 1925327)) (lf 128108608430249) (lf 3391797)) (node (node (lf 1433647) (lf 9371954881531346681884) (lf 1433647) (lf 1433647)) (node (lf 6241820741) (lf 8117414147233648443406) (lf 6241820741) (lf 6241820741)) (lf 13577380161132323209296) (lf 3457393))) (node (node (node (lf 1155211) (lf 1035935127954047016) (lf 1155211) (lf 1155211)) (node (lf 35738221977629) (lf 1117009269243183188) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690001951) (lf 130857722298476) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719037)) (node (node (lf 102814874558611) (lf 116561655914580) (lf 102814874558611) (lf 102814874558611)) (node (lf 1459221260487139394) (lf 120955406614536) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 125909316706469) (lf 8191345268403510935620) (lf 125909316706469) (lf 125909316706469)) (lf 1157564759124410592)) (node (node (lf 8412526040113757855876) (lf 109962706747416) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15906480269) (lf 8117414146134136815628) (lf 15906480269) (lf 15906480269)) (lf 16040943843) (lf 3522881)) (node (node (lf 1433769) (lf 8265006128515753967656) (lf 1433769) (lf 1433769)) (node (lf 122609976533143) (lf 8560289127390813863950) (lf 122609976533143) (lf 122609976533143)) (lf 8389566565) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 1026904287253135384) (lf 1106053) (lf 1106053)) (node (lf 1564857) (lf 9150620980841263448104) (lf 1564857) (lf 1564857)) (node (lf 6241869851) (lf 1949806) (lf 6241869851) (lf 6241869851)) (lf 136905641238713)) (node (node (lf 1712271) (lf 878304193596047406) (lf 1712271) (lf 1712271)) (node (lf 9298023808194401697964) (lf 1144052857240010876) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1843297) (lf 107764756545596) (lf 1843297) (lf 1843297)) (lf 141304358887647)) (node (node (lf 990895282651873420) (lf 116561319690324) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7896134315035445444742) (lf 8560280116893024223240) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608643271) (lf 8781713137456840015942) (lf 128108608643271) (lf 128108608643271)) (lf 3244301)) (node (node (lf 11342766245) (lf 8486258964412544385052) (lf 11342766245) (lf 11342766245)) (node (lf 14966972559) (lf 8560289126291302236172) (lf 14966972559) (lf 14966972559)) (lf 69826572574823) (lf 3342673))) (node (node (node (lf 11074084997) (lf 954870333855924252) (lf 11074084997) (lf 11074084997)) (node (lf 8120639529) (lf 136352865026168) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057755) (lf 140750105870396) (lf 68725987057755) (lf 68725987057755)) (lf 16980598971)) (node (node (lf 10671562903) (lf 109963646165050) (lf 10671562903) (lf 10671562903)) (node (lf 12819325103) (lf 1117019159479058534) (lf 12819325103) (lf 12819325103)) (node (lf 123709958095056) (lf 127557308317776) (lf 123709958095056) (lf 123709958095056)) (lf 70927023808625)) (node (node (lf 999886538786652302) (lf 1117015862219309152) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1044949476249731208) (lf 1146892) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 62129454243881) (lf 3195173)) (node (node (lf 163834346553378) (lf 1008916278163537948) (lf 163834346553378) (lf 163834346553378)) (node (lf 6107619411) (lf 90169483231246) (lf 6107619411) (lf 6107619411)) (lf 1144045712696787118) (lf 3539303))) (node (node (node (lf 11208351879) (lf 107212987826206) (lf 11208351879) (lf 11208351879)) (node (lf 138001394393243) (lf 1144024268998164538) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218701) (lf 127557308317776) (lf 139103322218701) (lf 139103322218701)) (lf 114852675792889672658419772)) (node (node (lf 101165338640520) (lf 1008911878976176192) (lf 101165338640520) (lf 101165338640520)) (node (lf 17248559293) (lf 122054918258696) (lf 17248559293) (lf 17248559293)) (node (lf 59930162520133) (lf 140753461313646) (lf 59930162520133) (lf 59930162520133)) (lf 116061638510497148659695712)) (node (node (lf 99517413531813) (lf 1135033563021803622) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925339) (lf 107761535320076) (lf 1925339) (lf 1925339)) (lf 136904835670185) (lf 3522869)) (node (node (lf 7449468943) (lf 9150620974244193681436) (lf 7449468943) (lf 7449468943)) (node (lf 1098999269653364932) (lf 8117450176030667472910) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056437) (lf 3391859))) (node (node (node (lf 17985404941) (lf 1144021519011135528) (lf 17985404941) (lf 17985404941)) (node (lf 106115557187765) (lf 1144031966519083094) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424664186958) (lf 127553684439066) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139104664527037)) (node (node (lf 8043618172539944263818) (lf 125357748936804) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111478853765) (lf 130851011411976) (lf 117111478853765) (lf 117111478853765)) (node (lf 134705812644037) (lf 9445777908613570691140) (lf 134705812644037) (lf 134705812644037)) (lf 1157564758855778496)) (node (node (lf 6912598055) (lf 1117002668952191000) (lf 6912598055) (lf 6912598055)) (node (lf 7449747535) (lf 8560172032700990390284) (lf 7449747535) (lf 7449747535)) (lf 68727060930661) (lf 3227973)) (node (node (lf 1581225) (lf 1035937876733116456) (lf 1581225) (lf 1581225)) (node (lf 122060220711062) (lf 9445777878926756741134) (lf 122060220711062) (lf 122060220711062)) (lf 7852564533) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 1116999920173121560) (lf 1597573) (lf 1597573)) (node (lf 1564823) (lf 109963243782196) (lf 1564823) (lf 1564823)) (node (lf 14967087323) (lf 114360215797796) (lf 14967087323) (lf 14967087323)) (lf 140754200461496)) (node (node (lf 114358739894408) (lf 1026927929101942830) (lf 114358739894408) (lf 114358739894408)) (node (lf 4362592315) (lf 9150593983432754987092) (lf 4362592315) (lf 4362592315)) (node (lf 6510338129) (lf 114362363281476) (lf 6510338129) (lf 6510338129)) (lf 140204578824383)) (node (node (lf 52228882915343) (lf 1008923977362178134) (lf 52228882915343) (lf 52228882915343)) (node (lf 114912455614661) (lf 78074720927756) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143526599) (lf 8560289163674697580624) (lf 131407143526599) (lf 131407143526599)) (lf 3162383)) (node (node (lf 12416524453) (lf 837764099160358940) (lf 12416524453) (lf 12416524453)) (node (lf 184724396580942) (lf 1163278) (lf 184724396580942) (lf 184724396580942)) (lf 69826438291503) (lf 3244381))) (node (node (node (lf 13221798021) (lf 1026906486276390940) (lf 13221798021) (lf 13221798021)) (node (lf 12416622745) (lf 123156845953120) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767837) (lf 127556503011396) (lf 53332555767837) (lf 53332555767837)) (lf 16846250171)) (node (node (lf 14429642899) (lf 1026922978950807610) (lf 14429642899) (lf 14429642899)) (node (lf 17114325167) (lf 7305541231908302716936) (lf 17114325167) (lf 17114325167)) (node (lf 140752589652176) (lf 129757136912476) (lf 140752589652176) (lf 140752589652176)) (lf 70927023743041)) (node (node (lf 8191210140077751713934) (lf 1144037463741677664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1486246157188972610) (lf 108861046964236) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 66527500738601) (lf 3375401)) (node (node (lf 12684992653) (lf 1144024266984898588) (lf 12684992653) (lf 12684992653)) (node (lf 14295916691) (lf 120955809267726) (lf 14295916691) (lf 14295916691)) (lf 70926084202601) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 878304193193394216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 137451571470490) (lf 8486511185782886891584) (lf 137451571470490) (lf 137451571470490)) (node (lf 8265136760400524181660) (lf 122060555403356) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224768237)) (node (node (lf 50031738740763) (lf 1035935129564659776) (lf 50031738740763) (lf 50031738740763)) (node (lf 581699) (lf 7305604282303086018568) (lf 581699) (lf 581699)) (node (lf 57731139018789) (lf 8117459208518689669180) (lf 57731139018789) (lf 57731139018789)) (lf 141304359002305)) (node (node (lf 125905424130181) (lf 138551552344176) (lf 125905424130181) (lf 125905424130181)) (node (lf 14027432133) (lf 127552744914956) (lf 14027432133) (lf 14027432133)) (lf 1117020815994978472) (lf 3522871)) (node (node (lf 16040452263) (lf 900822190659158046) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653364932) (lf 8117504219226196017166) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056403) (lf 3252619))) (node (node (node (lf 11611119757) (lf 107215270019136) (lf 11611119757) (lf 11611119757)) (node (lf 103916399599773) (lf 1117015866312949856) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202833862875) (lf 8117504225823265783834) (lf 140202833862875) (lf 140202833862875)) (lf 9445872513900345131196)) (node (node (lf 33537051025421) (lf 13422690371) (lf 33537051025421) (lf 33537051025421)) (node (lf 8412634141899923931268) (lf 8117414143935113560072) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134706081079461) (lf 8707800060372300988486) (lf 134706081079461) (lf 134706081079461)) (lf 3252619)) (node (node (lf 11745419399) (lf 9150539907251877609496) (lf 11745419399) (lf 11745419399)) (node (lf 5302181903) (lf 8117459182130410602508) (lf 5302181903) (lf 5302181903)) (lf 1639378441399517284) (lf 3162439)) (node (node (lf 1387172460931514421) (lf 7896161319033439420456) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 5839167513) (lf 107762474844186) (lf 5839167513) (lf 5839167513)) (lf 16712114389) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 756690508633669660) (lf 1597575) (lf 1597575)) (node (lf 4362543157) (lf 1135009372222488634) (lf 4362543157) (lf 4362543157)) (node (lf 14967070931) (lf 107764756545596) (lf 14967070931) (lf 14967070931)) (lf 8523849851)) (node (node (lf 10403111059) (lf 878307492533633076) (lf 10403111059) (lf 10403111059)) (node (lf 8523341883) (lf 1117015860944175200) (lf 8523341883) (lf 8523341883)) (node (lf 8657838173) (lf 129755526299716) (lf 8657838173) (lf 8657838173)) (lf 1153061709118423230)) (node (node (lf 10551960982613777399830) (lf 1117010368419266646) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128106595147913) (lf 7231763265011608305676) (lf 128106595147913) (lf 128106595147913)) (node (lf 1044962122311188646) (lf 8560289170271767347292) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3293455)) (node (node (lf 128105521160357) (lf 1135001674567352348) (lf 128105521160357) (lf 128105521160357)) (node (lf 184725470445649) (lf 120955809267726) (lf 184725470445649) (lf 184725470445649)) (lf 131407411994799) (lf 3277151))) (node (node (node (lf 2617319431) (lf 107212853608476) (lf 2617319431) (lf 2617319431)) (node (lf 12416524441) (lf 1008916279371497518) (lf 12416524441) (lf 12416524441)) (node (lf 12839366271999406669852) (lf 114362497499206) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889607277)) (node (node (lf 7895918115861830975622) (lf 107214866874426) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11806492703664705601592) (lf 7305550239107557474312) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15504023779) (lf 129757271130206) (lf 15504023779) (lf 15504023779)) (lf 70926889590849)) (node (node (lf 124255955353763) (lf 1117018061242564708) (lf 124255955353763) (lf 124255955353763)) (node (lf 1925325) (lf 127552744914956) (lf 1925325) (lf 1925325)) (lf 128108608659657) (lf 3162411)) (node (node (lf 130304812884133) (lf 8412724189696705167388) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043744303020015894674) (lf 130851414065166) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 62129722695761) (lf 3309935))) (node (node (node (lf 11342651529) (lf 954870334661230632) (lf 11342651529) (lf 11342651529)) (node (lf 35738222026781) (lf 9371954901322555981888) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976408625308) (lf 140752253354076) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139105067180221)) (node (node (lf 10404369013426501156891) (lf 1116999922857476160) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1630403) (lf 103363220307976) (lf 1630403) (lf 1630403)) (node (lf 130307766132963) (lf 9445624786226239815748) (lf 130307766132963) (lf 130307766132963)) (lf 141304224751841)) (node (node (lf 8412526040113757855906) (lf 1144050657881211000) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15906480325) (lf 7674584201973245181964) (lf 15906480325) (lf 15906480325)) (lf 909419) (lf 3375425)) (node (node (lf 131403384938639) (lf 1008893185466564638) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376054855) (lf 8560280120191559106574) (lf 6376054855) (lf 6376054855)) (lf 8389599349) (lf 3449251))) (node (node (node (lf 1216014782356905990) (lf 125355869429860) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 139101174472885) (lf 125357748256868) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862815) (lf 107763145932836) (lf 140202833862815) (lf 140202833862815)) (lf 9445872510601273245884)) (node (node (lf 103914386186381) (lf 138551888470140) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736550504854511682) (lf 8191237149027105013768) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9003074085041039229092) (lf 8707854103567829532742) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3547567)) (node (node (lf 1384489) (lf 1008889886931681304) (lf 1384489) (lf 1384489)) (node (lf 14027448519) (lf 8117504218126684389388) (lf 14027448519) (lf 14027448519)) (lf 130307497500845) (lf 3162443)) (node (node (lf 103366442524836) (lf 9150548923247225389096) (lf 103366442524836) (lf 103366442524836)) (node (lf 8120967253) (lf 1540156) (lf 8120967253) (lf 8120967253)) (lf 16980549813) (lf 878287699444989976))))) (node (node (node (node (node (lf 286739) (lf 954870333587488792) (lf 286739) (lf 286739)) (node (lf 516153) (lf 1026913081534218280) (lf 516153) (lf 516153)) (node (lf 1549304248956272664) (lf 1818718) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 8658034793)) (node (node (lf 9597722761) (lf 138551552737404) (lf 9597722761) (lf 9597722761)) (node (lf 139100905971869) (lf 136352864600176) (lf 139100905971869) (lf 139100905971869)) (node (lf 8265145767599913156766) (lf 129753378816036) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 14093889002893577273406)) (node (node (lf 120956816408716) (lf 1026937272601968724) (lf 120956816408716) (lf 120956816408716)) (node (lf 127008023109831) (lf 9445624753240890982408) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208364209916567371814) (lf 9445732873716808532038) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3326217)) (node (node (lf 89464347826474012186542088) (lf 900812294920142876) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 16040714439) (lf 8707854071681992327180) (lf 16040714439) (lf 16040714439)) (lf 9298226494919463764140) (lf 3244369))) (node (node (node (lf 1597587) (lf 109961632899100) (lf 1597587) (lf 1597587)) (node (lf 4362543129) (lf 123158725492832) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675162) (lf 127555966140476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114833147)) (node (node (lf 5838675991) (lf 1135014320561684532) (lf 5838675991) (lf 5838675991)) (node (lf 12953575599) (lf 1035953266137808996) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 127556637229126) (lf 141302345490641) (lf 141302345490641)) (lf 70927023841393)) (node (node (lf 122606218043535) (lf 123154631360608) (lf 122606218043535) (lf 122606218043535)) (node (lf 8560226109437932765320) (lf 8559928838321111941132) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 66527500755045) (lf 3195163)) (node (node (lf 163831125229602) (lf 8265006121918684200988) (lf 163831125229602) (lf 163831125229602)) (node (lf 1008921229322191048) (lf 6936669404126758780942) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1144045712696983758) (lf 3359079))) (node (node (node (lf 11208302727) (lf 878294296917508126) (lf 11208302727) (lf 11208302727)) (node (lf 4094124059) (lf 1008916279774150708) (lf 4094124059) (lf 4094124059)) (node (lf 121510733455517) (lf 140750776959046) (lf 121510733455517) (lf 121510733455517)) (lf 68727329366109)) (node (node (lf 10268885128) (lf 109964250579008) (lf 10268885128) (lf 10268885128)) (node (lf 17248559295) (lf 107761266884616) (lf 17248559295) (lf 17248559295)) (node (lf 15772442787) (lf 140753058660456) (lf 15772442787) (lf 15772442787)) (lf 70926621089857)) (node (node (lf 1315106070263537698) (lf 1144039662764933220) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1695883) (lf 7674539165976971395084) (lf 1695883) (lf 1695883)) (lf 136904835899593) (lf 3424565)) (node (node (lf 3154436111) (lf 1026906484464451612) (lf 3154436111) (lf 3154436111)) (node (lf 7852433477) (lf 8560136005003482988558) (lf 7852433477) (lf 7852433477)) (lf 13577380161132188991568) (lf 3482023))) (node (node (node (lf 1171595) (lf 107213658914856) (lf 1171595) (lf 1171595)) (node (lf 68723839311925) (lf 1144030867007455316) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701855) (lf 140753461313646) (lf 69825498701855) (lf 69825498701855)) (lf 141304224653533)) (node (node (lf 102815008776339) (lf 117661167542358) (lf 102815008776339) (lf 102815008776339)) (node (lf 178126521409602) (lf 122054918258696) (lf 178126521409602) (lf 178126521409602)) (node (lf 134706081112293) (lf 8560280149878373056580) (lf 134706081112293) (lf 134706081112293)) (lf 1157564759124410560)) (node (node (lf 1368103) (lf 9150395792063801491480) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 8560136003903971360780) (lf 1695823) (lf 1695823)) (lf 16846282987) (lf 3547567)) (node (node (lf 1581231) (lf 954873083440300072) (lf 1581231) (lf 1581231)) (node (lf 122060220809414) (lf 8707863079980758712334) (lf 122060220809414) (lf 122060220809414)) (lf 8389566549) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 1026927927625547800) (lf 1138821) (lf 1138821)) (node (lf 1515687) (lf 1116985074618597416) (lf 1515687) (lf 1515687)) (node (lf 8255168603) (lf 2097280) (lf 8255168603) (lf 8255168603)) (lf 141303956185273)) (node (node (lf 1155209) (lf 878307492130979886) (lf 1155209) (lf 1155209)) (node (lf 9298023808194401697948) (lf 8265105231896812109908) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510338141) (lf 122058407919676) (lf 6510338141) (lf 6510338141)) (lf 141304358887615)) (node (node (lf 120958896808076) (lf 1117009268907638868) (lf 120958896808076) (lf 120958896808076)) (node (lf 8486430125394151096454) (lf 9445723832432693313544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 8191345275000580702288) (lf 131407277777095) (lf 131407277777095)) (lf 3260685)) (node (node (lf 92919941079177) (lf 756690506821730332) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714383) (lf 9445732841830971326476) (lf 16040714383) (lf 16040714383)) (lf 62129856897071) (lf 3227993))) (node (node (node (lf 13221568645) (lf 963877533110681628) (lf 13221568645) (lf 13221568645)) (node (lf 8120639513) (lf 139651399909502) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605909) (lf 108864805060676) (lf 68725718605909) (lf 68725718605909)) (lf 17114816747)) (node (node (lf 10268893319) (lf 109964250529850) (lf 10268893319) (lf 10268893319)) (node (lf 12819325087) (lf 1144040757645934694) (lf 12819325087) (lf 12819325087)) (node (lf 140752589668572) (lf 129756331606096) (lf 140752589668572) (lf 140752589668572)) (lf 70927023808609)) (node (node (lf 999903581552459926) (lf 1117015865977405536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 745551) (lf 90169349013516) (lf 745551) (lf 745551)) (lf 66527500754985) (lf 3227941)) (node (node (lf 12684992677) (lf 109961632677916) (lf 12684992677) (lf 12684992677)) (node (lf 6107586579) (lf 103363622961166) (lf 6107586579) (lf 6107586579)) (lf 1144045712428351662) (lf 3228009))) (node (node (node (lf 13355835527) (lf 1135014319085289502) (lf 13355835527) (lf 13355835527)) (node (lf 104466222637210) (lf 1008916280579457088) (lf 104466222637210) (lf 104466222637210)) (node (lf 139103322218653) (lf 129756331606096) (lf 139103322218653) (lf 139103322218653)) (lf 114852675792889672658288700)) (node (node (lf 12349284488) (lf 1008913531800387648) (lf 12349284488) (lf 12349284488)) (node (lf 17248559289) (lf 127552476479496) (lf 17248559289) (lf 17248559289)) (node (lf 59930162520101) (lf 8781650068370359042084) (lf 59930162520101) (lf 59930162520101)) (lf 116061638510494949099438144)) (node (node (lf 125905692598437) (lf 1144040762276560998) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794187) (lf 108861046964236) (lf 1794187) (lf 1794187)) (lf 1117020816129425576) (lf 3359031)) (node (node (lf 61026049777679) (lf 1116978477548830748) (lf 61026049777679) (lf 61026049777679)) (node (lf 120960574963908) (lf 8191237152325639897102) (lf 120960574963908) (lf 120960574963908)) (lf 2007267) (lf 3424627))) (node (node (node (lf 2195469) (lf 107214062059566) (lf 2195469) (lf 2195469)) (node (lf 106115557187741) (lf 1026943873765376096) (lf 106115557187741) (lf 106115557187741)) (node (lf 105784551419033653416149022) (lf 7305757414586021543962) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139104664395965)) (node (node (lf 8043618171440365453450) (lf 126457260105830) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907571875973) (lf 140746616209416) (lf 125907571875973) (lf 125907571875973)) (node (lf 134705812644005) (lf 8117504250012521594950) (lf 134705812644005) (lf 134705812644005)) (lf 1157563659344150720)) (node (node (lf 15503532199) (lf 1144024266716463128) (lf 15503532199) (lf 15503532199)) (node (lf 5436465167) (lf 8781532961585907662860) (lf 5436465167) (lf 5436465167)) (lf 13429788193594314408036) (lf 3260741)) (node (node (lf 105564794618024) (lf 109962437984296) (lf 105564794618024) (lf 105564794618024)) (node (lf 999917328870719638) (lf 8781713106670514438158) (lf 999917328870719638) (lf 999917328870719638)) (lf 7852433461) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 1135014318682636312) (lf 1138823) (lf 1138823)) (node (lf 1368215) (lf 1135006073687605300) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 120957285662756) (lf 14832853203) (lf 14832853203)) (lf 136905574121656)) (node (node (lf 1204243) (lf 1035935128356700206) (lf 1204243) (lf 1204243)) (node (lf 4362592303) (lf 9150593984532266614870) (lf 4362592303) (lf 4362592303)) (node (lf 8657838175) (lf 120959433146436) (lf 8657838175) (lf 8657838175)) (lf 140203773386943)) (node (node (lf 52231030431771) (lf 1026938375871692886) (lf 52231030431771) (lf 52231030431771)) (node (lf 128106595147973) (lf 78074720927756) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407143297191) (lf 8707863116264642429008) (lf 131407143297191) (lf 131407143297191)) (lf 3211535)) (node (node (lf 11342749833) (lf 864785696924631068) (lf 11342749833) (lf 11342749833)) (node (lf 184725470322766) (lf 107761669537806) (lf 184725470322766) (lf 184725470322766)) (lf 110621361578709332567834702) (lf 3277149))) (node (node (node (lf 1105927) (lf 1026927927893983260) (lf 1105927) (lf 1105927)) (node (lf 16711622837) (lf 1117015864433901664) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 129755526299716) (lf 68725987057693) (lf 68725987057693)) (lf 16846119099)) (node (node (lf 10671546503) (lf 1026927929907249210) (lf 10671546503) (lf 10671546503)) (node (lf 17114325151) (lf 7674476113383164837896) (lf 17114325151) (lf 17114325151)) (node (lf 6913040483) (lf 130856648556636) (lf 6913040483) (lf 6913040483)) (lf 70927023611969)) (node (node (lf 303139) (lf 1035953271707844708) (lf 303139) (lf 303139)) (node (lf 1695949) (lf 114358605185036) (lf 1695949) (lf 1695949)) (lf 66528037642281) (lf 3408169)) (node (node (lf 15906349229) (lf 8265096193911231774748) (lf 15906349229) (lf 15906349229)) (node (lf 14698602707) (lf 122055320911886) (lf 14698602707) (lf 14698602707)) (lf 62129856913489) (lf 3309933))) (node (node (node (lf 1122313) (lf 878307491728326696) (lf 1122313) (lf 1122313)) (node (lf 137451705688218) (lf 1008911877164236864) (lf 137451705688218) (lf 137451705688218)) (node (lf 9298167940976811344028) (lf 127558113624156) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224768221)) (node (node (lf 50031738707987) (lf 105562445316160) (lf 50031738707987) (lf 50031738707987)) (node (lf 680003) (lf 8117261021547782684680) (lf 680003) (lf 680003)) (node (lf 64328745918533) (lf 8560181066288524214332) (lf 64328745918533) (lf 64328745918533)) (lf 141304358969569)) (node (node (lf 125906229502117) (lf 139651063988336) (lf 125906229502117) (lf 125906229502117)) (node (lf 14832771277) (lf 129751768203276) (lf 14832771277) (lf 14832771277)) (lf 1925227) (lf 3359035)) (node (node (lf 12819226767) (lf 9297996769550045495326) (lf 12819226767) (lf 12819226767)) (node (lf 134155184283844) (lf 8191291195521168441358) (lf 134155184283844) (lf 134155184283844)) (lf 1859795) (lf 3375481))) (node (node (node (lf 7527046286980775231620) (lf 13423370412) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 139100906021037) (lf 1135030264822464608) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862871) (lf 8707854079378573721626) (lf 140202833862871) (lf 140202833862871)) (lf 9445872513900345000124)) (node (node (lf 51129237069837) (lf 13423370352) (lf 51129237069837) (lf 51129237069837)) (node (lf 8412670170696942895236) (lf 7305793433487435923464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497435301) (lf 8781587036667273412678) (lf 130307497435301) (lf 130307497435301)) (lf 3293443)) (node (node (lf 15503581351) (lf 8265105198911463276568) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 8560181039900245147660) (lf 7449862223) (lf 7449862223)) (lf 139104127639781) (lf 3211591)) (node (node (lf 1387172460663054372) (lf 8265096200508301541416) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 8120967255) (lf 114359544709146) (lf 8120967255) (lf 8120967255)) (lf 16712114357) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 107213927710748) (lf 1204363) (lf 1204363)) (node (lf 3825639465) (lf 109964049088576) (lf 3825639465) (lf 3825639465)) (node (lf 16846151899) (lf 108864268189756) (lf 16846151899) (lf 16846151899)) (lf 8389615707)) (node (node (lf 14161207443) (lf 109964250480692) (lf 14161207443) (lf 14161207443)) (node (lf 4228243487) (lf 1135030259722092640) (lf 4228243487) (lf 4228243487)) (node (lf 70925010313297) (lf 130855037943876) (lf 70925010313297) (lf 70925010313297)) (lf 1153061708313116862)) (node (node (lf 87421577519247) (lf 1135024766928781398) (lf 87421577519247) (lf 87421577519247)) (node (lf 128107132035269) (lf 7305550241306580729868) (lf 128107132035269) (lf 128107132035269)) (node (lf 1071984270166769830) (lf 8707863122861712195676) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3326223)) (node (node (lf 128104447385737) (lf 8264925057125391384604) (lf 128104447385737) (lf 128104447385737)) (node (lf 123709085573321) (lf 122055320911886) (lf 123709085573321) (lf 123709085573321)) (lf 140203773485231) (lf 3318163))) (node (node (node (lf 4764803079) (lf 1116978478823964700) (lf 4764803079) (lf 4764803079)) (node (lf 16711622825) (lf 1117002670428586030) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861148) (lf 120959567364166) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 68727732019293)) (node (node (lf 1253401) (lf 1116994971498381370) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705601592) (lf 8117206978352254140424) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15772459235) (lf 130856782774366) (lf 15772459235) (lf 15772459235)) (lf 70926889525345)) (node (node (lf 1351717) (lf 1117018065000661092) (lf 1351717) (lf 1351717)) (node (lf 1679499) (lf 129751768203276) (lf 1679499) (lf 1679499)) (lf 128108608659625) (lf 3195179)) (node (node (lf 130303739076749) (lf 1008892085954936860) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 140747018862606) (lf 1744981) (lf 1744981)) (lf 70926084186193) (lf 3375473))) (node (node (node (lf 13490135177) (lf 963877533915988008) (lf 13490135177) (lf 13490135177)) (node (lf 68723839311931) (lf 9372062987713613070400) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 127558247841886) (lf 1826911) (lf 1826911)) (lf 139105067049149)) (node (node (lf 10404369013426366930962) (lf 1135014321366990912) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1728707) (lf 107761266884616) (lf 1728707) (lf 1728707)) (node (lf 128108474425541) (lf 8117504248913009967172) (lf 128108474425541) (lf 128108474425541)) (lf 141304224751809)) (node (node (lf 8412490009117514285188) (lf 1144052856904466556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758931085) (lf 8707601870102859120652) (lf 13758931085) (lf 13758931085)) (lf 16040960235) (lf 3408193)) (node (node (lf 131404458745999) (lf 9150593953745941037086) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839052823) (lf 8707854072781503954958) (lf 5839052823) (lf 5839052823)) (lf 8121131109) (lf 3473785))) (node (node (node (lf 1216014783430647814) (lf 125357413204068) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 106115557073053) (lf 1117018065336205412) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699612375) (lf 108862657576996) (lf 140202699612375) (lf 140202699612375)) (lf 2089087)) (node (node (lf 121506572230797) (lf 139651399639166) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027664488512300269574) (lf 9445615746041636225032) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9003056068993060733092) (lf 9445723866517553774662) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3383707)) (node (node (lf 22542605918217) (lf 9150593950447406153752) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966989007) (lf 8191291194421656813580) (lf 14966989007) (lf 14966989007)) (lf 1135037413930598604) (lf 3195211)) (node (node (lf 1098981675520925860) (lf 1008898683024703528) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6510256153) (lf 1605700) (lf 6510256153) (lf 6510256153)) (lf 16443547861) (lf 878294296514854936))))))
set_option maxRecDepth 524288 in
private def p24248 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3462729c1d31b251ef63cf87bc89db137c27685d89ca30d6c16d832b05e9393e1c781db0b5536d602082d50e061c5c3bb805900b601f403f82ff014e0a7c37ac1691b69011e26c86f4808b01140234e4d8a061542023c047043136d602d8059045636d26cccd99030935664fe85708e0f1d6c383406d80da1c4e389875b0f1a0e5a0b2c20b0b9635643a8415d833a0862009c1650026057208fc11f0431346620b85d899ef33dc1b883731a31392e71385a68eab082c3b387548e4f1f943934e49864a1542723cbf316953916381870b8fca1c2a721c2df06a5390616d803505e91e5e3cb87bb0edd38fe318869c9c5b19242b9473d9c5a1cf2635c68f03be16b25a2cc6b01f603e45a24c6b96a203d46354e3d81f6312271dc3b10bb138e6288860f04311f363e685ca9c6f006c0af4e3589a21bd2719c43d0f261e123d9c7b30fca1e12717c35b05b638bc2294e3187960f247134e2f87960f247144e2d8fc61da2715c241043138a61a98e278ace15942ec4cf79a0a33dc1bb8cf09a0b0db41b58d049c4b1a342d64e238c5a0942710c2e10bb1387e6ba87b09c3b1d6c38947938fca1e4a70dc48d0739385e20a868d1c2d386620a8e17894a122270ac49f0739384e250839c9c230cc47004e0f867a0cdc392c50f0b55036e03687090e161f8c3f287250e06036c000805a9c1b18342ec4e0b89362c8a704c02f00c5199632c86650bb1381e0248319061d38164b784031515380e19e83370a1e169a700ce0100dd01c632480fb0ae635140384e019a8a15ca6ffc49b196137f624d8b829bf7143c18b830e99d312846744df98f1a1e641ca832f0879125e24b8d219a26346e24a849b1a41344e24b8d13091e346a24bc497094212746874df7803e00441b280769beb05ac69347b78f3e1eda11ec35f00ed033611e80cc9be70d141a684869be302d41f44da5856236926f7c61d0d4e16443424ded846a080238ac0590e2a1f8c3804deb807201bc38587e50e0601623c0c781066937a6169839505ce379e3b587849bcb01bc1ca8de38e261d6c3c64de180de1c3402d87058faa1c126efc7e50f6537766d381f49bb709046ad4dd980d2019c3f8c211041a04aa3f7c7f10fdd375e11f86129bab104408a80da8ed71f943b54dcd85a637340364dd38a9a256a6e8c0b907620faa6e7c2d300de37361738dcb8e261d6c3b94dc98ef21f5438c47658eca1d9c3f647478fba1d1a3abc7f10ead371e0a9828a97eb03dc5fa4dc582de1472493c4dd0bb1238611f8d9e91b7152430948d7856a16aa466c8cd124e254436488d6919b236c47086c51199238636386c9124d0f5e47083d69b6b06146aac20b1aaa1cd2470cdb511c124ce07d8c268e9b0ac449946fd8dfa1d326e1c6270d31370613e82311b7f17f41004dbd8a6e23ca6ddc11517e11cee3e3873a9b3b11f46ce493380d218cc12b48e191c21b244994db98ec21f6e3ee87da9b6f17e433b4db58d5e1ac44664db38e761f1c3ef4db1846208026d7c06900ca2cb45f88dad81ea2ff2098c7450fb104b60968215026104d615b813497e72fcc07b8c229b571bf43b2413580d2019c05c81348f571f1c3d547cb8bee08dc30946ff8dfe1f2c2e54da9897a14726d3c75f0e8b1fa43a24da58c661a723a7c6ff0e9e082a6d1c7610e731f7439c47a78fe21e9a6d0cc17093e30526cfc5f10c251f163e387c4925b189c2ec42bb8eba0aea46dc8db0d9624b26cec0bd04311c8e07b8c048df71bec3914135890604d26cdc6330bb136663d387f10e69365e2ad85729b2b189c34d4d93827205ea33ec41b01d519e633e85cd0cf1364631682549b1f02c46c6c3b107d1362e2f989749b1317ec33d4d87858636161058d550eb9360e0b984c50a3536062e685d507a1033e1e28b9c818f033c10880c69aff08fc2fa86169a63297455086c71549280616782c7043127f63da876d8faa1db230cc23b0c3127ee0198d30861f0b74187495b847e18621ebc95b125a1adc46d43cf879e17441eb49f98b9a17541e6497f847a02c4066497982de147a4bac23f0c2d25ce4b9897512f20fc44bf49f7848218624fac2410c2d25de4bb89fd14020fc44fc497792ee27ec1f989f692ef0fdc1fe89f492e725c44bb83f312e525c61fb83fd12e135f625e851a9af717cc3084d798172120c15b8d7787d2175434e4d758fc61cf26b9c2d309a20ba237ac06f0e1a1bd43b682e89ae308c41684d6f8e1e35b63dd87969ad70b4c26c82e88e83060c02d46f98df21d026b4c55f06a5359e16982e9028e35963b887318f3e1cc26b1c41d0bb135862af85828e7f1f9439f4d479a8e1cfa6afc42106a51cbe397806e9abb00fc02d4d5b8be218526acc7e90f991dd63f187748e5b1cb43f287029aaf082c3a18d558fe21d3a6a9c04100fd34fe15b86271a7d354603f8d4f866206a26a6c7091a971f8c38a4d498fc61c926a3c7e50e2d35163db879f0e211cbe0a2870d0faa1cba6a1c4d30ae1350621985e70c9d34fe23e86d30d3934f61c585ae9a7705bc10c4d398562095a69bc2b10c66094a69ac38f010934ce0a48155005534c61af82f49a5f168c556c1770a4128366978aad0a662832697c5250a52283a696c525150d15160b7854506061472695c525096e136a0c9c1a103260862694c21d04b60af2693c4b70a0d259e10e822712cd) (q (ReplayFast.packedGroup 6 0xd47284f7986da16dc1cb4f778f1a354a69ec68d1a793dd609085b71ee73d0c3ea4f71836201da7b7c68115413db615b86a09ed7127c2dc83929ed3155c31d85849b3300fc381877700b2016c180822b1b313d9e39d87488e6f061439b84da9ecb10ac173479b869a160a39bc79b0e6d3d8e1a684549ec318246dc82bc9ebf129473c4f5d8f1a0e527adc033037213a403b82f908a216227acc68d096a37ca73cc38b1cf139de73b87009da316242c186291da13d5e2748d609ea701bc3858f530f0a0e527aac5630ac20f2c1e485d89ea700fc384870d0eea1c1402c83f905fd1ee61b787b907291e3638f878c9ea3044424447b98f06352c69647338b7a156c26985711e821ccc3dc4f4f8b7a3b8c3ea8f4d8e0e1e327a5c00b1e93026c3794f379e6e0c027a3c1830e5d3d1633384529ca313dc72841458e221c243988775060214b429281449e8304dc0a24ed586d23ce476a8f409e871de43c34f41807e1c0c3bb83010a5a357279fc5711e7b1ecc3ea4f3b8ae235140374f398faa378e6f1806e9e6f14a46ae44c185ba130425e802b06220c3c1c288da9e6b0e146c74e2985ba38a239ec73d1ad53cce1c2830e9e6310840994f2f8ed60b9a796c55f0b593cae38f87809e3f180478f4f29865627ea129c62d04a51cb639681449acb35940a24ec386e63b0a793c4bd0bb13c9620f841d1e193c8e2ad87209e4301041ba807c9e3f055c0ff4f1d8ab60cd276dc3211db538a61c38e289e37156c0d44ee781de3b9c0754f198446182278bc1cd1aa53c5639e82e89e271e7c3264f1187620f42787c42508463c3627084f30bb13c2e0e68e5f1a8e354a784c3f105fd3c1e0b984c502793c16265872e9e0702e41f6437786ee1c82780c2ad04a13bfe093812904313bf61a980ef0c6a094277dc3e107791d660a5802a8b971d642e54ee58aba06a2025c04b009a086270bc35d1dc904861b98e16823f048408f4ef99da60d4a6ccc16b1b3237d277bc01b02c13bd634684b49de70f8c1de4edd85ba3b72778c02d032e018a777c05304313bb615782509dd73a5403e4ee98abe357e0348d5e9dcf0abc7114ee589ee3a9a771c1831ab9372e6e580728ff30e1c3fc4d51826e3542770c50f0aa13b7e1b281bf006201da76ec55f1ca93aee2fb8eba9db70d742748e5a81030de408a80809db3135476bc06f1b97372c1744ed58e1601ba769c5631da315842ec4ecf8b0a0d4c31d840908813b360ad815f09ea0802765c301038a140c2d54ec98ef21e52763c3dd05fd397e2ae81371cbd3b1668c85d90ac60d4a761c55d06693b0616d835d06a53ade1ae8eb69d7f157c3924ea586f23a9275ec4eb06c206cc0cc85890aaa004c33586671d7708dc30a4eb9804a057a75bc4f71c813ad611b82009d670c046e48d529d63000c3974eaf83063a1472c805a9d5b108c2ec4eab86c215fc721c66b0cb6346472185d89d530ab47114ea78abe06cc2c14e459c8a01ba752c11500f93a8e33085d89d430d8474fc6670afd1f9638887090df2352c3f24e9d800601fa74dc35d063213dc72d4e998e1201ca74bc03509ee0be274acd4d00e53a4e15886330d41249e27389269a9f353c6824e918da219da747c37b039a3412746c337068a160a745c6031bd939be2058e6e9d1338740394e8785ce1dd43b44e8589aa0ba2741c4eb0b053a062fd86769cff1dd43804e7d86ba13a42c14e038d1a380a73dc6f9035139e63468484816f02cc05b802a9cef352c03e4e758bfe0f52739c137035139c6287830a9cdf123c21e4d5f8716357a736c5ff09f939ae6c7830c9cd339641744e67869a169a732c0f700e5398e3d187a89cc314cc02d4e5f839a06a272ec3c505cd38d627284f90bb1385e28283009bf700e402c4dd587ba1f9a392c3870e4934b601c807c9a530e1c1864d05807201fa67bc389009e0212635c05f061925c631982b104a1000608a8dd5000201f23fcc50f061d1fa602787668fcf010417f47e580fe000c0d447e386b6396a3eec36900d91f561b483968fa70b4c71a404785a6011a3e8c38f18d51f3e201897085cf0b4c17342e585a60b92174c2d305d10bf616a82fc86030b5418047cd8a4e34b217fc2d505fd1f1e14a8d288f5f33dc1b48d048ecf0e1c6fd475b8716385a3acc7670eb11d4e3ee875284171f7410547338eb61cca38fc75b0e3d0cd63f2833480171f9400547a58f8e1e923d1c7e90f99026e3f4809a8f3f1fa43f3479b8fd21e8a3c8c79f0ff11e3e3ea87ae8eff1f543c747798faa1de2390c7e30e411bc63f186f08efb1f8c3cd45cb8fa6172a3a9c7cf0b951d463e885ca88271e4420943358efe0cd2390c77d0669082e3a9820a8de71d44105409b8e42026a005c6f300151bde37b800a8de31bc40054d5386ea354a72dc02f05e908f6032823c9bdf0a846f748db877237c211fc23f11b519f6034867c81db01a407640e980d203a2077c06901dd03c603480f086270b74189430b85ba0c2a69ac0671a690216033808492cf08a44b340eb80d203aa1dec2df077901de032807685e70b6c179431185ba0c42186c2dd0619132617084c885e30b6c17842f985b60be217bc2db05ed0bd616d82f49caf0b6c72b4d8b8a92362a4fdc2db13f51eee1df84548f3b1eec3ce4e598ed61c0a72bc03506b60f2c27c82f89cab0e1c1a94d198832) (ReplayFast.packedGroup 6 0x1d1c3fd8185031241c42f4820b0076051c04c87310ded41c63278437106a0a0c0fa88a2a0df177429b8608a0db1a8c368893d0452419414288a30fda14dc0f48860a0cb01940e1813f03d2078443088930a6e3e260b48184901b096412f825b1282228c36986d11f12248c832893c8c470a54351906885130a5435189450c461fdc6d58289106a09748344289852a1a8c40689230512250412f9068a0d717a40fa506983d20af4112886085130a242279068901b0ae48338065091a1bac14481c320d241342288f89120e0ffc40646238c460784449506780d20d4419f857f0cd2364445a866720ce2344834c06900ca042c41a825d1c8d419e1a8833f03d6160a832c4031019418e3b2864ca0c301a41278255041a173430b505f8bc607ca0ffc5fd03fd417636f823b1ab5416e12d88a30bfa096c10288a2a0b320342008906a0af113c25a503b916a0964451806900ca250414785e90c4240ea82ac19702bd3e662f886108c47164435a86231f3140a60349028a0a7188412442ad855a095a828c2ad0b59413e010800f1d76256c0b0504d8042003c0b181e902c1412e03482771b2141263f78684835735d46a481ab034e0ccc00380dea08f378c1cc50458c461a1a821c5331b9541062fb903ca07f0aa41684d4f8e12352c38886f91a9d0b0e11282c3030936262288d811b1140f611b8616a077041c214864ea07308dc2fb81fea06f0dd4765503583661612819c6031b6140c63348584a05f1ce40c2502d8f6615ca815c7ef0e6940a6156824ea04f19c42c24005800a01fa812c2dd05be3f3a811c02d03f2066c0ad4103820606ea810c0ff00ed407e24d8398a03b144c6c9501b8cde176201ec41d090900ee01d803c9f8f0de47e341bb806206ea80cc5d91c4e0b847be41bb837601da80bc23503f940560208120a02717dc6f64e37801a38da808c01b1b060c3a807c4bd0a3140361b78039072e3d3402d500b8faa3d346ae4e7f807e357473f8120a0131be40d65007831e04e40ad500589ea138c2ec4fb989223ee23cdc33b0f350bde01782f6a0070cb41be83289e6f1e143c187870ed61dd43828f3705d140061b685b307311f9e1ba87e69fff0c6c1d384771ce139061aa8e409ffb157c1b08f7d1c7e0d4a78ccf191ae53fee2758ff986ca06fc6b04ecb8082352c3ba8ecb00fd3fde0af8013027607ec2ec41f19ad61dc437c87b709b204dc2ad8d671f4a15d40f882450c760a427fac3990f6615c27f9c4a107293fc61908e5a9adf0d5418a82f08fcf1dd46a580410fce01f41ec8d6e9d5f00e47574fef807e0c023ddc70b0ed601cc17380f30f7510ee173879708753fb627585809fd70d5418a82f29d130f146e74799887e3a243cc4fe988420f8405083bc9fcf0d6425383a69fcb19a42c04f45882a12947a2443d887a01ca7f1c3171c813bbe0288eee9fc30d7c17940cd80ba03327efc0010e113f762e0839c873712841cd4fdb80be031a7ecc415070a12127ebc08f06493f5601982f8807b00f43a74239855608e272ac2dd1ca93f4e01c836f0e2b1c546964fd1809e0e241864e71870e39c211cc23905a13f3e05883ea9def003477b4eed81de3bb40754fcd86b600bc17c4fcb86ea1f9a7e4c36f07293f1e08a8d2c9f6b0d6c1784f33889217ec3394e7788fa0adc34f4c7386c6040c03b4a1387d63ccc1f44a1187d225ca130ca1104c2264c12d899684c3284412e8261142527b67da89f10a5627b2514c1b31f05288601c8e7700b528765158a290a6228b24eac115048e275250cc36b092a0e52508c9951422099450c4a1798e6288450b825b143931ce6398a1904c6284a639c25f04ce28425e8ce6900b125de5e8811518e502be0c18976815702bc055802a9f8b0dbc03f4fc386de00e438a807e800335246a5837900013f0626e8d189f7f01047c24fbd816a00aa535c515062525b6301820292d70a5c0b48da292d325a4535896b07ee25b2535c3fb07f229d24b4ca6912d2100c5354fbb892a3ee61b5839a9f6f0dbc1cb4f199bce0e5a3f6c5e31e311bf637e87ec939714bc4e54fb58a6e14b45424fb38072016a54bc0f500e52a56028830e9523150430b497392e61f3c547ca8f07f20fd454a4a8f95220ffc54b47cf88021f3c1fd8a8e93d727ac7d98a7d0a6a2a1a7d9c5330a6e29fa4f5c9ef13e214c44f54fb187020e9a6b7c111090d10f66b7843c9f5f102c1b5833488af1c34385876d0f0a0b9c1ca83bf091a115a22ec0410601115e22b833b08b93eb624d839488831e5c2204fab8ad60ba27d4c2e70f2e10f27d3c0390deb341403e805b00b20a7c05286f49f4b156c0d64fa3807e0bfa7d0c49b078a37a27cfcde705cd368e1128da292eb1a7c34c820d0b9a18522c4c54d12e916062c0833d0b113e760bb851a9f37085c28e4171805605c410c4da383120b0e6d182c28c5318a431583529f330a843424f97801a006c0b14f95863a01243fc4d8b85b60d6c1a94d7f9b1635fc17b4f9389a63cea7c8c61d0d093e3e2f3822704ce07d215fc29b057d3e3614c82be9f170a1c6f64f898bfa37b27c3cf8713e227b429389ea9f0f3e1c29a852f14f53e1e542852914fd3e161b783970f1a01fa7c1c55f0b093e06313869c9eff0d641d34f2b822a1044795807c9b331c34385876d1ad636641744f7d882a3dee1c583529ca3))) (q (ReplayFast.packedGroup 6 0x271a17ec5f90a01010e2de85b305a63b5c0378dcf1bca135c266856b0e121c843ba83ab081e11843d182ff05fa1ea40218506a1e30da46cc50ef8b461212876c76b1ad543ae1b58d22a1d3132c76b50e787b216a428182fca1cb0f142208e5ca1c7168c2a750a38b66428a870c36d1f41437e1ec811108dd43761f5848aa1b73d0c3ab50d98f0a350286bcf1d0f093eee3c38fba93fb0ba44fe8574a1ab1dd445a50d38a7a0c4a1b9c55906e60cd2868c2ab0d3d433e0e285a8a033195c3319018a19b18d412a50cb861a0c4c287832ca193145c1895081878a126c84050c78f0a1dac17387870e0a1e0c3ba8369218b3e8c861c3f51e8d43061b48fa0a17f3bec2ec50bd89360e7285dc49115cd42e62878312a16f15642b950b58d2618e2859c5a3062542c63d187a91be91cf639e90a4a15f136441a50ad89b2134464250ab8d1a129437650a984ce04c2851c4d92145398e6d9860883fb0534119828303f9379e6f38e8482cb187c0b24d2785fa0bfc02182e905ce349c2f583c11cc5429e0cd818f043142962ad8e72a14715646ac50a1804a056a810c12903bf077c67b4d9386c640820aec19102b914462888d929d7303fc20d80ec955f157c55747238e462fc23acc1590eb12fce0088eb8968b01ac5a28bf296032c1c24c8b00a13f0cec1a68584a13b301407d8bfca1370ec41e64ac381ea2b0a1cdc36d0b720e6a56cc40d08162b6284cc36906d62c0284bc1b70ce2160284acde3072d424e57685b915dd424626a81371069409e0db90269dcb04dc7724ec586c23b12847c3610afe0d34229505f866e417a846c3731f45422e1b48f37807e3cda844c38d03b6157c7124377881615741bb5087807e0482842c19520e525064a0843ea1070db46064ead884a3ab2840c2e720ff379c1ce507d86d63e8283dc33b20f30d342c350778f0a3ee2389c06f06da1c4a83ac0150052056a839c1f900250d1619b83450b0d41c62e685d309fd41be3c38d40a0db02e410c5069851a038c1494e4f8cd23e02557c50f1c9d141628285b50d022aba833cddb0fa941961748de71a813ffe31d85809ed70df47ff4f2b86f23caa18ec36d1ed5088e0d9831c8263088c0984d89850e3622827cd7b209d418635c906e9bab0dd46ea47cf817e1f3a7adc3651eb53a0e0d98e82851314941445007805a401a22ec37508b9411614e90449fcf0dfc7f34a6b870e29aa548c5f5152137d62948df49ab33564174410386c6040a819c27b20653f860198fe09fab0d7c7ea496d846a25b27c5c5fd1f1508fe2f9823ea0bf0d142c2505b8aba06b282ccddb072d409e1b09026a0ab0804009504d85ba0d4a6edcde705d10c761b081a3005a13ac0098ea702be04e409d85810cce0c7400d8dda863b0c742908ebb0a9d376e0318ddb0aa9412e384806e885f10bc2b7446f881611ba46bc8d70b4d40f60169054a0770dbc7d04f198b7a3c62815c5bd072d08f6019823c9ec30c6472d4f5389520e9a7a3c03f00b13b1e1b48fee8203106c080845a9d5313546e54e9784821852737c36f1f59391e2658d609c830f147374e218ed21dcc6a587071f4d359622283529a830dac2488394979304dc26a8f46928b0b7c7104941865e0e5249ed0370e0124e61b685b3072d241e18f890692470da47a9490789e23902475c5ab0b520adc2b3847d0d391cce0c1873291a31c143c38fac916b00fc3ab48a3863e3dfa449c35d1d2d21f6017831905e521860c1900c906b3594174480d86f201f23fdc40b06ed1fde2de87d484ef09dc75445af870a0e2c28c45a98b5e0d142d44131a0be04c43f6476386ca01da3abc3711d8d1bde05880c88b3f167c2d283528c9f188432746238bca18842b6864c8bc701a40328589968a391a144c16d0b1e349a124c5df0a6a06961168608807721f401d81eb11a206944a0904b116a092412c825b04ba416c451883503663aec2fe8f8b1b12416449e424983d623440f08893052e07a44308225127200ec1448249127a14dc36382bd0b121d842b4873920c9092614481a5128207ac46881e910c2089449c81e1112600ec0328021001e17c475d861102c2148c0e185690b121ad412489448b130a5c03382bd17921d8c0e687c50b850a260d2894103d623440f08893052e24e40f4886100760d441a3828511460a2449e8249128a16b435a859118cd0a2611285370bc61b1c7b0424980760d441a385f11ab618441068d950b56150447541a583d623440f08893052e07a44308225127200ec1a8833f00ca18ec360857f034a0af43b0875d0ebe1f6c3f7879f20de37bc49e89451d761d34826903b038506961a8833f0c7615fc0f588d103d22184112893903c2224c01d825904be099c45a88a30e9a3aec4a2893d1bde40ac832403b80ca1a8c833803b116a1d344a2887d209625040f481eb03c22184468889312721b9c1128169053637bc3f987f70e7236ac83482590386418409f8523030900ee01d88d103d621f201dc03b10f902662fa8588807724e483380650512203431187610e7200ec0e1813f209a07a40f08861112608940b49065030a24f429190408077419c144880d0c461d743ab82950ec21d1c3ed873920da250431082490ebe1e7c35181e903c22184449822502d20694837893d0dae248c6a089070bea00ec291903d114617a4838403b8e72) (q (ReplayFast.packedGroup 6 0x352c8a3c7831f59442e1ae8317221545161b08edca287076c1c7855f0b55450603a810ea27f06dc0cc84eb1fda0a1c009513d86c23b443358580a203139c7624d4580de3514880513b8c2e25ca89cc9c716693dbe2598f6ea26f378c80051358986146a898c6010bb1440e2789130a03f1edc3c5901e9e7b3cf488151339f4232d2209c75508253f062738fc09c9313ac2b0815f02721484724497992f2403c6c1815e9e7f15642d98f3ea0ef3ebc83b47b381121eca898c03506b60bd2896c5b70e2544ae1958eb6a23f12941e7508f8cce423a85bc03f0f0a1e0c3c3876b0eea1c141748ec700b6132c281817d0a9d1ece88f912b18050c7618e87b3216d44ae4918b2c9f773eec45a512983ca0212890cd1906b6129422986eb07921a2c2ec511f81162b12885c4e905e144264918b32a1e3370c544501b848e406a73fc1831cfd433e0218bfe824f049c6464ff58ab6134c2de8ff49f771de47dd50c390e2050c43f501b826e416a7ffc7b322013c5678a8ee49e6312445a94ed7852641a408343938b820e4a4cbc41506c212944cb4a878b6e42524cbc66721e5197e32f901a9327264c12782609327264c07789971c46099c4ce49ef8aee114a4f6ced717690cce4f68a87150614bc4f740dd8e2e1c646a5876b0e0a1e0c1748e61072d036606c80dd000e0ccc0d64ee19e6203ba70ec195031a0862652cc45181131fe17484cb0b013116622809318fe430c6e74c7fa18a2e54601806f0e1a1db417484cb0e161e146e783bf1f921234847866706de01bc38587851fe6303a0bac369072905c60b88175043131165ca8ca5158a01bc386876d05d2132c38287090eea373c7d98fff02fa38746228ee1180131167d9817d188a0c6c63f4ca5994a2b248678ca500de1c343b682e909961c1438487751b9e43147ff8c3d21e20d8487fc3c5189143c60378e1d18a2157c7538725182a071409b8d4ea19f2e6c652d0c5172a32948678ca520762b2a867c06f0e161e147e4848d06de1c343b682e90996373c1df908f0cce3fcc56850c58086302a841c0f700014136037870b0f0a3fcc6635003a0064134194507f86fe128c8854fff86ea4312647cc2d0932323a06fc32f0662037c00381ac9e1306dc2c0866d1da13b5e07d8bae9d3b06dc7f24be986da2fa2726c4cb1c9938762ae90fe994b373c6f5836f2241250653986c1149d1f4e290854e8f0341fc17444cd9ffe2502215c7831fe5010e02180930086022c2669083099a0b4c3e9806f1b9e271c5dc87091c3a33142ad910906de3a743ba8cc70f0237940e28409091a10ac8738cb3194e35e41c3868d090a16b41f08351067a3292266c0430126010c0458c03099a44ba693c503219d13360218f9500de373c384870b0eea1e142668fc921ce3002266cf950b1613325d9c2ab0b5918962ac90fe899b148c037870d0eda1c243ba87110df23b5c2668e1d1b9e0b4c5d983690ab637943c083f11e12349c00186250359439e1f88fcaa1970abc0754ecb86ea0e2c7654c8583aa3212841c7d3189938e66a981c5224536660888f20990b076410c456b9aa6163c22e4043958a1f4c021404783063d02021cc09008602340238043033201bc3848ed7099615ac63fc5510a061dd46a58b951d1e1174606850f180115ae037870d0e0a1c243ba8dcf06362e546008d990ad63002023cc8500860234021806f1dae132c38687050e12352c0238bad1d1e00e46448d9900b631fc0be8ee0990b011c6424043808638e2729cca91dfd38e63e98c089af3118465d4ca9809e063428b8e52994b4064879412789964212021cc03223e049c6bc8ae1194a076c2ad836905a601bc79c8de50e1216fc021848d0eea1c845778ae708121a348738e78994b049c4e38aec8a23183c77f41279af201bc29189c721e2011c88f8c7f0332049a026c04d0a21328e07a912c824f271c654806f0e161e14386876d1dae132c17184611cba42341928c0f194a328c2a885550eb604a40938e38a03b420c6f24d79a23e013c1c48ed70996271c02382e322520664895901d19ee44bc28790cb0b52153c05c82b7090635e4097860f023d44be4e38c0ca25b091c7d2800701b144ae4e381db181944a6027838905c632240ed850f1a6a432c2d484610906320a893d0c70fa9449636e8ebaa2470b340f7512187fe379288fc06b012944763ba8fa2a237109c1a9508ba1161f52842c1af210944663c5893893fb13644fe439389320e4a88bd0c7127135de2878e71152a169c46b8d76a16f190485b5115835e07ba889cd4f00dd44463008dec86230124188510f9dde0f9418949339266315a38ac0390e293b8618d8ee0a21b0f1461f510b882a1f9a884c5bf220942de2d890b69b330dd46cc5107860625ca882c36f212943de1c3850f21ee2a5474c8192a20715642d98572a20315642d98570a1ff0dec87ec1cd0fcb1f940374f1b9d5a03c274ec36f00de1c4438486f91a963a7478d4f9f9f3e0e5a87dc7190ef2375287cce2312e21baa87bc3870a1e1fe42a98a9500a6183c10c8e9983b21a3c2d441ab848e03d40d58e988197083c06550f586ae12a47d850f388a611641df80f31b99430e1e28c049ea70d5c7a9508d8b7e384a4e3c5b30e2515ae861908c89af091c0d5446186d6103e24a8de487570da46f24271854a09c471142ff8a6a) (ReplayFast.packedGroup 6 0x18be3178dc30b0943c62c586a30b6a1a04878475780821d5a8e0c449079946fe0cc8012a01304dc26c855b1ad627f46b3877104c640228ded0370e1135366a6880ca35b14ac4774e459c8a1d02889c1372225461e6a587831a8143267ef806ea1530d5c8544ef99d1e1c5c38c876b0e0a3be41745079a18a30da6a3ce5f1a8e3a3a77cc5291f653b8624d8ffe9d9307147e249d38ece003418b8e71067a159c17982f5076213b24dcc29f014a1d3a06bc0d71f4926be2798ef8930f26dc4dc83f313810bae17583ce906326c44c38537135d1aee35d89c1106226fa35dc6bb13a61afc4e746bb8d8a1aea720c2db067216142804dff85561a72391c723165928e63188d62831f00b40c74a33870a0c9a518c36f230d26664cc8a31146628e2518c439086e28c2519c4351465063e0c78a7e98db31b465980f716a92d0e62e80f71685161e19c834b0b0d0be61ae82f8868b0d144e89079091131a6413882900552aae4db85e1138128162b691ad0b851f363e68a04955312546ff40f9984203e45fb49d1866e0cec244482b905620fa4e1c053070e432235dc6bb13a120c635c89c2905720ac1fe8830950b2d548b78c9a950703d46344a7f8272057a53ec3390692115253dc7b315c1283611a80c894130c4418683871b0527365aa8c6d01ea32424e1c9d30d8a270a4cacc6d1922091c4ca49a3935e268c4d889b50d5a31e24e5c5e3104d26364e689cb131a14ac4c749cb8a6e272a4e6c991139e14b44e6499d937604aa3e6c7cd150a14c45414985899626744c24a0594fe29ec2958a7c93773b84074499d8a6a14c4433498590d2254c299893e930728145068aab14122aa24c0c439086e2412232c98108ca26e423589c488cb119c23289ba9303260c4c08463130926664cd899d086626623abce411d921d5a8ddc7d523733d0c7e54de79bce28628d0c12319ed20d626a8183106927be1b18f5513de3f52090c041024216dc8d051b587b20d3473c4eb380820dd475951b38c2235ec2f8857e84670dbc3b4876d1a961dd43c38f211f9611941ca414d829a08ca8a9c449079d177e2ef85310c1118be3178698a013156c804511b878a454c7d04d6980ce0e3c6b44f63867a3d8a856c44f050219e2789cf130fb13c0e23c8f028ba7175c2e98426954f091c6344a0b85c642b48d98cc2898f00a409e85d70ba6131c88d4a098a5a2822503c2dd236928165028aa7140e149c5054aa78a6a14bc5534a058a6e14ac2988a04a36746cc64384d5193946de29291aea36b0df41a951b389a2134c63e45438a8637128d7c58d235d0c2646d802b061202ec1f651b18b2246be34285c5235b1f143fa4c79985a091c63c51ab8286306277cc2db1e4a3be28d3cf250f3537366e6870b1b0e469a8d4cf210f1a05d28d3c78502e946962af838b1d81468e3c58faca1b31c2c86c51a19e863eda7ffcfff2001467e713847aa33b1f9c873c34d206d42a6251837f074d361e87387088ecb0ed41d980ee8ca71b0412f82bd0eca188a328c535028642a2119c23303fd172632885c90ca50b16112816b1b0d0b063688dc2840f0b1410382c0857f08746ee82bea2fb0e0c1d343a3874612aa8b3c02f22f93e361ae9166951f00bc18c804900c506461138f8c809b064402647cf8f9e2a3a761c2d51d854636271918c954b17bc552517786ca45da7f6c1b31fd9418611690609b6b0dd46da4efd80d23bf28cdc7050eda398417451998c5e0d4a4a0c94114ed465e34485a6a32b17fc1e850e78eea439a88ec0410d1a0e2c759c5ad0b4e07142818eb29ccf1a3473c838b1ccd37561b78dd4a1b7119488e437186e200fc24a90daa327129c6124e3387320efc71951918e121c343ba876d08ba1494174419f863201240cf84f11c1239ae7b082f7066e39aa880c4dd22011e5e1748797087d463e0199156a31b04ec8c5c51522d14626394811ca30f0e5c7a68dfaa30b0c5c87b472d8e5a3eca8c1c767001a455a27ec5d709f906fe0df85829f63169c46b8e3e8b9f175c2e783d09b1b0c6c7d84a95952a3632236c67f08d92fd65fa8c32a303098460e497792ee34028bfca2d144610044b251358b3a05dc89a517d9ec20c6402484c11cd9436e86d83949bab12541ca8f431ba912fe0178e5b05e617fc25f84fca2f70ec418651799eaa362a793c41d083e0d341c5868d1f06160c2d386611e4d38c6718847aa2ef07048bac6691f0545ce2538fb09cdb3d84736887ca2e30db47d641bb81fa06ea7a2c3611e8913160b984c50a3945be0458ca49e2317d4788516d8a6e1fb28b5c23b0be61b8c30a50a98d7a42a2858c1f31ece061a552c22103ed297e25b90b094bb297452f8a590d6a2a9252fc6b30d96297a52ec6c70d8a1ab452e51698ac21322065c2170195459e7868f609ba3105473c8dd10eb511ee16d835b1ef911d623d847506a502d61b086671f05028e1dc80b501453dc60188f70901b00e440651658bea18527b9cf731d8d458e15582a50c7145862de8f93066242528afc04f07120c3a772cd471dc934161b78d049c4b0e2c712515d836606642758012a2b7157c1b08f7ca293452403f4145828a3ce28acc7bf1fe6170a8abc35d09d20c5c17a44579b9601bc0798456a2ab0d74274857ea2a70cbc7d451518b7a42528a7c0f300e545361c88094a29707342ae87e4a293)))) (q (q (ReplayFast.packedGroup 6 0x13ac2bb85790bf234644d08e55134526864d0851c934735f44d0c0cb12d10dc61b8803109ee13ac222cc35071b329459e43838cce13ac2bb8579236613ac27181550cce11d400a800f0aee11341c1838d0892111432d83330022138c2758307077a4012183c3071f360fb21c6c5af1af60cca1c1c44f08ea199c338813102b200c4275857b0bf20e0c6c88c2704c247341c6438380220e0a1c6cd91139a268a1c1c44f088a19c4773437188ea005400785770af20dc48be838308990dc633384eb1af611d4016815513420e3c1c68389201e0ccc6268c41159e0dc462f49a1802a003c27185770af217e468c835288eb17e42bc857709d613dc007802d09c6346480142c18cce13ac2bb8579236504c6098862702b200b40aa8031002a003c27184f709d615dc2bc857b0bf2132c802847505821a4421189a1239234646d28677051600c408349a18cd2199c36a810d1a6e098460e896d8b12372c598469186a639541c083268583189c01880110b42370c7b686a11d2619a433386d51e3625b4086858904c2263466982c116cd11d651c91f314660d4a160c6670cd2189c01880111eda3a4c78d85891b9504c6160862702b2055427184eb0aee15e42bd85f902624012160c62709c615dc2bc85f905821a5c34689f0858315dc2bc815509c613ac2bd85f908ea168419982c11b2a0aac51745a18da2367c1068d9488eb005400785af14720d4a160c6910daa199c33485770af20054007847509d6309c87c8159006215ec08782608263189c0188011027e04c41608dc31eda1a8474986a30cd2199c36a8f1b12da04342c48333148904c60188015001e04fc52086a30cd2199c34786d50da229242d08e2306a6108c0868589136209844d088310261292609f833303de167c211810d1a6e1624522c9b104c204c44d04a418c4e27c46ff8a2f856a07ba4f9c00f001a0e1c18683b71db927c67c08015001e1a6c51c8f7a936b18ac8f8497f9e4a0d7417a496fa22a480c33d451f93e2279c1fe89e88987147428f84c30d2e0e2c2d6496d84261a3c28d48ff807623cc29888f88fdb01240bc851c8dd30c5c73846758fe240fa327c4b70ea5177e31385f10da219d20ffc6bf03fd14d611485df1b72488221bd09d165910ce316867a84bb09741328a448317398c0c54283811a1eca103cddd040d09de05282990e9d061e11581871ece2a92129c1f3238634aa0ffc4330b9107f636082bc829b1fb43f08dab0f8d01765458a510452094c524805d0fbe1cec47f8235145e0a0c12c8f1f15020534546826904be26d45268ded03fa405c2e689f3027e14d47c48f011481053611a82591e3e2a041148f8b029a07fc4da89f3027e097429a8276850728bc1298a4911fe2a2c53c8283050a3a2c4b74283945e2a2c1298a4900ba1f643cf8a5114f21b2454686e90bba30b41398283149a26d421b864e91ff381453c405d94f2488c5288a790d920ff4533890111fe08d44b6805d13e60924540814b02b2479202ec3f700ba29b24b7c3fd14cd094e5458a7914a21b2412983f714da100c4b7906b13e6017602e897ea0d72a2c8b68a8884a72a2c5288a7904a61b243f08dab040d094e1328267136a2a341fe8a6707ee11442fd906a81c7038c1578252829b0a140a65223880625ba835c3d1076229b23a3c74720d5488614b82bc84ef3e2452682771481487e0b58188a1633bbc189404b809602122f6c5ed028642c2110c22103e948762d381770b59486e1ae84f70b05486653989e90a5a29c290bc4c50a3a0b8401551a58abe169a7c9c55b1f25411e1b089451a3235a254fd1a51ad1143624983c50875132624d84c186de379220cc36f208d0d3e54e8a9f0d7a295a187c35b10fa0f241e58f6100920c64017834f083213042ec42f186fa0c6c7bf401b86b6105c20c84ed05e20f2c1a1834d1a321434264801b061d389e68c83c91c4e362a90ac211041a04ca909c5770af20d4a8d2c417069e0d0c8804f259e4a4692908c415094a3744229520f88464012906d2090b09465e2ad85708b0f48240de858689df0d2c17082df068213bc29e91970bb1482e32a86611289482632e866d1289481e07e81b504791e5e2c285830c76132c3cb5205855204ca901c1b303dd48061aa82f0a3ef157c1ac91b29ed31e4c19a8f69087d1d8e0dc8762a33700fc02d852d1d8d43f66b687891a81439e1198c251e770e2c3b490e723ed3be62ac836f21f91c7629685291e750dee747871d0f7a1c6401c855d039a0dec77c919b0b3147fe7aa8ea09dcb07347728fc4a3fb1a3461251fb9e421e343fb51f98db21a6a13fc27f05a147de3b4876d0fce1e1c2468174a3eb0f8418951f386fe10741a951f1876e40128f7c3591ac147b67348fb280a7014c28b830ea3d70ecc1e851e989963a828f3c49b1bc9479605580c8a3c70c848814e2d8ab638b28f0c2cd0dcd477e2de8860888f112c22384511c5d47762af90269fbb127c7ee51db8a5a1f528ecc6490f31475e1968fd0a3ab19742ec51d386d6301a6b2c55f095a389425a4d578532355c8e3444d889a35928e8c2b50c4e3e046ca867722b619d28e7c6d11f01473611d8612a39708ec3719164a3930aac71f51c78bd2099c0f94eb58bee3ad27dec0e3010604b205dc0bb1f7947160558a0ca3871e943a44a138762284a129c27904a5) (q (ReplayFast.packedGroup 6 0x33b616d82df07a52a361a4802701de2a340754cd38bf60b6c16f83cc98cf27c460746b78d6e1b2c35a893493cf319c4f3892a98cf1b2c364895298b72414497840107e6202c81289148d6f255c35b892a98ab238c35988d894cb0b7c16e8a64987f180428045b18f4e16c46fa4c358bea0f32421c2e105b617cc28046bd981e0d2419c82db05be210c22d86bd108230762fa83d297eb0fd448d46a592a6255c35289548d5f1abc4a94bb3921a0ffc409496f805200542fc896e970709f46b84b6786960d0459dc2a717652b460f385ac959f079c2d5487f8ada21fa566c339002a07ac03b4acb910a1ae44404a8d88fa36924c2d0c310a125b64c2896c95172fd45994a898bf60f4a540c05706491aae355895f0d6e24c2355c6c30d5624d253cc3f3122929b62fd91c094cf0fec3ff4a6588ee0f9a4d0c94b0a6224da297c9a10a5e254a531c5250a52219a528c6271289293610e91c6949317cc27f452f8a5e219a4f9c9f312ae254c35888d8948b219c0a188a4948301bc3858db494730d2c1a4823b22c60b424f8c9f112aa254c35e88d894670b6c5ff4a2f91d223f435f88f6944712346f2488991122204356888493e727cc35a86c712b9281e50386b50d82257a503c9570d5625524f9c8e30d5a23724f8c9f111be1ae446e49f18d8e1b044ac49e78d8e24ba4dac905074a2392414c833074a20a213ac34904e915ae6a587750ad526be8de806e9347329467649a18a5614b4434496f8bfa0582455c89d04c622aa4b6c93b10c614dc49f493390ea096c438483190e221cc13188869007237440183fb11951a5681b87828d233734039462b86960ce40db920c8b5f08b40c5457785ba0b6c191450d91be229c12d88c28a0b241448784bf85be0b7420183f7100e3f3c481447385b60f3a232c3a1123a0fd440a43a187e61004404439f86ba26ba062c0a501890dfe19e84be86fb01a420d914486e31db43c3817484eb009c075827501e10d9e1e783bc826304c4776430786b240d2160cf690f0905de34a8f2c8263028480240cb860e032c36f857702ee003c00a857906ce0e841a989b5074a195480283b31fb625ca065c4cb0af615dc27b82c102ee032c00780150af20d9c1d08353060e19a40ac803108e604346c8826112da2d8a065c4eb09ee00b40bb80cb011a0cb2065c37f06fa0c1c32a866902ee0b040ac802d02aa00c400a800f09ee15dc2bc857b0bf210dc08780730e1e35b404a83a11d9e0efc065896f1e024602065c177006200b404a83a507420b041838669021e10dc1b8813102aa138c27585770dbe079c4c68f2d073e146c18180cb12e50dfe2658dcb05820c1c3348031002203cc2c484731dcd0df618386550cd20b04018801109ee132c619900506fe372a1b8c371060e19a416084f709d6132c61a89331b950dc601884eb16790c1e1b882c10af20054007836702ee0e84265857706fa0d4c1838dcb006211cc391437d86ce05dc1d08015001e15dc2bc835308e613dc160830717ea15e400a800f0aee0d4c2048367181e0df431d8c330f32124c64c430786ce0df427b803116660b041b38307026200c42d78505136a14345c1808d0e46041c09684648a0b303c1b38177058204c40168031002a003c27b84eb0aee15e43488a07201e143428245af88e616ba282cb83171214145ba45af86ce05dc0078577002a15e41d083528a1b303c018863b1676102c28644758816124c21d437d802a003c2bb857906f911ce315920e87270dac1c943a398ba126462a430785820c1c257439f874614621b3c177005a13dc275832c860f05dc0168015001e003427b84eb0aee15e42d7832d073e0d4c1948473062505de018815505820c1c1b8817706ce13ac2bb85790b5e11d20bbc15506e20c1c160803102ee0d9e33486dd06cd0dfe079858908463b9a1b3c10f086e20c20bbc17709ee0dfc618815506e204c427184eb0aee15e41b383a30a3211d68d9833287470e042da437f89960ba43b487750aee13ac160830702620dfc23a83a30b6b48746d485a686ff0dc40168c0d06fe2b448788acc86ff05dc1b8813106fe16d45448681180d0dfe1b88c5318ce0d9c8438c4682ef0c1c160837f0af6055418383710dc21b7419981ef09c613ac7ce817708ea36a21bfc39109550df68f9837f0c5240121b8c4eb18110d9e007800d0aee15e4503837d13450c1e01684f709d604fc2bc84cb060e0dc45678c4d22fa0e9c1b38c3517423884174451fa3361f5223ac00f0aee15e44f98e550c5640121f6c6df23990c1e16084f709d615dc2bc857b0bf20f3c18386172366084432a900506e20fb451190ff18610fb600a800f00220e9c8f9834306fa0fb41de437189ee0b041e7857b06e230141e28a2286e330cc24d8a26860f13dc16083cf02aa13ac2bc83330a0626841b8830708ea147a2d7c015001e138c27585770af216bc1a986291363107480249a3936a0c3228fc3cf1866147c24d8a730a6e29d223ac02d0582003c2bc84cb05d21da43b687750f0e0f145658f791d8e286462d8c3f18aa27cc76e8383883e40121b8c3cf06e230c2183c30713cd0dc628f90ff060f298c29b8a648583055423a82c106e20ccc27185f90af213ac68c800f0aee00541a985af060e0e0a4d0c3a706fa0e04807438382aa11d4160837106660e0c016800f09c6) (ReplayFast.packedGroup 6 0x17fc44f88e504ce07d2293c52305c20b742fc85270a5d23562fe85d8913b227428248c58c4e17c474848c38fb6334c35348ab91960fc446447c784b61f1c6108c290eba16cc82448a993ce233c46e86c511b11a963528d9487fb12fc282902507f9227649783f112390ff61fe8a788d670b8416f86650d66176244dc58910591ace1a480270c5a195c07785888d5f1abc35986ad125d1abe357892a91330b6c16f8a6c84731b5411c43d58bf60f52427c5fb14a10f5616d82df08a20f52297c2e105be14bc4b685190bf224b23a1c6ad0d8a24d228cc2e105ba213428c459588ce1d0c4ab44678b2216544a4446388be119c231884f045e247a216c42d0e4121fe3d3858d1be921ee4a983f3123521d6488856d121920ce0ab88328d870d2c19c857f1e3e1612297c52f10ca252429b894a8a1b1b0c286487190d615b4433484d86960054011801d0682009c16e921d242e169a293cdc50a4d20ce17082db187d202e17082df2261202643a826710e11b0e36188aa843f087c48d4549927e203c1fd89168a4f15244a48527127515264d085250a5624fa0a7c549029d12fe28284bf08020ffc49744bf901612fc40a46a7906620243538806906720cc35383f9120920ce48a83ff12051ea641987a9122a100c48e4833901620541fb88088fb70d2416f834105ba0f9c1f580b9091108be16f82dd01720fba113c22f044e23723d4c3fb07f224ba353c3f507e2202a11fc23f03ee237a0c3c1f7030e257a0a7c34b06720b8416d86a70be6053c2c284fa8f4b221c43f88808f43163c692474f852a194a3a4c0ad24091bfe11686fe8e87163c4a746c384ce097c44d4209844a1b0c3b086bd0412230437fc1891b66418235ec2250d790826112820902d607f412f88b88d871f6c39c9061031205ac4a546bd852a097c0fe46b78a4607dc35182e105ba2ab429d858b11da281434246a9852a097c15e46a785c20b6c52442a1854246c2352c48d0d6d12fe1fe84be83eb17bc0fa4683836e40c231ec049141117b62788fe28b770e047bf45b18dc242b20eec35d1ead01360ee804c87db17c41f64053870e014a0fbc63b03ed161e12c89928a870dd488e4529870e35da26dc33b1e4d116e108910e86e712946e842a585aa0dca13bc1eb110d098e17082dd0a85094e02f8324843f0fec40941f7981e07dc13b81eb159507de13b823b030e0b8416e81f714720b4410982ab054a2d9c4a28ebb1152231429085db0be6098c4808dd3043d07de0fb82770476061c1a5834104b2116c3558dd30a82151c75d86150bb6173410f82ab159e47e210fc95710da253c4a388a90ada087c0a1825288b709dc13fc1eb10ed07de6078a2f04ee08ec607818703ee0aac1a5834905be0d0416e827f0c323f3c30a85410b9a37fc34d84870b5602b4642427f84ee08ec8b282770476303c0c381f705560b4431583490672114c26d892b0a522604419827f08b514a662c856d0b7624942a38c5689b71afc5d94277847e303c26d8c67047e14a444e85e911b2231c3558dd30a8e148c2a0885711a6235410f814302d615b413b45299d76319a26dc8cf0d7e2362239c2db05be30d222dc87b0d7e22020fbc9570d7e24d20f9c401102d061e0c38c0f0cfe1a9435686a712b1061e6078029002a116c239843903e63aec0fb88a70bde18648b58523030e23f20fbcc0f08e610e40f985e70d4e116c01480150c3245ac29188f7030f374c2a08161030d07ce48886a71219061e607818712862554453886b129a087c0a1858d1bea1ea43a281f6830f19fc1a0834b0b4e1a9c30e88a51276219c4a4821f028612dc0b58187204a246c1d486ff0e861e840f9864309b5061e452821f10262a940c38c1b0e861a0c060874e88e711cc35386a9125511ce4aa86b31261116e11f8c0f11be1a9c46c423f981e08fc33f8a06847f0ae4607823f13e1112e6cd88c2847f08fc607844b1a5623f42a386aa889708fc60789431a56255421c89110bd623f43558dd30a4615044358ebb129a08940b588a7096e050c0c287370b621cd221cc2db05be307215dc52902d6096c2f6423f981e34ac11f843908b60aec2258c0f0d820b8416e8a07121a24ec5328d2f0bce23dc48d89491ba60ea453184b710ce3aec4528143149a1d0c3a486ff0f4a18f426d444b981e1b042f98e97140e24344098a6517e908fe22d8c0f047e112c5038c0f0d8239dc47b83410d561504475444b9a56303a11fcc0f047e34aa15dc2db05be17d422586bd079909de25b8736847f116c60786c105c20b7c5038899109a299414b891b015211cc49d823f0be6219c74b8d9b044a05a440988bd04be09dc15d4473981e1b0447b8dd310ce3aec1128169114a050c6ab444b85b60b7c2258c3488b7303c15c89f08873303c15c89f101e6303c3608029002a116c2398ebb0b0e1b0c2a3854d1276058448688a510ce050c21c8c168d87303c36088f68b0f03cc22d84730b0e1aac47345879d7603cc22d847304d2303c36182b91302308c62b8587051d1aae16d82dd074a0c8a2c3ca33181e0b8416f86ab1b3617cc49284d109aa31642c38c1691cf303c36188e911ca24044fb8a65100a0fd44734c5585b60b7c30183d48d6f1adc62a4d958d6e233a6b8c5f114a1116e1a4833905b60b7c60e845a9a5734ac4aa86cb126134ae36086c31255))) (q (q (ReplayFast.packedGroup 6 0x3c0c41740f9829a16c4246814f05b60b7412e8c0f0dba196432b80f90b12022404785c9064d09760a7814d0c5a1734150808505161a8c16d915306960ce41708023068209744f985bf0b721aac2a085a718ca390c25a428b8d460d2c16d834105ba0a2c0f481e113e616b4355854718a2150419286150b2a015c10d888f10a62254446888b0576225a145c5e10516308207cc6590cae03e4624425d805200544ab88a511b2097448685ef057e1a8c4f98dd30d56151c28c816117f5053622a814d0b1d170e014801502c217844c28c10829b11542e182a1010a053c35185f7109a251429185fb0cc60534297808b0c570d2c1a082dd019e3acc88645f78b86053c16d82dd0bee085c10989450cc60c940428027011618164ce8289095917de17082dd0a4211542fb85f9128917de302814e8b8716c42e185f7181d181616d82dd06460c94030854e8bef0b8416f866504a9170e22a82a1010a27ca2d8c349004e0b8416f85b10cca3b9a2d8c349004e03bc31684550b1f0a8404289f3181d11562f88944854307ac04284550dc20a840f58889181d115619c801500ee07b483a82fd130a11522bbc08b064911568628b48810b0ce40148015003a0d04313824908e6148c2bb84550b8634fc2c785b100ee08b40b181ed03ce26140428ca51691163e2e18d3f0da611542bb86270492009c2c782590bc219e469b844f0cf9163e2e186d30c4e115412485f70c0a2a342c746058b861b4c82b45f78b861b4c60785770c4e3ccc5328c29184216fc48685df0b7e21ea2e4c2dd172a3f2460090b71589170e2e484550c4e09242e181ed12e22ff42f0c93310e517260a784730b86153417082df03da22a43328c0e8b8735c42e48591181e115431382490aee41d417e898505c20b7c42785c28b9329442fd85770bbe172460788a9047308e425f45c988aa0b7417085770bbe11cc313824920ea0bf42a78d2f0daa07ba17ec2e105b60bf22e1c65f1b42316a2c7cd39051511562bb86270b86115403a81e9128a25bc0e144558b86163c36886d3029e0b6c16e84550bf60c9402f84be84cb099412d8822829b228448788b1029a232222ac6d30aee189c1a4833905b60b7c33d83d308a9170e2c7859185c20b7c332458f9ae2303c2bb814f03d6163c454425d84ba23622c7c1e90c4e25144b782e105b60b7c16e8325011e12d432f81c28aef0d2c19c82e100460d04315822d2416390c4628583181e07ac25a88a88a5f0b7416d83248a4f0b6c16e82528a33291449d44738aee053a219c5e9149a1bf432643ab9012221a150c027069217c417082df0bb218b4077802306960d0419c8e4324122b340f58589103d0a261a482df06820b7486e427f8d5e25743a1895684e722a43768c0e84d3078c2d642678fb61212131c87110c5092617082df11a908a61a5833903d6160c33c41ff9b4e3e3a0fec2db05be39d20fac5dd04523c4c304414f83ea23a413f88c711ee1b2c607814f0dd61bb42f8890105360d0419c83a705c20b7c90586650bb2186c3168657115e1f1c44f90131185053e13f81f511d2231c47b86cb181e0d2c19c82e105be07f447e86ef049215a42bf814f0be6216c6cd8225115e097c354875f0f3e07fc2e488e5085211ca124c27f03ea23a446388f70d96303c0fe86ef11fa0b8416d82df0492053c2f984fb1086216c6cd85230a7604fc11288af11e21aa40b5902f0ec109260fe827f03ea23a446388f70d96303c37788fd05c200a400a82df05ba23b42b6824910b60894299826311e234bc44882970ca622bc6cd85f70c1610ca131c8ed11ee216c299834b0682140c2a8887703c222442d587a0849307f447e88f70ada09fc0fa88e9118e1b2c60786ef04c623c429281e511220a242c787a70f7e170a0fec27f118e07d447488f70d96303c36888fb05c20b7c52886650bfa149c44f814d12e222ba0fac1f503d221da0fac8f7091a0b7442d81f511f6092447e81f70d461b8c36b88c71202089430e829b03fa146442688f10b1a14b40b591af1f2234240ba87f30fea1e1439c87c50ed606146b585c283fb07d447d824911fa07dc37188c70dae240414d861d10b623dc11286a304ce07f43ae87ef1bde1a14448858d0d6e23c2133c8f710b6092447e81f511f607dc37188c70dae240430e829b04ce227c30785230d4612341a58029002a00741a0802705ba096413490390d8621dc634815700ea23b42a8856d0d6e16b4448859105422e4c1d58d0c84cf08942f482671bba07f2124c1f511f623dc36e8c0f1ae2240435a827f118d07d642d88f700520054302853703ea1554476827311fa092460786c70d5a231c48082ab170610ce44f81612355092647b86a30da6092448085190fae21fc478427391da23dc29b834b067218ec0fb90610ada15fc3f08dab08661b6c46386510d7a227c43b88af04e625c2219c8f71202146442688f10b1a34920fac1f511ee303c0fb86ad11fa2404116c5f914a107d647b885b03ea231c37086db11fa240483087d70fde37bc0f3889083eb1a8c42d822d11ee14dc17082df03ea23f42fc86d312020a6c29787e11b560af490585d90cae10cc44f883310ed10ce12c85f904b622bc43b857b086514be30485e1113223920fac2b9045a181447b82e105be18ec83086e70fb21f843a28dab0d7a22bc3198d9b1016) (ReplayFast.packedGroup 6 0x53c2a58523002a08fc351807510ae215412f81f480eb1774419856902ae180403b80850a46005411f86a3034a1f643cf864d04b20812014c077010a053c2a3801d05c218042a585230696390409f8077029e005411f86ef0dce299411786a305b60b741928057110a0e8448885dd01f1007603b814f002a08fc04285470dde1b9c117853d0a96090c03a801d02ce25c200ec077002a08fc042814f0a9614f42a386ef0dce08bc532824300ea007417082df1b36139c23e8029075605840a78187184100a6319814312e10076158834b005200741a080270b5605ec6ce8e9282cf0ac4319807714ca00541a583410d4216ac0b38fbd03c20a4a0b3c14f045e007401380bd1909058612c82e100ee005411f8085029e151c37382df00ea366c2ed82b10c661bbc117854b0486299429e85230d460b6c014801d004e0b7423e8325017a015c10c880302ce05ec4b38143110a18243ef87e10e7636ac0c482bd0532211a0a1c275055901d603b814f002a021429e84cb06960d0416e8161028607dc610828d051e03cc03a8dcb16e606bc0f08b5d0b562e040c58f0b164107de0b08077002a08fc042814f0a8e1bbc246853d09960d2c1a082dd030e0a3414780f300ea372c0d781e10b5607dc5c98b5f16f20a0c78a81cd165107de16e8fff16c22dec1b88d6a830f01dc00a823f010a151c377848d0dce132c61481f70f0a1dac0c384ef1ffe30aa0fbc077002a08fc16e8939072a05d41b591fd19b1061e6b58c108287058403b814f002a08fc04285470dde123437384cb05be0b740a18c21124e1a2c34487af1bb60e520b0c01500ee14320a1c07706960ce400a8683047d026629b85ae810b053c239808500ee005411f834b06920ce416d82df00460b741d290030dde017c2f9861704220fac353408585be17fc16d83d2802b0ce41a58077010a050c2ff857f030e08b400a81f701321b940f587a503da079c8918c2912e220c20a1cced0109026621c8084802b061c042807706960d240148015068224c412489590bea08ec4aa814f22ca2a4404c86d90c2e08b44a6886b0fb6257c24285a70a8e229c0b084630b1a250c0a18cce849301dc0c3893105be0b74129891f1f9e0922129c18700ee0fdc49842498806205a11cc2df05ba120c1f3422d86920ce4819845918a90886533885e830f01dc04291cb029e0b6c16e83a506460c9402b8061030e148c0f381eb10de2204442885102d21bfa0c3c2db05ba08bc8e582df12b2205c1fd891f14ca0f9c88f8186843b247c4ac83fb102d07ce409856d101d0216116808500ee08740f9822103ed0876116814f043a08be1d28526845b01dc04286d903ee09da114c07703e707cc4ac4227855608ec36c82d084431b6c25f4085810a01dc0c386e3029e0e9429381eb110a21e4200880083e707cc488414d829e0e942974085829e3f6c3ed86a680ef01dc042814f074a05342fd821d85be0b741fe8505097e24bc1f88fcf1239053603b8085029e0e940a68a5104e5053603b8085029e0e940a686d50fb608741ea83fd1139087603b8085029e0e940a686d5043a0244359421d8fb620a442083f7105d053603b8085029e0e94607827f14a2053403b8085029e0e9460788a904fe17ec3378238829b01dc042814f074a334c7ed84be810b41742f88a51010a303c03b80870d4902162c8808481c722ac46740c58a8e053a042c0c51ab601dc0428455018a023404885df0be20e441a4833906821b7432b83a7043a431430b87db0a82121407180f305ba2e545a98b4f0eae2d42071c6a308aa186c0a685f10d662114411883d106e20e414e91b6818b01dc04980c506960d2419c82db00460d0436e860f20060e9a062c0850bbe303c071808700ed021603b8085010f0e940a74085810a189c22a920b181e02141a5833905c2008c1a088a9045a390c9048228810b482c607827f01c6303a03bc08500ee031404386a5181d021e0a7808500ee0314139852f08aa195c043421d85c20b6c2a384fa829b18b422a40c580ee02140628c0f20ba09fa062c14f05b60b747eb8341010a01dc1a4826705ba053c16d85770dbe09c40628077029e0d24013809500be0534078822f0f510536140810b0cae198c4a240e3a0ba1a92062c07705b60b7c0628a8914f903160a782db05ba094c03b80851185021e02f88c280ef009c0628087224a01dc14285fd0402092431680e30cae08341088085029a0224302414d8692009c0628087029e449403b82850bfa226429382490c5a03bc07186570d66053444d418b8f662dca071c087224a01dc1428dbf181e021c8928085046227ca03bc14f010a021c06280270a4e005444c8dc1067201dc1a489f3181e038c124862d0cae03bc44d8589029b1ff4200884081c7021c6e0808513e6164460740c5810e113c143814f05b60b74192808f021d021e0a782db05ba0c94062844f029e149c042834905c20b6c01382dd00ae01841918cd3096a12b429186a30dc21b742c88109021e450483a80e3010e03c4144862d2416085c4a282fd0bb6153c4c285210c5603e6403890f10ba089c0c540e3829e0184062844f05b612d42c8914120ea1b8417080e30b8617e49058500818b053c29382db05ba0a840a680f90c5a454c4168821104a1ff42f78265043a08843a586fb0a5e015c06283f51036)) (q (ReplayFast.packedGroup 6 0xb8416f82dd004600a43058087004e1bac6cd80851f9e0314071822500ea246c48f89170e9e22ca03ac077002a08fc01180290c1601d40438027029e021402f89450c360b7416f8fcf018a14bc071839105c21bac6cd85230d46044c2e387c10f921e7c6d5811707e20f141e3864b1261045e48886bd1161044e0a1890c810b005403b823f004e1bac01180290c160b7c16e89450d160f9c06286a6804f01d40118077002a08fc014860b06720d2c00e857f05b60b7c1a082dd091a1b5c01383bf079a12a4252814f0a82169c3d78de9195d009e0428077002a08fc01486d7010e008c00e80271026201440b8819101e201c2a0861d0bce0f040b08810804f01dc00a823f00521b5c246802700ea008c2918339069600742bf86a306820b740898911121a2324489861d0536053c4da85410a5e022c2d3890b0b1a46bc5f791a91a19044e1fa8112810f009c16e8847010e3c0c42f80c510ba053c11783f50ffd021e03b886b003a218c2f28027108e005442b8867004608fc014860b0d460b8416d82df029e1bac2a08d9b0472219442a885f096e188412f86230fd61d4c1d48156804f008c03b8015047e00a430582db05be009c08b808702af0f4c42e4117804e005406288c8810f089408b80a905c201dc00a823f004600a430582df010e1bac6cd814f0a8201d435189450c36055c0b3825f02ea1aa42f2906282eb0a6400e8077002a08fc35182c5126d059e14c8077002a08fc35182c51299055e14c80a900ee005411f86a3058a22e208bc02300ee005411f802905be0b7408b83e705c2182c04386eb1b36007448d88cb123e217c48b88b3053208943294117802a01dc11f80870dd6008c014860b0d162512043c027004601dc00a823f0052182c29186a305b60b7c16e86d7029e15041d2852f00ae25140ab861b0546021c1f3845f094a1a1c1e687f310ba23244858739044a487a043c077002a08fc01486d70046021c0a78541074a14bc02b81570546148c35188cb10be045c48c4087810e01dc00a823f00521b5c1a4834102220f64245848d00ea008c19c834b003a15fc16e814f0a5e022c2a080570b4e055c2358d031a46345c5f384671eee05d20abc0230a4601dc00a823f0d46238c436894f0532045e0b58da2804f055c013811380ee005411f80290dae123403a8339069600742bf82df05ba0f1408983e7094e12940a7852f011633f46888bdf237205d2089c3c707820f1403a80290046007403b8015047e1a8c48f8917124218740a7864b0a821fac3278918804f055c1df811100ea008c03b8015047e00a43058339069600742bf86a306920b8416f802705ba053c37584530a82366c07883c518ee251434583e71a3e232c42f89190226045c1624157878a0ea41df8111004601dc00a823f0052182c00e81570dae053c2a0822f128a186c1fa83c710261ffc4088819101e05862c68a5e82af0f6403a807706720d2c00e857f06920d0416e8453090e33f41ee8d1e82870fc449540c5804601dc00a823f0052182c6764085845e053a03ac085018e01d2042c07500be053a03ac157003a01dc3d28023002a08fc014860b0a460b6c16f834105ba01d41f383eb0172251434586eb1c32129c1e6814f0a5e015c0f08043011e2d4404283c510e9021600e8077002a08fc35188d312d6225203ac1570052008c00e80c5028601d40b581610ada021449b41618052008c04289488287007400a88d90ada234a03ac0c502ae01dc00a823f004600a4305801d05c20b7c0a1829b052a01d42b689471b3622da0abc01d00ee098a0a1c01d018a07cc0118077002a08fc014860b0a460074351834b05b60b7c1a082dd128a186c0a1893b122e0fe41fa814f124a24241728541074a1b5c1e6876d126e169c4a384a50f0e46bc3d783948287008c2918077002a08fc3518156818b007403b8015047e008c014860b0a461a8c46f886b128603140a1815789b20b0a0a1c2e105be0a6c14a844b12bd031603b886b0052008c0b5894d010b15040a7407585c20b7c14d829512ae366c45e4029803a01dc00a823f029e1bbc373822f14ca152403b8015047e1b9c00e814f0dde29941178075005207cc2b6891b07f6254a014c023003a153c281814f00ee005411f86ef0dce2994117848d010a031401481750f0a1dac23282e68053053c03b8015047e1bbc3738a65045e00a419c834b003a15fc584808b17b61194743845c81f30da40ba8f43060103160a78077002a08fc37786e714ca08bc246802906720d2c00e857f05ba33d4582808b17a60dbc2328de8810b0b740a7802905b62a0203ac077002a08fc373814f0dde2994117821c804711cc011834b06920ce416d814f0126400a00ec085003a01d40628077002a08fc0a786ef12a608bc532821e803b00740428077002a08fc1a081fd01f200a42a38f5281f30b8400e85ff05be01d46cd82db010a148c03b8015047e0b740a78527064a152c2a3853d00ae1bbc53280f90286082411088688287005440140f980ee087203ac08500ee005411f80c50dcd0076042801d018a00a603b8015047e053c1d286ee803b01dc00a823f010a0b8416f814f0a96151c29e86ef0dce08bc532801d0c02202c6cd861b005208a403a88dd10d2254c40a891d1182252c11280a70d7a0a540b58d8480eb20cc2b4808500ee) (ReplayFast.packedGroup 6 0x189c1c5824983de1b546ff423f992e32d482c81b906ca391a10fc7d50f06352c10f4239841610348c4421f81122e5478b8c0c82e733243d98f17177503e672e8c9e809b300407c8173009a087c3fb87850e1601bc0b98b2c843f248c5aa404d97f603e402680570722087c7288c0a843f2fec07c804d18020da402b8391043e08e411f8e17196a08de11b8fac847f300401f839100ae013407c8bfb047e08e68958cc2843f05cc5fd80f9009a300411c8e17043e2d5a11cc0f9180200fc11c823f9eea303211cc7d50f0e1c143c18d4b06d20e443d98fa7177108b66598f75196d05ce07c822d02e616f460442378f061e1c3ba8705233508b602680f91802015c1c881730faa1e146ef822f1e5108a66ef8f1d1c5a10341168bae84433bd42454173809a2fec0b98e17181505ce07c8c0102e6088411485bd0b663312114cc0101f205cc11087d50f0a377c114822f8996465a116d20717e108a607c804d00ae0e447944221807e330c7ba8cc882e703e45fd8173009903e607c811780ae0e440b3809481f300540268c01007e0da402b806506be00cc07c8bfb036202240cc84f11ee246fc0638bf31faa38dc08b8d89044207bc0e28c0b0b6630340ec8b951f8a1c646a587790f063b1c7d183950a060f64246854f046e3ad475d8171240e1bac05e868d0259088601f81ef038a3e145ca421d807e352c3ba8fc51a4e3b1a0c4cdd5190503e60268033180206e47ad84e90ec60be404481dd1cfa03cc1df856101f206648ae913f1d6a29fc3e940f999022eb46448f1709361c7c6fc404d9802062402680f919363b545a640f9809a0624600836901f20874021821f9daa330a10ecb571e322d5207cc04d031230041c88569043e087407c87b30b6e0e3207cc1b300ae0e4407c836104423a9c7c184f509c6196c823809484430da46628b590b823cdc6668395091a053207cc03f181a088407c85032286329429685251cd2016a07cc03f1d8e03e43bb877b0e161dac383807305d20b9c7308435196508862af836916a22d542e08f3716b60e5479890890a862c5a10ecc01031201345a48ed51831062e34685b4809b0624600910903123004110804d218a445c5ab404d8312062c110821d033230041b48c0b00862d6489385bf16b608a41ca804d162e08b41b4875b1e76044417383ff0e290136021804d03b60e3c117822d0eb61444855422f858e0b3c0258eff045b12545a942259dfe012a10ecc0106d2087402182248443062c0c48c01045a015c1c88220845b148c1b483910f663294112cfa116a1062e29181891692059c6524189980206240c58bff06d2302c78c8c0883172ffc0c58bfb036200c46c98bf106c602240818189180200fc16a9127181616cc2df8c0d181e2e5411282331f563caa112cc01172a301c9088f3b0eb6198c17487f1099608048df418b83162ffa0fbc3691f59062e600818903ee0da40c5822d044a16dc2d98cc2845b0da416a821d1e3216fc6598cc701122ee40ba83951a8212341168cbb0eee150c8da8fa2844b332478c8cc4831730040c481f706d2062c2d99132831730040c481f706d2062c10e85bf1f420892116c76b1eca3c72114c05707221e143c1876b0eea0ba476383251c9908960448523007e0da45da8cb902ea0e542468aa90716150c79d834d05ce1f9c1ff870100b108761b4913283170da47d08cb6831301946008057072206e41b2822503122fec01881030112364c11083270316326c2db85c1193e02d4650418b802a2fc41b48c090b6e170479b8395181a456c7c180b5025a323c6c88cc113aa2efa0c4c22506ca06e4600836905aa015c1c8818900623b7c10e808901e60c9c0c585b70b8208a464b8bb1193e32842af85431932102c6a08491058108a660083691e6e08a426582e90ed21dcc3ba87070a3d08a660083691e6e0e54246803f01ba35843cd85811d1a32dc4bc8bbd1a821f347908cbf0b423d420c5ccb319362ee41148cc506d2062c78b42299ac2132c1748f3b046632ea0c5c1750e2e062c1ca42258ad2300410f8bfe84430c9475e421f86d241647cf87d521163dcc80584b70bd61e1c0b587050e6e08ac7a3421d80620d940dc8e8303323fec7244209882a3d7a102cc99093232820fed1ff199907de3ea81f5a18e2ffa0f9ccb71cfe32ca0d2ce591dc5062e3b58f651d85062664090c118f9061e7a68d4082f716fc70a4179802a157c1c7806706c22a7c755400b80720dbc8068a31072e3e140bf81810f0a1e0c6ef873f1a9601f4052829f0de604dc2ad8fa50ae615c431085e5099e1e8c16b800b075e3c720bac03906de1e0c3c38d4b0e0a1bd2068c0d11e9105ce02b83912255059e1c887b3180105860458a7a82bf057c009813b0c0617620abc16f0a7e36a20a7c48d0cce138427984e906c2346422983c91e1a053c24a8c06829f4484167868b0c2e1b920a6c66706c243cc22b834d23d1050e08a837901ee3baa08bc23d20663f52089c069084a38a2071c5ff1c75035e2ad81371ad61dc43b486f90e42035c37840c5877e0bda043ccef091e33c2042c6c70a6901de00a817302f200aa03ac53b1b5100a600a8e3f23321a72013c9eb1b520cca011d1db08b900760f285aa802b28cc00e801500c2053a00ac14d003a01dc00a823f029e1bbc2a68022803b007403b8015047e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ba213ac01522b509ce00a910084e300543ac4267802a3b12132c0151ff9098e00a862884bf00547be425d802a3bf2129c0151abd092600a8d32846f00541a9402b802a00aa114c55b214a387c10e42238d1a12b207cc0f9219e08fa07cc23f20f22ffc11f80f9014e45bc04581b70446157c5ca82290b82303c74e86690996417c17490370ed1088e11f80a722de022c10fcc0d02422e5209dc09f200903e61b4816d007e03e409d8b4d15be3274646808b03662ec411b8c9f043e0d8411180b51d4e28a464d8ca109ea138c32d85c11a3201b407981311505087e646855f192e03ec03987090e161e1481b8d41043d08de0458bb10242326c1118c9701f63a5478b413b81f208fc8628237049204ec1b090e91d4d04ee8b7808b0366094c09d89ed232201ba09dd16f0a46065c6e59043099614940c7903d13c204ec28e42538fba08a44f64249846e065c8b7802d036609242db8c0c8493148c4bc839120ce132c0098eb506463e1a11bc03f0492157c0d9823706c202d47418aef1e7217045744249807e0e440b08aed15720484652423f82da2cb211cc79b1dcd08ce0798f6881f32ffc0b6803f165a08cc5fd823901f22baa119c03f046503e61b4806f1bca3ce46e7870d091a1db40a68e852126361c07c817915d108ce119823704733b648b74237807e0e4456e8ae501f61a440b08ab884672b6c63d8c81011603ec3488bac8453157c1b487d520b21e0c2658e8d206d087e1c58c98843b16f46a142059aea1dd47398d2708b907de22082e483eb40245fd417d8b7a035a0b6c08f014d038678b878d1271020664490151831001e1238411022a020438b87270e7e001c07041679a961e0c737416580021e0a08bccc71baa32ec07ec55f0a85001e00381a681af407c71640a98816124421f40a7807e2b1202dc3c509363ea202cc6f9223100fe01f8116809b2ef44e38b16807f02a40268c0100b2016c044803f006605b402c805b180201340548089007e2e545fe80a71baa301a053c06506d211ec0b28557181e16fc321902d0fa900fe01f836905aa029c0da80d701fa05f2053c369014e059c804817d801616fc65081651baa32620b2c03f082a1d6c25281651cf1059e64690e71ad5029e0538bae80b70164054804d180202245ca858b1e9e301402d81f682cb04441ec807d1b923e8a07ec3691ad613640be8f3b046641642df8cc081af2ec406b81f101fa2fc2053d00917610166054804d180200fc1b482d502ca10a40b38c0d0b6624e479e8f3f20161e143c18787028205fc0c08d4b0eea1c147d18059014e2e547c28f21054a1bc40e883ad01a611a430f841282db06d4639416581520134600803f06d202240b690a30b6624e479e8f3f20161e143c187870bca133c0bf81810eea1c147d18059014e07d47c282a503a20eb40b241f58b660da416a8bb504522ec20b6cf4f06d232dc0b68bbc82fb35ac26c91ed0ed205f46a58e388153300449180a9165905e68a1850b02f107ce21b8073165903e658b8ca5176102a605480f918160d8c0328c01037202245ca81f31f06157c05a82490faa30242e08c0e83e730040268c0d1cfe302207cc0f9015206967ad8c0a81f302a4026813f180203e40d2801506c601940268c01037207cc0fa8f831ac2157c8ad80b50cb6132c1248369043a0e5c64d85c1194107d61b481f504a60e5c1cd8e7f0ad6326c66387690cce31fa0f9c1b906c6013409f81f31f06358433584ff097a450c5ca41f3809a30040b3823e81f302a4605801503720d8c0328c0106d203e47c18d610abe456c05a85f90cb6132c26e904703e60e5410f8205043b0ba48f6876902fa087481b85a51bfe07ba10fcbb709322efa0f9c1b91ac2132c2af8f8300ca1e14124876b05d2097207cc04d180200fc0b38b951dca3032054c21f009a30041b480f90152330c65a8ee3030639fc3808705201633243ba87870b823b1c7d183951a82332c28183d9091a399c65e40a986be01941b481b9011202a47c18d610abe07cc11b82491f5908de5dc8ee31e4a1c148378bb683e7157c6b08f8306d232cc5da8ee303063c941248701144232c486d8394815302241b481f3047e08dc7d6836905aa1e143c18d4b0eea15ac6a98f211d8e3e8c80581cf0b2607440548181066a1fec11c423783e60da4662823710c1069664e8cc3141606941744253998a3abc64f423f977239fc5de421f81f208fc10f416d9f5a016e01f836905aa1e143c187871a961dd43828d531e423b1c7d1805b02da0a7c054818104161d5439487ad0a0e12e419a8faf081a047211fc2531815087e600821f06d202246028c0d172a15ac8a340f998020da407c823f2266327211fc06506d206e41b28f830abe08fc860825d04920e546a0849f1932150c6504249802a00fc3c18787206e087438283430716167c313805b02fa092212ec089176108fe0dc83651ac2132c64b82e901122ed479d8233196103e6600804d047e30041b4825d1f5a1e143c1876b1a963c5c07c425d98020da40b38fa1176108fe1c88cb70f662ed401f8ee4843f3dcc3ea900b0f0a1e0c3b5821f047e094c1b487d50f061dd47d183d91a960e447dd8cbd071602245dd8f21043a40dc0888f5884a706e40ee423f86d2352c0be8503047e397464e81b906ca450c7c1855f1762354c10e9037038a) (q (ReplayFast.packedGroup 6 0x36413a82e317e22d245aa84d51d0a04dc01d877120e2477437c82551696091c0d388bb038a17041028b5a81b300041d480a706fa3e5409682e317e22d245aa8b5309aa36ec74287710ed21db48ee87310df235243c38b4b07262d6c07c866720e2095409b824713ae051c13580d880030ea47ca800118122cb41d480a706fa2fc48ee8dad00e60ce4385878505410ce613a837d17e20ce46508c8d06e606aa19cc319020a209a000c3a91f2a000460442c19fbe2a5a000cb2d0752029c1be8bf1000203d48ee8bfc80030d8403987090e1600043c28c991f920a847b0814f1981029e1d480a705823e545d68b171db22ee2053c3a9014e0b041c3855f17622c5c5da83ad005e0c641e683390216209c4bf40a785822ec41d483cd014e178c1e042c187523e54160903b078e3202160c3a905820f341e98c9685830ea41d7836f070e157c16083d5192e0d747b08319075a3c945a283ba87ab0ea48f382c1870e157c5a6835d1ec20c641d682c11e490ebe1d48f95075e0f546408cb31bce32c21ead03b075f0ebc1e683d5192d0f361e683a887ab0ea41d783d389920f4a1e6c04907990f4e0248b4d079b0d7443e8f6106321384694804d01c50ebe1d78c811692320c63d80fb21b201ca053c3870abe0d7443e8f61014e3b021d7c3a9075e3e5481d83c799663b645a843af86de0ea41c3855f075e16241d68c97191a03ec5a643af87520f041d78c9687830e1c024802f0632381c6948f0704fe0c641c3855f075a0eee0858826875f479c5a643ad86ba0af47b043ab899613321d4c2e1074b008c61e43a185b6109c1db89c286e7071410243718be6185a1a9c9c304310d2e2e09094869336a42d443418abe0e2c26d8236867303ec07b8ba6866b41c4158869d0b6902de2af85ab1e5a131434780b71a750116022809f00550cce0de90728643107419043259c9e16020d6c38b084206b47964321822e249c6b043098d8a26aa17cc04105f10c063be824485fb045c01f4245871e0444041824508e10be687d8ea485cb39945f841ad821e06b2170c18918050b7e51e8a3f0d9228ea16ed071058d0b6e21384c7077600aa163c5d3084e174427f42c3a2ea3b32160c10b13950afe3698f80857b01a478782368577263c4c5853113210ac61098da911ad0ab60de8fe481f30d8407c42a58c8a30a2151c3c9112505862b1816080ef01dc90b42a18b82384a14ec35d029e03e214dc55f016a409c61642458cfe3cb2116cfa1171108867d08b22843f0f64236421d8ab610b46cb42058abe38920fec4cb05ed06b64b880ec8317156c10e416582ca35020c4c2fb004505ce0c181370e5905b66ef855b085e3c720b3c38b0315045e1c5811682c3107c11b414583ce1bb2090c2b71e59045e20f8567046d03f62c086611da103e62af8e9e814f13cc8f540818a1645a201fc38b1ac608da011cc01007e03e40b680a700460204604816101f205b401f80a7004602040458c09022e385c5ca80fd06d2375465e838b082a04847e48ff3091a332c3f383730a861c248a78f628243385c07e8dd5197a10541c587830fce129466585c11e7103f61b482d5024216f43fb87851bbe03f46024121872232d46ea8e6f197a1e0c1c58d4b0eea3c847e5811107b23b2c1a682211be5045e10f8c0881fb3c746cb843100d902060cb808b06d20b545aa8b170242385c5ab85bd0fee47ec2ad8fbf23761e143c58111066a07141ec8791081211a45a9838b090e122c246867f0d1a2d6c30386cd0d9e190c15c91151695008e053808b007e03e40b68023165a03f40408041022e051408b8c8702c3378c3fb41179baa058465d40fd807e05b407c80a7165a008c045811702ce01040a2855f06d23754641838b01fa40dc2158c8a82cf157c1b481731e7237942e08bbf029e3a8208bc55f06d22ee408b8dd51fe6062465d4081975a2ee48b08bba809b06dc32e8f828047022c0908023009a3ce403787090e1615ac3c28cc50fee3322026c04d1775008e090808b0102059c1b480231e7201bc26587090e163f342b587851fe607f20b3c041045a0da48f34081977a2ee42db8f38804701bc38887090e161cc437c87750f0a020472f8cc500463d02090c08b16b22d540908b16828b0da409b814500dd00fe01f80f9014e0c84045816709e2440c7f88337067a2e5481b87831cde30120b3c03f01f2029c0b3823e83130e2c34a416781163b6c0b38321005e0da403787090e161e140d6835b0fc60bcc1e484ed03122e547f98dd502c233042ad8689040906265d68161031106b6037870b0f0a05cc7378dd502c232c20b9c36923ce2ed20b3cbbb1baa32f40b0c38b06d201bc6f28709091a4672070c245053900fe07c80a7064200fc1c8816102da03840b38173220606b477c8c0c835b0da45de8bb50b66035c5d781af145505ce0b381ad0099059e1908edb072233245dd80410536440c65a816702e50a6e76d8294835b01041b482d5053601bc3888709026e156c37c8d4b0de206b43908f21012e034c122840902220a760788bf085373be464442959dca321a070c0f9014e3b6c01f839102c205b45ac8b1701c22d5a00ac01524250a3e00a844c816f005405b4171802a05c2145c015238902ee00a80ba851300548e84285802a4792055c01501550a0e00a8d6884ff00541844277802a) (ReplayFast.packedGroup 6 0x3052001c07d05c230f403e855f070e000c28791a511ae037c06d8b2102f20df407c8b47002e00843a68313026a47740408c2116fe091c0bf417980fa037c5be80df00fa000c0008ab701b62c8401c918316d23afc0e28e5d0ee21da437c8d4b1aa1037e06d800300fa000475f81c52306148c12a8af922262f2a06dcaaf0005029e7568edc8007000404a81a700fa2cdc03e800100062b8a014c0390285000e03e80a7195a000c037870d0e0a060c7d98b9a800701f4014838703b63cb467b82b70222450c28a80670306036c0018cdf06ba0a5a014c38703b63cb467b82b72286145403380df0007060c037870d0e0a1d04001872f099600a206fc1db19ee0a5c091835d18e100a601481b7064900a62af8c211c7a32541ae8ec1005235842bf866103d21b44756810b0575029e03e8b3700fa3b64656407d85c201f41608c1280fb029c00082e100fa037c55a81ab02f20b84000855f00de1c2c3c28abd06de148c6528af722aa199c7f98b068357000403e82e101be2ad405391dd15e62c0c0d590991bca3b64580829d15ed06ae1b0855f04ea094c0338ad5157a06ac88281c50b820814583417f822a212a06fc07d02fe01f4053800101be3afc0e291830a460df48ee8255043d037e13280a700fa00048ee830101be118419740df8abe0df413a841505060a8400f8017038a40a410f84f309c2037c32d90b4843f087c569432f95822c4457e836f212a37942e0829d16250c0676c8ca480fb0b04170807d16690b0613280010129099605381a78002061a03ec02300fa029a07cc55f06c208dc1328fc101f101f62308001030e069c13a80170042020414184cb034e09d400b80210102477403e81831d623782150c28304ea005c00f8415070e157c1b08f2d0b561a4c28a80df0cd613cc2ff832d08a611dc694428384ea008400b801f0abe0d842bf866b0cb6462c06fc4150bb20f8469483bd07920cb2040c3871d7e143c0ec91a508b60c4c3498193190a0f84493854f0102383203ec415070e09d41be83610abe01bc38887090e161be46a58d490f0a037c1b780391f6e3f24682807d091a07140888489040a16ac243897123660c0c47c88ad0d8a31e206fcbab178e03d40d58247038a037c1028ff317d9069e0d3806f0e1a1c1414181831f662e7a141c06f0e161e1438687050e12352c2b4858b04d60dbc01c8fb71a0a3ecc6fd807d02d206044dc915884d72f3c8c18be4834f069c6524187870e157c1be836100ce450c0ed8aaf052e0a0c28a8cf71e5a105c1338eab056e13cc0a3c12f0172475a053cbfb0002008c0538147030e09ac2308b0a84d709ac1508afb06ba0a5c55f836f05820d2c58742c18abe094c56b82050d0607140d58af4852f0e1c14b42a19db209ae586918315f609565578ca4830f029c23080a7028e008c0c380391c8a01e412a826b070e130465991830a1e46943468ce884d701e465242559a3a460c6528ce4830f029c0a38023000209545e48187155209ac5da41879792060c291855f196209ac5e6835d030e2f8c8d985c10c0e25445078f2503d235820c3c187040909ae1c3855f00ce076c67b8f2d09023b0464b4255870e0954135835d23062f7468e829783b60a0c67b84811e5909ae5e68aaf19cd09561c382e3194a076c5578cf71e5a3474110c48323ad051e05384c9028d087e0d58af0828f051c5ca4187838a087a0a3c023030e008c053814704410916241831284432abc110849f197642246634221870e076c7968cf7056e450c28b8aaf00ce157c65d8225090211f4091821b1d8231b4172870f0e1635b43c28395065e1e6464d839d1b960eac0db81eb12e2042c4cf89a7134a0a5c3294147814e008c000814715ce076c67b83871e5a019c2af90890902048c76082e50e1a1c2c3b687851d0a3f7457f41478936051a06dc0f7081a036a0a3c0a7028e008a10fc13700de37941108710828f060c03383870abe076c7968cf7056e051c1ae8ec10812120471f8683184a03ec3cc8de10c76000c782857e828f076c0c1852300020cb46b289e903d2289a053cb39048a102c248836b028e008c053804f070e35043c1877d167a143c10f91a4848b008c05381470002019c1c3855f03b62abc2d68cf7171a12042418ec123ad087e10f8312828f029c011800102fe019c1c3855f03b6051c67b85ad048a148c1968fd109062d4a122cec109022d4a110c3311cf5061e205849106d6076c67b82450f3a1e2450c40a78046157c0bf8187014e069c81d8b270e4a08840e283311cba04dc73d8770834f060c84840a78abe2c741b78039014e2dac0d38b6d0e4a07148a441a7807221843a085c10e022dc46a58ec90409029e01c836f0abe029c5b68725038a461c03f418782fe008c0c391831679061e58a818306de23447d9417f80022ac20a3c40b09220dac0ed80a7006e350469a83010f050506248836b1bc9046e01c87408233045424887b881b30b4c01c84911a821ee43c287870232046c3b5870505ce0ba47d983c3030205fc0a08f4a814f061c3a040018116000201dcdcb166d0006601808f172a0ea40538f9506de000401d80d9028e265c8264147932e0dbc76c834b1915036601d80010752029c1be8f9517e2036465d91dd17e232444e682c081b3477476c8c8318f603d4864403b80020ea4053837d1f2a))) (q (ReplayFast.packedGroup 6 0x36440f68260821715e40658db704c6037e010815a81b717641f180e6815b29746988a9d0d62295a051c2bb014614dc17f40a3939e14cc4e44007815a001c00081b31c2e46341c3855f0b12042c0a3824f01b613d406f817f005a01240cb83cf034e3b340ad87f11d6a44446d88ef103de049417e82710676028c8598178834f157c012802105fa0cec2bc90b5217d05fe003809481bf000405681b301bd049641f883b103a14dc4ca40df8216162455484ad1335036e00380ad0002037c06d812500023a9c19f81b30f3616042af8e37002637042fe8ded03de025477881790d1a0a220bcc3870b4e0c0c24540db800206cc2c08387028e385c3f8812b1b7e085c00980db032e0cb206fc0010366160470b8125021616240098eb50bfa37b455480de828f00040d98115024b065c04a40e7865a0c32056c0ad084209dc1c3855f0002043c09984f50af204c43498639024a02740738eb51b62274437384b4824b00041c3810f026601a4003812504e2012404a4125800202b409283870abe043c210813302621a4c2d680070366385c0f384cb021e10dc2c38178826706cc0998147013905e60bc8dcb191905e65b28b6320762c6a092c1d9024a06b20b2c1651b9630ea0bbc9a3172105965c78b7120ca2e2a0b1c1951dde092204ec1b30022009404e80a102b6058c80281951c3a32140bb40ad800e00048c6810f015a3ad40a384f522223ab41008095026208440248ef10baa0bac2568a10828f06cc2c081331b7e06545f9413384721602056c10f000e0e1c00081b3231a02540168197200e056c08a8013004a13d475680eb242a036c836813305d602b208ac1d90229046619680da81bf0f3c25689b7138210044b040ad815a037a08acf2d055607ba06dc387015e076409040afa0da3bbc69440078002385c1c3808b03b633dc79682b7000e051c01bc001070e076c7968cf70116385c110400780020e1c0ed8f2d19ee0adc65481b30246047c0ca81ef059e089c2588f81086e043c0018d1b1335000e21b810f0d75000601b82e1187a000c09a800300ca0d9476e8001000e07048bb8179023102a61e281f6800f00dc610800300ca0d9476e80011d7e07148c1840903722abc6b08f8302f2139c26e863b01523ab407980af21ca31d45ea80071a1d02be6388bcb000e3382000c001006e2b2401b8c150006022401b80af022a05940d38c311d5e3132057c003011201941b2838703723e0c1318d611dba00dc2af808102fe109c16383b7076600cc7f080db060a12b42d585a703ca23140578cab06f236ec3e78714815f02bc5ec417f8006020401b808906ca06e46b08f830bf20e1c2af80651dba3ab478785150b56069c01c81c502fe0de403f87190e0a00e43a08c4c834f00dc5cd417f97ae33847578d14806f008c0018037026b01941b28edd070e09d42af81b91f0602d472185151f6100fe31b8250806f2fec0118037026a059400181c1007e05e61b2855f00ca0e2c190823682cb000c0e083650abe01941c58237083a0e7c6b0403f80060d942af8065026a0e2c11b8117006e07040008f830cda00fc28a85a708fe0cb418541358046000c08a803682330e1c2af850f1f61045603283651dba0e1c8bb81c10abe01346b08f831f6219b4287851509fe3ab42ec80330766036c1828fe081030d942af8065071608dc08b81b9010100de01b802281b3046406c40f992e24144128408186820202074c32d1a51037e256913a81b70e1c1d040818b0636dc84f405b8f024164248849f06de2faa01bc0030002020405480f300ca0e1c2af836503723b7484f82630b0617e433b83410112036c02d803715fa2aec57d816515a500de03283651dba0e1c2af81b9213e098c2c185f90cee0d0421383b713860ecc05480f30c76022420480331fc20b6c01b83050b56169c0e2867f15720dbc7e287170e361e4c3ce80df15ae2c2c554811508e1037e85d843e80b7109c1db84cb070e102417182c71d7e143c0e28313006e0ba43b48d4b1f8a016c55f40db81e60d942c18409057a2b1c57290bb0f2d020600180a901e60202054c065070e157c1b281b91dba427c13185830bf219dc1a080890ec608f46fb800d0152109c16383b7217102a62fc83871d5a12f453588d71c4626ec05c80e88103000c03283870abe0d940dc8edd213e098c2c185f90cee0d0431d8089081202040548427076e0ecc06d8ebf2306143c87b81c503b246941898547057e00dc07c80df1799036e001806506ca3b741c3855f0372427c13185830bf219dc1a080890c7602040548427076e270c1d984cb08120b740198fe105b600dc18284ad0b56169c0e288c501b603e63e78fc281b7037c06d8ba9178a135c39540df893610fc3ca8d6d0e0a1e243a08d4104d502a62af82bd08463ab449384bd0b56071406f836f007201fc38b87190f261c143a08ceb0152339a06fcbcd179e43f4054408180ca0e1c2af836503723b7484f82630b0617e433b834109960b8c04082c7084e3afc28790f7076e0ecc0ec91a50a8e0c4c15f80370f9e2f42040c3650abe06e42c184cb05d21da46a587710e6201941c38edd213e098c2fc8677068202242118ead124e12f42d581c50102341406dc04717b90206174876f1ada18ec0548c5f1d5e2e7a03ec38703b60a5c67b8f2d056e3e02001c00300fa) (q (ReplayFast.packedGroup 6 0x366a012c4ad0002000c03d805d00760b3424b808b09ea185c016836506760cfc74d918d079e018c3a4828501920094058810901d61c8c4c34063800201ec74d805d079e00ec0cb84f50c2e157c1c3802d0092018c0f391070b55017601d82c9000500ee000807b005a15e419d833f09ea3a6c01d861700ba12ac37382530d121a3c1e7802502724014779821880bb0004001807b009215e41b2833f037a01740a98249051a0a4c072810680bb0004001807b007613d430b802d067e06f40f78c8500ba02c40bf80aa80bb00b4024857906ca0cfc74d83cf00ba052c05d897280bb06f4008828d05263b5c08380bd049a401201dc4ad0006000403d808b242a066c0de81ef0af207e414980f30436083c108804906ca13d426583871d36096402e86a30dd607042d1831321363024059803b14ae27744ff897d15320a6405282c4816702cc01dcaa9007502ce05980db0a5a280c4f185e9040d036e4bd8a9314962a6c4ed81ff032102ce4f2852d14a90176001800100f606f42bc81f9051a408c0cd8259070e157c2b48da50b4e017431e805f1af6090a02ec049027e0c0c77889f7092e08e402e861d14ed02b62c0866d23a9027620e8382810b41a4095407d8f96256c009407b80f6000c000918d070e157c70b807d009a3a9c80284f507c20bf400b80e680fb000403d808500fa000c04e82ad0969027619f800100f6021403e80030af2027416684b4813b0e1c00081bd006e058c0a98293013a041a042c06506ca3b7408b89b11d4d01f6001807b0abe000470b918d00fa0134753900509ea0f8417e801701d101f6000800300f6028c70b81bd231a01f42c090850cda197477785d907c203a203ec001000601ec03e82c903ce02547298cf680fb0004051833b067e0e1c01b816302aa052470e80b30176121a03dc07d0002000c0de807b22ea0e1c2af804d1bfe2b4203ec001000606f403d91750956000403d8a290c76000c0de917500fa02140328edf1dba03cc20480ad1a42314c62e843f1ada1e247e48d41173d02b6000807b1d4e000c0269005010a019476e8a2909ea06f48ba861101b60ecc1db8387015a3e0410a8115019a25ca06dc1590276312a042c001231a01ec75384f5014e000c0de917501b6021411e8387000206f48ba8ea7145203cc0a1918d09ea029c11180ac828706f47c08da51b8e0452042c00100f63a9c2658003037a45d470b816501b6050c042825a82c700040518163006d050e000807b1d4e463427a80a7020d04ee2498c4881b7000403d8ea709ea000c0de91750c2101ee0008003037a0e1c2af813b0cba15e4334807b04fa37fc134801280f7000c09d86690956000c09d8669092e01ea042c085139e1b244d440858d960c2203dc3870002000c0de813b0cd2036c7c083650abe06b40038da50cda15e4113835d067601ec04280ed047a27044df89bd0a6205da042c0f302ca28dc0bb8531146901ee1c38001000606f409d866901b63e041b282b50cda157c8c681ad000e235c6d28579044e0d7419d8085050e03b412d8a8b071a28d42e082550286277c521807b1735050e59b8b9b18962fdc0a18c4884b727044df86c7134d021688a82591f2e021407342558d8e14c452940858a8a0b7c53a8a73149e021453742278f96375c00940db8abe04ec1c385ad243a000c2bc865d0cda0d74000918d210a076477780db0431088e689823d02b3127c1d1413b86ba0cec19f8001000606f41c3855f0b02088c0fc814b02b2089c1368b3b1dde00ac09d838716763bbc1668dff0baa37c4073413b8abe487431c813b0431094e344868f200a3bbc015809f07720d4a113c001000606f42c0822302b2052c0a981f906ba0cfc1139114847b2d0c5fc4239949e29dc52389410865088e0008003037a16041c3855f06ca0cfc11180a302c6387404e809f020e401414882930c6609a2113c32d070e07646428eef01760c32111c35d065a000400181bd00220e1c08a858109ea0d948c68037095a0b2416680af092e042408c872313590426083826f1e3500de01b911481bb0dac01c80dd1f8d000e000822309ea000c76f8365231a029c084422380060d9475380008443287c50a825b1435087e1e7882a84032aa461041f7809200b40318d29029202ec85341df8dde088c37340bd87c602f20b2c16518a5004600890a0814f01a405340af80a602ba0e0c6eb0dde1a3c71541ad870e001c0ef41ab92e2414412741a78abe12b46b2868d010605e2099c34f02662a8c3638a5a82671b0435f86b914b1048620f90b482171bbc3448ea2800f0adc15985ac8007043c05180070005028e1c381d9028e048467b4007886e001c0008e170146132c01dc03b1861028e000810b032e3ad40518c4c821700040d9810b0b0213d40a98db101dd042e6df8dc1032a03be0f7803783b60252001c437000e308409984cb006e03bc001810b05a105fe02f863c82333ab4075410b800206cc70b838703ce0f3c6b2803b1e5a337c36a8998800700040cb8c21086e04cc26581b31c2e0e1c167823b0216079c6b2803b0006338a077c001006e065c0d9802d02b600940038c21086e0e1c2af826101f2093c2128586806f001c61080010366385c1c3809503b632a401b8cf71e5a25c4130811904220b3c0978e3f013a03ba099c00103660e1c2c081330026) (ReplayFast.packedGroup 6 0x19c00f88e102ae065c19388f9007646b4479401f80020b84001801d0af6157c2bc84e309ea004417e8067010a13dc0f781d5064601f2008c2e100060074000857b09ee00440cb81ef03aa0c8c0cb808b011e13dc03e401185c2000c00e800109ee0c9c00888e102ae00dc8a1801f089e3b7c04a401f8006007400084f7064e00444708157228606340a480cb0abe007c10a82b100aa0d1c12480cd007a25a201bc4b1092e293c5388a7314ea14ac3638d0a8023000427b8003064e0b8400e857b0abe03bc0f7808903b207547c08da90b6a0d0c01b8e23194e009c3e58d9f0022088490a80f1184a2bcc6108bc319a20374637403785c2000c00e80890af200048ee81bb0962125c096921912ee276200fc00302ae3e040f285a8803b000c000855f003e0e2c02e8001145200040318001067e007c00180570d2e021c3499005006e00742be84e306ba00b41c5855f03ce16ac26287ed02b60a2c1918ef0810f0004514800100c6021c001801f0716007402b869706c20d9430c82e103b6450c25a8da9041e012c0918107188e1c8c35d408786ca025200ec01f0716000c000855f003a017634685b500c5007600080630006000427b832300ba022c00e40858abe01941b282fc80fb35ec013803a80bb0004031800109ea138c00f805d00ce157c17e83650afa01ee001914302ae03ba02ec00306560004031801d803e0e2c2af805d0006055c00e405d80020174031c1b30b01017600081b31af63e0c1b280011d6e000c170803b03de0754013401f800206cc00f404584260aac1538348806f00b40cd8149008a429a00fc001003e157c82f8003006e00b40cb805d00c60b3c0f385ab098a3b32031c0010006007c2c08f8300ae01744b8855f006e065c1b284cb243602d417081ef0b46003c50b8eb5086e043c4c68c4080bb000400f855f006e065c2c080031f06015c1b2921b016a0b8489185a300c61b5c542832324322aa404340378002007c2af905f0b02000c7c180570d120ac41b2909f016a00dc02e80ef059e02540ed9143009636a410b812f021e04c202ec00300b900de7c183650b02000400182cd006e01760ab9143012900f61dc803c80af157c19b85b4803f000c00082e10abe385c0d98a2920be16041b084cb09c613d42da8da500ba00b40cb84b1092e007c02b81e70b56131428e87ed02b6085c1918a0d1de1015e0998cf919fe33748328d06803f1f2c8e6801f00ad017600081b320be000c2af85810b6a0ac434e85d514520d8470b8327095635ec4fc849707ce298453a83f314d1015e146800e807b02ec1f7403b96ee329466d401f8f96473450b400f98423354612906519a1000e0008003001e0e1c28791a50c4e157c46b84eb231a007c22d868d02ba153c75d85f11dee47d42ec401f870e157c28788d7234a13ac75f918d1f020afc8e786d521c6042c0ce815d07c642c2007c0031fda0002001c003001e09d4000803b0cce413c338838706fa364432d866b003e019c20a918d0bb20f8477d84510892121c3f886751b7e233461681b304c100ee00183610165003e1c3803b0002000c1be8361231a157c0d9808f23ba022c0cb8a29001e051c0d580b51c863e0425991b307ae0a6c082812517e203d45ad400f86c20e1c2af81b323ba3a9c59d80b509ea0b440ca800e8077000c09a8187012900961b08ea6801f46341188d19228a003c06f40038002000c03d8e9b005a009402b803b032e06f42af801317e6370413683cf20f6048477d8ff68077000415684b5070e463402e8697007601f42ec83e1007901f60de81fb0cda0a34157834480bb000415684b500ba066c0de818f1d36463410c85810cda19742ec841d0145017600081bd0666023c3cd805c80af01ec03e800300ae00040de83870229015e03d805700fb065c00040578002000c0de807b004a063c1c380490666086402b80b118d5015e000807b1d36009400181bd079e063c199821900ae0ab42588973004a000400181bd231a0f8c05640578002000c0de8025055a01f201dc55f0cba092c090402580f600040168e9b000606f48c684f5004a45d4053803b1af612d40cb81bd0abe027472a802100ca056c391808504f6087a01dc00100f6065c01d404d993236ec5d8403b8002000c0de802522ea01ec24b84f500764734258918d014e3a6c02b813f011e01345148dff05020f3c3918989137e2aac4e289c10d5a026201dc00100f6065c01d405f8cba092c146403b8002000c0de802522ea01ec1c38d7b022a00048c684f5014e00ec1c380490abe02cc32e8e4f200a487410c83e3061a027c024808b025a017c05e40b39452000201dc049005a06f41c3820d204607e4010824300763b7432e8427076e31aa042c1bd22ea157c04e8e550042056c1e78585119a0a1c11e882a807706f40ad828d0042095c31b8edc804b000427a80030af200ec25a80250c2e018e16681de804b009403d803b0002000c19f833b0af212d434681bd0abe084410681f90596077c12081f702f2069c042403b8abe0e1c001807b004a000401d806316760cec74d81e70b563cb428b869304324014051c3e5013e0d9a031c00106ca0cec0de805d870e00040cb81ef014632141f290ef08b500ee000800300f600942bc836509ea3a6c0de918d03f20b24149828d079e3b5c08389d11fd2)))) (q (q (ReplayFast.packedGroup 6 0xea072c42907222aa425689bf0b6e302206fcb95229a008c06f80e5062e27ec2658ee081cb037c8c7835f0bda00e414a40df814e302206ecee5183100261b691510b6615641b6806f1c020c7438887090e16191c31f87b70f7a1be43c283991f72087400482d905ae06a482d87530ea207243f987ab208a14242cb40db862e0d74885915709d206dc0068e8d22f63c2206ccf89039e07446aa40bd9da60af203bcc0d17fe01dc06b8023017a022459640bd83b633dc3f4814101b20b943858785017a302206cc123180d03361b5849108dd018e031838b062e1ba428783e507c2274c2d388d70d26064c276855080ef01dc5ff4063862e4614031407780ee453205ec5bd217901de06c80bd172a303401180cd093639bc3c28ddf18120dbc8ef85bd081a0d7c5fd8f7101e608bc03b40bd817a036660680d78722033e0008c0a819b0c5c4fd84df1fc20d7c03286e900aa045c07140bd97e202f41b78b94817b0334011817d0c92156c604831713f6132c05e8574819b481c5fe40cb807207347e240bd8f6e468a05dc0390b6607347c240b78a1e09142d440b58c7e414c16c82d70b9502ce0e28d3c815b2a1c64d40ab86de4542053ce8f0f1a3de2051c18916e9017618c80491c0e0c44509805c813f0dbc06b408786d6021a04cc36f06d62c9204ac189173101c607d8071066201b202fc35d005e3b6c18c887d1ec2012427983d10762017c1a3830c810f0dbc5f440858b7a29ca040c347097a381a03ec0cf1f3d01ee0c48c2e80ef38cc7ea407583122cd2031c9d30a5101867e890df19ed017e02483b5076218f4015405d866e21f202dc0fb23b1015e2e884fc80ab0c5c2878387152a1ba2026cd8101c5012e808827e807f06cc72b835d09ee0a8c76840118022442c1c49178806f0004606402d980e300c01b802d06c212643518001007e06e43178f6f181900fe01b803f0d4600045a0868109661264351804a806f00042dc8c0c805b00fc35180010962015c016803709321a8c026805e806f1264351804d01122dba016c4990d4600b401b804d8d02012a01bc49912521a8c5ac8cb7177a023c57680d920ee016c6448557099600da016c4990d4630e43408aa10d3e3a4c86886991b860adc318813313ba00b40268fed00aa0d940dc862e80af00fc000805700ba16e402fc36b011208b202ec5b91871015e2dc8c390b72126435182d306d62d6465b8bbd06ca023c0dc840b212603641ca8c890f0a08cc76f40558b9a0834076810f036e080c02f404b80962a8415c8dc312ea04ca025caa121a2295a022cd4d00dd00fe1b584991bc900f601c8ee4807700fc1278069046d00b634f8699041a17343094027a19a06aa007d1f7001d009620e8efa803f159c090401d86c2390a00dc34d13dd004e10984c280230c5c00d40038936446a000c0030002003c7f68dc122b9000e0128001001e0b8400180111ff6148c617916f16690046000800f1ff606cc0cc80ee801f0b84001801d002219a40008e170366003c018808f064e329c013801f07da004a013c0011c2e000c007808f064e007400886670cd202042af8037006201940a4815703ca3a642d48e1d118a0afc02a401385c2000c007808f0002385c00e80110cce19a4040855f006e329c1938031036607bc00f81d903aa1b7403a8e2324320114100400f800206cc00e80110cc219a400786d5059e004c7468f2d03c64152009c00f0022000c00e86d5007a15e400080cb059e06cc0f385a9098a0b0a007c00103660b84001801d0022195433486670abe003c7538e8d067e03e400987d10116076c8a180ef02de065402580b7023e009a009c0110abe00040d9800f1d1a385c1708003003a19a401682050d1a169c262903d064e00ec0f28012805b004400081b3001e3a341708003003a19a4333863b012a065c81e84c5234a23144c1802d19ad015605580bb12d1009e0a8810d04c2307a009c0131d6a27aa007c00103660044001855f02ce003c045807a801f00041708003003a132c0d98e17002219a4333863b012a065c0f781d903aa388c007802d0646009c022ceb5044100b66798d0116ee33ec205849101f61e62008c2e100060074000801107da00b41b28edf0502385c0478ea703da0c9c02282d1194e083c013402d8002385c016401f804e083c00f402d80220074000802d071e019c2af81b303b62cec5c185ad03da3e04009855f09c613d42bc82fc805b01541c5801100060074000855f03662cec02b802d032e079c5c185ab098a056a02bc05505c2000c00e801107da0004193803b00ae07b44f540578abe138c27a857905fa23e44798dbd0a5621640ab88ee80ab004400e80010abe06cc04a819700aa3a340098b3b170501560008197005a06cc0088003003a01147c08b8302b613140f385a8807b055c0f185a8803f04e47664011800200447fc801f004b385c000401f80220b8400180010366007c0458197207a004c26287cb130600ea00fc01f071600040d98003012a076c8a180ef02de130c0ca8224803f0004012801f00063adc030912a804b004400080250006007c00081b3032e0c9c2588497144d00de1b281be803f0044001801d0002157c0d98ea703de3a345f98e37067e0d940ec8f810b4e03bc016807680230b84001801d0002157c27184f709ea15e400882fd010a) (q (ReplayFast.packedGroup 6 0xe44000804f06da0dac65f404f9446053201fc39100022cb44cb806f0e161e14607839b181900f60048c0b0063010c596400b972a00fc8a680030012002c0dc803d0062364c5f88391000200e41698c07181a1574795403d872200045fd803d1819002e01f914d0006002c00440259a9602d2005c00b036a06c460581f517f9002e0058c0b181a0dbc78c8023180e302402a8025092a143c0e281111b763f242d48eb901fe05d40f88970807f2e541c88009007e000402c8c0c807f0024001914d0016013c0d88c0d007e302a027c009229a002c6068c0b00060d8c032825f018e002401f80310206364c866813f06de3c6401c8bf1009e1c0c38b8dfb1f6634b47e2822b02d206144dc8734809f04fc3b582e706de3c645fe8175048e0e541ff8962807f0dbc01f87690eda352c3c38d2d072e04442df875b181d00fe6b58bfa8017002c605402586de1ee47e9803f1a59002e2d9836d12721e0c6a58f19214600e48068a311f0a34b4052822b01b1000e005808907220094000804f174600240058025180a013c0018ba10b7a13446b987710f6e465a001c2d30006020c5cf4003812a143c0338bad2102000c2df80f3177e380c7b840679ad61db43c3817b177e02cc39e404f801240ec6024025804a002402790e11749013e004903b004b2e740128cb7009e2aa403d8394804b0024005804f004a019c066807c80cf036c65b402580ea019c0cc81b105c632d41b2915d09d63fb474185fd17e63b4c1e78025004501d6027807517c216cc03e4075817632da027c36f06da2f82005c00900fe002c1c880012189002e004807f0016013c03a8b5081070dac20590d71a8101d683e8b52809f0e440008b5700462d4402781db19ee048c1718391065a3f4423c849b00060214636404f80ea0e3c0ed804f016e33da005c00901060024005903b162d020e04180991f41020e04c839100fe00040048b23170e3c640418fc90f0a43b40ba400b872201fc00080091646028c5c3836f1e322e142878055038a34f45c585bf211a002c0ba407f801230148708c0c80b30db40e68055807201fc7ae80391f8601fc01fc3ff1e5e1c5a019c35b0ece0c5c006801705e638c402a401b80b2397a004c009158900461b7914a8013008c008801b00122ffc06b806306be301401f80ff1ee200ca01fc03f01122e5201fc06300660d7c7b88e5706de018c1c3806517e230242de83970f06352c69680a7022211ec20a919f088e0f84012848b0032166c189401b8022022400d403398121ccc5fd401b804600440048bff014230145ca803900660d7c05781a5181a03fc00d803f1815006e605801b17f60dbc6048c07030636ec510401b80720d7c0328385082a08dc00d80dd091a16dc03d839c815f1d8c7b882951991029e7e38c068143303405d8b9480f71e0c6a580ca80cf2ed465b803d19010046033807b00ce00441c88001186e2cb403380a1014d02b62de839c814f118464c40a180222cb48a6806703b633dc088804f071e0e448108123016e0cb40578bf1193616f48b08c7d0ab601bc38887090f6e1be46a485711946049a033c0230022035c008914d00122cb403391d30fd245446bc4067871e019c6028415014216f48a8806f1c221c2c31d87851c3638ba050c7e9181100460048011014e2ccc0508c3906da02b2050c07b18722ccc61980df06da02842078c98814302f484b80a1191902f61c4804f00ce09cc1f090d31fa102861b0838900ce105411b855706da01bc6f2871109421be40508e73203607148d08bf0814f00440048c9f017a2e5c64f80a7193502f65cb8b33017a325c38985b91a8e028665080a118f9037e59980bd938e30da050c6671fd90046011914d0012037c072801101ce2cb40508c0d06da379405e90950b7216dc63140a181420db487540e780220d6c1c48067082a362c59680eb02c215847aa80e91e8a04a4073869b1fb2123480e40eb999244b466140e7882a039a074c38900ce10546c5804f19ee078489a831307c20e7c89e40e787c211e4133866b08a500460338011181503968978b2c81bf037c59c80e5196e0db45438cb281cb32d41c4804f062e3f4407480eb2251037e65b89c716a1036e0538c56814302846f240cd97c216dc5ee40bd891a053c7508f55211d02d66dd880c814312546304083892a37f203bce351fed018632380b480130024562402b9bc63ee2002cd4b039a00141bb400997fe01dc06f808917fe01dc076802300560bec0048b2c805700ac06f80230b1610a41c88c0b036e036c030812322e22fc43c2870b1cca2cb2030c389009e019c67b81d701cd00ae01589c7165900ae01180df018e302c21480db00561c8c08380e4805710a406d8391095a2aa41c4804f00ce0db42c580ef0222020c8b887830efa301c03080cd07b20c4c6c180f10056028405e40f1836e10a417682ef1d3a25cc30c90411f323b5a077c1b70712013c0338cf703a602f42eb8f9d22be0c4c2eb85d111b60ec408c8f1b112609e409e858105de00aa05ec35d017a3c22076c36d08523eb43c2870b03e502f61ae84f3017903ae18b8fd10172457c289910b01d20ec40d08eff07d103a618b910b09d23c442aa40e786ba469c76080e7226a12d418983e1073e03f2073c35d02c2121c760848907c23b4c34d839f0cc2160201dc2510c6a) (ReplayFast.packedGroup 6 0x16c27f809d1cf1019e00083810abe169c1ac857f0dd61b9429e823b06e1017e2da82b11f01015e000838106b2157c18383350afd00fe265805c802700ac152400b876a0ecc3b290cb04b9001e1c582090eb602e4095800700260d4419e800a80330e040348357083608dc2b28315009e04047f58fb50cbe00d402b40098ff2005c00680191ce20f942878f6b001216a40ec81e502e218342a9402b8c92190402f4011862a0d547f5801105e9006e015801b00f20124032802b06f62ffa015c03f000a241c0338eb7062a30240158c0080cf006c3128c0a80cb00140498ac480c3108c21290050f35017e8c98c2c805f00bc514405d805e3a9a02dd1ef000101662dd800080ab00bc13b404f8796389a026c7e71925012e64b8eaf15c900b60168e7d22aa36040db8e80807f00f401f4049994a2ffa01fcbfb1a8e2b1201ec093000900ee6528c9a806f43145ff402f86b20002016c31f09d24802015d0151b923c5a001c0030b89008e0018c4e8043000c618401f800632b200dc00501222cb2008c5cf009900166018003800600140458b94800b00441c8803700090046008801a800b006c862800517fd006e001808f1659004e0ec80131d3100161c88005019e006c001800500463e54604401b803e000c04585bd005e0c64024802b004210a400d8197035e3bc401e84cb0ab615c43db878b005a02b200dc02b000616f400d808b1f262eb2010c02b0006001401783190092007c045803b035e3bc40108bb4807b016401f402180920c6469480b1070e381c28a835b1cae21f40648e270042408a017c02b0006022c04a402b8156006a00fc02b0036000c00280231f2a007c6138003063203ec32480730e221c3c2ad87b71ada15d424d84cb018a110a015c5bd003e006c0388bfc803f007c00280230006012418c802b1de200bc7ca8c568057000c1c880050002008c7ca801f005632ca00fc003000a008c02483190116007c01d8ef1005e2ed201dc5bd000600147ca801b01160e44000802b1f262f0200fc0030046012418c80050036007c778802f06de16f4035843700d900be02483191a5202c41c38e070a2a0d6c18787e31cae21f406480e31c4e363c1068dd90ace1a4c01d8489089218e200fc01b000600147ca8391000200ac2de8f931901006e0028003072200040478b3f0006001400d818900c6015200dc01b0006023c59e401b809600f400d81af0006065c002808f003e013c045802f0b7a016c2ad8189163e0c640248d29151e23d41ec80bf20ee0e7459287850f0e0f8402c8ddf0efe01dc26584f9080e1a4c2b789f50c0e18ec8f08b2a80b716f41b78005003e000c047804f003608fc1cc87870efe1e1402483191a52065c54780bf07b2012c47a8405077e07f40b6401b8006023c1c88005000200bc02d831900920e1c694837f1c0e140c28a8e6d067e3c1c13f8b550006023c00f804f000a022c2de805d1632134c0c582290f6a07143c78e25003614e202ec36f00b9016e0258003011e2cf4001808f003e022c02f8e0b00b62c7a02fc003011e0dbc24d805d9fea2cba025c003011e007c59c403d8006023c002839100022cfc002804b0006023c59880030116007c047803d16a1016e58c83691fe9012e0318022807b2d5458b85bd013d007e001808b000a00bc1ad803d1cae065c11f831900920c3c43e8f61070e2a3c69483c909ca038c6c786f71c52044c349820d046a1fc4010848902b611240d7803b003d00f61c880050002000c11f8f950055006e3038b2a800b30340c4804b0046000c002835b10fa3d541e48f8d0cb63d84270887d1db6006c54781e90b09006e18c802f007a006c37b80b1041e146c02e401b80920c441868d7d068e006a025c04b1886012c001808f227101560478b348097000c002835b1ec2023c265804b18160db42ac85b30ae21edc3c5902b1811012e001808b06da012c5dd914b16ad012e001835b1ec2132c6a285b30ab2000c8f1835b1ec2132c0458b17169215c43d88d751cbd00f68088f350c7900ae1ad8f6122ce020473640058046000c002805f1815006e1078284800b001465b85b3000a00f402a801b176a2aa420c401b800a000c0478b50800b000c02a803d000a006c0cf8067198a16f4015401b810e000c18c804900ce2ef465f8c890922102c037805b0e12106484185bd198a068c704803f099601bc38886f90f6e1c242ad81370fca3e94791857503960182002c055007a006c002804b09223be45db404b8006067c0254005800600f402a808f010e3cc4800878316a6001458b401b80aa019400d40678006023c5a0401b807a0154033804b0922320c00d8bb680cf000c02483190346023c7048f31007e132c7ff404b8006012418c802f1ffe132c72d8337067e381c025830c807f012418c8e6a807b00f465b803f007a01542648bbc807f00fc01ec03d00aa019689b8ef90059016618c8049070a0c341f0802f05ee36040af403d86da15642d98003070a381c281803d009e40043c587bd0b3201540e68b1680ab022c001402b805632fa027c49b16a100fe0018b41007b0c640248385061a0f844fd91951fc100b624d8bb480171294104875b0d1a0f941f0812b2032002a001c0031589002e15486ea80130e2c1f0850f1c95000e00580890006002401e803f165a0e44171802d181e))) (q (q (ReplayFast.packedGroup 5 0x12c6404009800a000c2af803d002a0e040008b5115662d2472e81370ed220d45aa8009206e2d3a004c35905e20c6c87b8008800700f400a80050002007c0018b4d15be31f401c806f026e1c44384870d1a9e1be46a587750e0a07140e581c71f4a046c64d8021192637ac16a83751f463c8406180c10de20f6c0684021863643dc7078d8d001300242574003802a00f400f80010042010c00d8ab31692156c09b84d9215e27f480488351ace35640c0864100061d1c3e1402180862d4200ac0050702000401e80210046007c2af8359005e06cc02e863b099600545f8840d004a016c3418589004e02a456f80291931009e8728b4c804b103401280f721ca328424e8798802b01a40308014804b2d345ad83c5093a11d421d8b53081a01545f8402380023012010c569006200dc5a6401fa0f22d5a00cc4091b3204dc79186f11f4a103404b80e0801f02440024001800a0244000400780363032000c01b181a001c596803d004a2b14007800121520c7c60440018072000400f8023006601bc2ad83a50e221c2438582d506ea1be46a587751b6a3c8c3f28deb1e423e8c09b81c70396030406183db1f4a1bc437980d50135003e0038025001e00840198c08801f001c01e8b2d158a003c0198018804b2cb40128007000a42a418a806f0e1241fc60040258a462cb401e8ac5001e0072010c06b17e100760378709004a301a007cb2d000e00f400280c7001e00660378709180e4354600400f86b60e04036855f0aca01a418a801921ea013c6b78feb1af600d40e1917e800f001c00e841507162cb403c803b194a00841ab84a31b1a01348254007803a0e2c03c8523007e001c0338275001e47740138045194232343038aa7117d011600e8079007a2cb4291807109461054033827523ba00fc0038357008a1eec3818fb31b5e0414821883a808b148c56f8aef218a181c13a800f119a07ac441403f803a0154033401d803a2cb403c8523009100765968071003a00fc5f8804519760be46534045807a2cb4038801d065243d41c080370abe0164007805700be23fc147403f86ae0e04036855f006d007603c8b2d007600f4596807100e60e0401b8bf123ba00740228c99184a3abc07a8c83007e372a022cdbb008900768ee855f00f204b456f8ae715ba36ec5618ea915b600bc0d9918d10920072039c37d006d01c600090c5004101b6034841b046d01ae60382f91801019e01b8b2c805b00041c0855f063e077427488a322aa07a42aa86dd0059016e00083810abe08147f384a70d1a169c02d85410289016e0008fe7094e1a3403386610702157c2d3820501260ca40f085150606) (ReplayFast.packedGroup 4 0x1bc596400b800a002400183151d6e2fea004c0050122302c005800d001200f4000801b002200e4596806f0e121c346a587750e0a300416a83751aa63c8445a8d5d1fde3e8c6f5829f02d608ac1ef875504161eb43948507023a12ec25c86f101a61c82008cae515662b6c57082d506ea010403787110e121be46a580191e450036004803d0006001409f89070016329c5748a4116a9002e004803d158a302c2ad8b2d00de3004384870d0eea1c1422e871d1ab90026004800300c63022004c00501220014001831506aa0e04000800924020bd4006830d1e2227ac0f48a1c80130024265803d001601bc3888731158a011c5fd400b969205cc559400980462cb4291803d018e000c0028355062a000401a80111fd613e41e88d8107020e9c005845f22e635ec3398013035e450421b80091365004e512801312c9002e002838100060c541aa8001006a00441858feb07660c3400b82370b3a01441d38053095e280401e80c7000a000c1aa8381074e12341df8001002a043c21b800b087a007456c4015806a06bc88a8a2512ca35fc009c3fb14590026009802b1995000e00780050702005401e80030abe00245a68adf18fa04dc03787090e1a353c38281c5023616ac64d850f206e324a004c07900123114004803d002a000403c84451d12)) (q (ReplayFast.packedGroup 1 0x1c0018009001600040168c088017003c00580650012157c00180050702003449e8ee2801b385c2af89af1691002e60080650072002c3a087030e16) (ReplayFast.packedGroup 0 0x202340024001972a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24248 : (runProg 6 (evenMask 217) (s24248,get4 s24248 0) p24248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h10 h16 h22 h24 h36 h38 h44 h72 h74 h80 h85 h88 h108 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6173 u10 10) u16 16) u74 74) u80 80)
  have u89 := (R (R (R (R Z6174 u10 10) u16 16) u74 74) u80 80)
  have u59 := (R (R (R (R Z6175 u10 10) u16 16) u74 74) u80 80)
  have u123 := (R (R (R (R Z6176 u10 10) u16 16) u74 74) u80 80)
  have u21 := (R (R (R (R (R Z7189 u10 10) u16 16) u74 74) u80 80) u85 85)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s24248 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4064 u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5400,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u44 Z2239 44),(R (R (R (R Z7193 u10 10) u16 16) u74 74) u80 80),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4356 u22 22) u120 120),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1542,(R Z5778 u36 36),Z1542,Z1542⟩,⟨Z2424,(R (R Z7405 u16 16) u80 80),Z2424,Z2424⟩,Z3219⟩,⟨⟨Z707,(R Z4588 u36 36),Z707,Z707⟩,⟨(R Z1788 u36 36),Z6851,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2592,Z7787,Z2592,Z2592⟩,Z3351⟩,⟨⟨Z1003,Z5065,Z1003,Z1003⟩,⟨(R u101 Z1987 101),Z7014,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R Z2801 u120 120),Z3670⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4140,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z1397 27),(R Z5462 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2317 101),(R (R Z7240 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z450 65),Z4436,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1571 27),(R Z5849 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u44 Z2452 44),(R (R Z7452 u16 16) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R Z3263 u123 123)⟩,⟨⟨Z764,Z4648,Z764,Z764⟩,⟨Z1860,Z6893,Z1860,Z1860⟩,⟨(R Z2646 u123 123),Z7836,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3403⟩,⟨⟨(R u88 Z1033 88),(R Z5117 u36 36),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u72 Z2044 72),(R (R Z7049 u10 10) u74 74),(R u72 Z2044 72),(R u72 Z2044 72)⟩,Z2849,Z3775⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4180,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1430 91),(R Z5550 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2354 u38 38),(R (R Z7261 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3172⟩,⟨⟨(R u44 Z574 44),Z4504,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1630 u16 16) u24 24),Z6743,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u121 Z2523 121),(R (R Z7482 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3279⟩,⟨⟨Z887,Z4686,Z887,Z887⟩,⟨(R u101 Z1894 101),(R (R Z6915 u10 10) u74 74),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2681,Z3524⟩,⟨⟨Z1141,Z5175,Z1141,Z1141⟩,⟨(R u44 Z2119 44),Z7089,(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z2876,Z3827⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4290,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1506,(R Z5754 u36 36),Z1506,Z1506⟩,⟨Z2383,(R (R Z7284 u10 10) u74 74),Z2383,Z2383⟩,Z3195⟩,⟨⟨(R Z644 u5 5),Z4550,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6784 u16 16) u80 80),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2573,Z7743,Z2573,Z2573⟩,Z3306⟩,⟨⟨Z933,Z4914,Z933,Z933⟩,⟨(R u101 Z1939 101),Z6957,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u101 Z2732 101),Z3616⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z5322 u22 22),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2207,Z7161,Z2207,Z2207⟩,(R u57 Z2949 57),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4092,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z1371 27),Z5405,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2276,(R (R (R (R Z7198 u10 10) u16 16) u74 74) u80 80),Z2276,Z2276⟩,(R Z3074 u59 59)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4368 u22 22),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1546,(R (R Z5785 u36 36) u120 120),Z1546,Z1546⟩,⟨Z2432,(R (R Z7409 u16 16) u80 80),Z2432,Z2432⟩,Z3239⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4600,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1811,Z6860,Z1811,Z1811⟩,⟨(R Z2618 u59 59),Z7792,(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3372⟩,⟨⟨(R Z1014 u24 24),Z5081,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1997 101),Z7025,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R Z2805 u120 120),Z3692⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4152 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1401 27),(R (R Z5467 u22 22) u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2329,(R (R Z7245 u10 10) u74 74),Z2329,Z2329⟩,(R u121 Z3136 121)⟩,⟨⟨(R u27 Z531 27),Z4468,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1585 91),Z5854,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2475,(R (R Z7459 u16 16) u80 80),Z2475,Z2475⟩,Z3267⟩,⟨⟨Z770,(R Z4659 u120 120),Z770,Z770⟩,⟨(R Z1868 u108 108),Z6898,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2651,Z3463⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5144 u120 120),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u57 Z2067 57),Z7062,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z2854 u120 120),Z3786⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4194 u22 22),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1470 u25 25),(R Z5616 u36 36),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2367,(R (R Z7266 u10 10) u74 74),Z2367,Z2367⟩,Z3178⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4520,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u88 Z1643 88),(R (R Z6756 u10 10) u74 74),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2537,(R (R Z7486 u16 16) u80 80),Z2537,Z2537⟩,Z3283⟩,⟨⟨Z913,(R Z4696 u120 120),Z913,Z913⟩,⟨(R u101 Z1898 101),(R (R Z6932 u16 16) u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2688,Z3568⟩,⟨⟨(R u21 Z1161 21),Z5180,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2148,Z7127,Z2148,Z2148⟩,(R u57 Z2915 57),Z3832⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4304,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1516,(R Z5761 u36 36),Z1516,Z1516⟩,⟨Z2395,(R (R Z7297 u16 16) u80 80),Z2395,Z2395⟩,Z3199⟩,⟨⟨Z665,(R Z4564 u36 36),Z665,Z665⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R Z6789 u16 16) u80 80),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2579,Z7758,Z2579,Z2579⟩,Z3313⟩,⟨⟨(R u27 Z941 27),(R Z5013 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1959 37),Z6993,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2753,Z3632⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z5375 u36 36),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7165,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u57 Z2953 57),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4104,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1381 91),(R Z5431 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),(R (R Z7204 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4384 u36 36),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1551,Z5793,Z1551,Z1551⟩,⟨Z2437,(R (R Z7440 u16 16) u80 80),Z2437,Z2437⟩,Z3247⟩,⟨⟨Z724,Z4616,Z724,Z724⟩,⟨Z1815,Z6874,Z1815,Z1815⟩,⟨Z2627,Z7805,Z2627,Z2627⟩,Z3378⟩,⟨⟨Z1019,Z5085,Z1019,Z1019⟩,⟨Z2011,Z7033,Z2011,Z2011⟩,Z2815,Z3741⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4162,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1421 91),(R Z5474 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2339,(R (R Z7249 u10 10) u74 74),Z2339,Z2339⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z548 91),Z4480,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1592 91),(R (R Z6714 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2485 u80 80),(R (R Z7474 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3271⟩,⟨⟨(R Z774 u80 80),Z4668,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 Z1880 37),(R (R Z6906 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2658,Z3495⟩,⟨⟨(R u88 Z1133 88),(R Z5154 u36 36),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u121 Z2093 121),(R (R Z7072 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2861,Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4256 u22 22),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z5716 u36 36),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2374,(R (R Z7270 u10 10) u74 74),Z2374,Z2374⟩,Z3182⟩,⟨⟨Z630,Z4530,Z630,Z630⟩,⟨(R Z1655 u80 80),(R (R Z6763 u10 10) u74 74),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2553,Z7688,Z2553,Z2553⟩,Z3291⟩,⟨⟨Z923,(R Z4710 u120 120),Z923,Z923⟩,⟨(R u101 Z1903 101),(R (R Z6940 u16 16) u80 80),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z2696 u120 120),Z3574⟩,⟨⟨Z1168,(R Z5188 u120 120),Z1168,Z1168⟩,⟨(R (R Z2166 u74 74) u108 108),Z7141,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2933 121),Z3839⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z4320 u22 22),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1530,(R Z5769 u36 36),Z1530,Z1530⟩,⟨Z2406,Z7354,Z2406,Z2406⟩,Z3204⟩,⟨⟨Z670,(R Z4572 u36 36),Z670,Z670⟩,⟨Z1759,Z6829,Z1759,Z1759⟩,⟨Z2583,Z7771,Z2583,Z2583⟩,Z3317⟩,⟨⟨(R u91 Z973 91),Z5021,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1969 37),Z7000,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z2776 u22 22) u38 38),Z3639⟩,⟨⟨Z1307,(R Z5379 u36 36),Z1307,Z1307⟩,⟨(R u44 Z2224 44),(R (R (R (R Z7173 u10 10) u16 16) u74 74) u80 80),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2973 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5443 u22 22),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2310 101),(R (R Z7211 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u1 Z417 1),(R Z4408 u120 120),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1559 27),(R Z5843 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2443,(R (R Z7448 u16 16) u80 80),Z2443,Z2443⟩,(R Z3258 u123 123)⟩,⟨⟨Z742,Z4632,Z742,Z742⟩,⟨Z1848,Z6887,Z1848,Z1848⟩,⟨(R Z2641 u123 123),Z7810,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3385⟩,⟨⟨(R u88 Z1028 88),(R Z5093 u22 22),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7044 u10 10) u74 74),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2829,Z3749⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4172,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1426 91),(R Z5492 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2348,(R (R Z7255 u10 10) u74 74),Z2348,Z2348⟩,Z3155⟩,⟨⟨(R u91 Z557 91),Z4496,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1606,(R (R Z6733 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u57 Z2499 57),(R (R Z7478 u16 16) u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3275⟩,⟨⟨(R u65 Z859 65),(R Z4678 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1890 101),(R (R Z6911 u10 10) u74 74),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2668 u36 36),Z3510⟩,⟨⟨(R u88 Z1137 88),Z5165,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u121 Z2106 121),(R (R Z7078 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2867,Z3817⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R Z4274 u36 36),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1500,Z5735,Z1500,Z1500⟩,⟨Z2379,(R (R Z7280 u10 10) u74 74),Z2379,Z2379⟩,Z3188⟩,⟨⟨(R Z639 u5 5),(R Z4540 u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6774,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2560,Z7703,Z2560,Z2560⟩,Z3297⟩,⟨⟨Z929,Z4724,Z929,Z929⟩,⟨(R u101 Z1934 101),(R (R Z6944 u16 16) u80 80),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u37 Z2703 37),Z3596⟩,⟨⟨(R u88 Z1183 88),(R Z5270 u36 36),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2170,Z7148,Z2170,Z2170⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z3859⟩⟩,⟨⟨⟨Z300,(R Z4336 u22 22),Z300,Z300⟩,⟨Z1536,(R Z5773 u36 36),Z1536,Z1536⟩,⟨Z2415,Z7394,Z2415,Z2415⟩,Z3208⟩,⟨⟨Z681,(R Z4578 u36 36),Z681,Z681⟩,⟨Z1763,Z6840,Z1763,Z1763⟩,⟨Z2587,Z7775,Z2587,Z2587⟩,Z3326⟩,⟨⟨(R u91 Z982 91),Z5033,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1973 37),Z7006,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2796,Z3645⟩,⟨⟨Z1344,Z5387,Z1344,Z1344⟩,⟨(R u44 Z2230 44),(R (R Z7187 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2977 121),Z3891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4080,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5401,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u44 Z2242 44),(R (R (R (R Z7194 u10 10) u16 16) u74 74) u80 80),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u72 Z334 72),(R Z4358 u22 22),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1543,(R (R Z5779 u36 36) u120 120),Z1543,Z1543⟩,⟨Z2427,(R (R Z7406 u16 16) u80 80),Z2427,Z2427⟩,Z3220⟩,⟨⟨Z717,Z4592,Z717,Z717⟩,⟨Z1799,Z6852,Z1799,Z1799⟩,⟨Z2594,Z7788,Z2594,Z2594⟩,Z3352⟩,⟨⟨Z1005,Z5066,Z1005,Z1005⟩,⟨(R u101 Z1988 101),Z7022,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R Z2802 u120 120),Z3689⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4144,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z1398 27),(R (R Z5464 u22 22) u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),(R (R Z7242 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4446,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u27 Z1572 27),Z5850,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2463,(R (R Z7455 u16 16) u80 80),Z2463,Z2463⟩,Z3264⟩,⟨⟨Z765,Z4650,Z765,Z765⟩,⟨(R Z1865 u108 108),Z6895,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2647,Z7846,Z2647,Z2647⟩,Z3437⟩,⟨⟨(R u88 Z1034 88),(R Z5128 u36 36),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u72 Z2046 72),(R (R Z7050 u10 10) u74 74),(R u72 Z2046 72),(R u72 Z2046 72)⟩,Z2850,Z3776⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4184,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1446,Z5569,Z1446,Z1446⟩,⟨(R Z2355 u38 38),(R (R Z7262 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3173⟩,⟨⟨(R u44 Z585 44),Z4508,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z6748 u10 10) u74 74),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u121 Z2525 121),(R (R Z7483 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3280⟩,⟨⟨Z898,Z4688,Z898,Z898⟩,⟨(R u101 Z1895 101),(R (R Z6916 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2682,Z3563⟩,⟨⟨(R Z1146 u85 85),Z5176,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2122,Z7119,Z2122,Z2122⟩,(R Z2881 u24 24),Z3828⟩⟩,⟨⟨⟨Z191,Z4292,Z191,Z191⟩,⟨Z1507,(R (R Z5757 u36 36) u120 120),Z1507,Z1507⟩,⟨Z2388,(R (R Z7289 u10 10) u74 74),Z2388,Z2388⟩,Z3196⟩,⟨⟨Z647,Z4552,Z647,Z647⟩,⟨Z1712,(R (R Z6785 u16 16) u80 80),Z1712,Z1712⟩,⟨Z2574,Z7747,Z2574,Z2574⟩,Z3309⟩,⟨⟨Z934,(R Z4954 u22 22),Z934,Z934⟩,⟨(R u101 Z1940 101),Z6982,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u101 Z2734 101),Z3617⟩,⟨⟨(R u88 Z1232 88),Z5345,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2211,Z7162,Z2211,Z2211⟩,(R u57 Z2950 57),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4096,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5408 u120 120),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u37 Z2278 37),(R (R (R (R Z7199 u10 10) u16 16) u74 74) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3089⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4372,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1547,(R Z5787 u36 36),Z1547,Z1547⟩,⟨Z2434,(R (R Z7410 u16 16) u80 80),Z2434,Z2434⟩,Z3240⟩,⟨⟨(R Z721 u80 80),Z4604,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1812,Z6869,Z1812,Z1812⟩,⟨Z2621,Z7793,Z2621,Z2621⟩,Z3373⟩,⟨⟨(R Z1015 u24 24),Z5082,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z1998 101),Z7026,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2806,Z3694⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4154,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z1402 27),(R (R (R Z5469 u22 22) u36 36) u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2330,(R (R Z7246 u10 10) u74 74),Z2330,Z2330⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z541 91),Z4472,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1586 91),(R Z5857 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2482 u108 108),(R (R Z7463 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3268⟩,⟨⟨(R Z771 u80 80),(R Z4660 u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1869 u108 108),Z6900,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2652,Z3488⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5145,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u57 Z2070 57),Z7064,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R Z2855 u120 120),Z3789⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4206,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1477,Z5633,Z1477,Z1477⟩,⟨Z2368,(R (R Z7267 u10 10) u74 74),Z2368,Z2368⟩,Z3179⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4524,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1645,(R (R Z6758 u10 10) u74 74),Z1645,Z1645⟩,⟨Z2541,(R (R Z7487 u16 16) u80 80),Z2541,Z2541⟩,Z3284⟩,⟨⟨Z918,Z4700,Z918,Z918⟩,⟨(R u101 Z1899 101),(R (R Z6935 u16 16) u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2689,Z3569⟩,⟨⟨(R u21 Z1162 21),(R Z5183 u120 120),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2160,Z7129,Z2160,Z2160⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3833⟩⟩,⟨⟨⟨Z247,Z4308,Z247,Z247⟩,⟨Z1519,(R Z5765 u36 36),Z1519,Z1519⟩,⟨Z2401,(R (R Z7301 u16 16) u80 80),Z2401,Z2401⟩,Z3201⟩,⟨⟨Z666,(R Z4566 u36 36),Z666,Z666⟩,⟨Z1752,(R (R Z6790 u16 16) u80 80),Z1752,Z1752⟩,⟨Z2580,Z7759,Z2580,Z2580⟩,(R Z3314 u120 120)⟩,⟨⟨(R u27 Z945 27),(R Z5014 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1960 37),Z6996,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2754,Z3633⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R Z5376 u36 36),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7166,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u57 Z2954 57),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4108 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1387 91),(R Z5432 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2299,(R (R Z7206 u10 10) u74 74),Z2299,Z2299⟩,(R Z3100 u123 123)⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4398,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1552,Z5797,Z1552,Z1552⟩,⟨Z2438,(R (R Z7444 u16 16) u80 80),Z2438,Z2438⟩,Z3251⟩,⟨⟨Z737,Z4620,Z737,Z737⟩,⟨Z1817,Z6877,Z1817,Z1817⟩,⟨Z2630,Z7807,Z2630,Z2630⟩,Z3380⟩,⟨⟨(R u88 Z1022 88),(R Z5089 u22 22),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z2032 u36 36) u38 38),Z7034,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,Z2819,Z3743⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4164,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1422 91),(R Z5479 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2341,(R (R Z7251 u10 10) u74 74),Z2341,Z2341⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z550 91),Z4484,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1596 91),(R (R Z6716 u16 16) u80 80),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7475 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3272⟩,⟨⟨(R Z775 u80 80),Z4670,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 Z1885 37),(R (R Z6907 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2660,Z3496⟩,⟨⟨(R u88 Z1134 88),(R Z5155 u36 36),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u121 Z2096 121),(R (R Z7073 u16 16) u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2862,Z3811⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4260,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1496 u89 89),Z5732,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2376,(R (R Z7271 u10 10) u74 74),Z2376,Z2376⟩,Z3184⟩,⟨⟨Z631,Z4532,Z631,Z631⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6769,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2554,Z7693,Z2554,Z2554⟩,Z3293⟩,⟨⟨Z924,(R Z4712 u120 120),Z924,Z924⟩,⟨(R u101 Z1904 101),(R (R Z6941 u16 16) u80 80),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R Z2698 u120 120),Z3575⟩,⟨⟨(R u88 Z1180 88),Z5190,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R Z2167 u74 74) u108 108),Z7142,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u121 Z2939 121),Z3841⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R Z4324 u22 22),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨Z1531,(R (R Z5770 u36 36) u120 120),Z1531,Z1531⟩,⟨Z2409,Z7366,Z2409,Z2409⟩,Z3205⟩,⟨⟨Z671,(R (R Z4574 u36 36) u120 120),Z671,Z671⟩,⟨Z1760,Z6830,Z1760,Z1760⟩,⟨Z2584,Z7772,Z2584,Z2584⟩,Z3319⟩,⟨⟨(R u91 Z977 91),Z5022,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1970 37),Z7001,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z2777 u22 22) u38 38),Z3641⟩,⟨⟨(R Z1329 u25 25),(R Z5381 u36 36),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u44 Z2226 44),(R (R Z7177 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2974 121),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4124,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1394,(R (R Z5444 u22 22) u36 36),Z1394,Z1394⟩,⟨(R u101 Z2311 101),(R (R Z7213 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3105⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z4424,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R u27 Z1560 27),Z5845,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2446 44),(R (R Z7449 u16 16) u80 80),(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R Z3259 u123 123)⟩,⟨⟨Z744,(R Z4636 u120 120),Z744,Z744⟩,⟨Z1850,Z6890,Z1850,Z1850⟩,⟨(R Z2642 u123 123),Z7811,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3386⟩,⟨⟨Z1029,(R Z5095 u22 22),Z1029,Z1029⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z7045 u10 10) u74 74),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z2843,Z3750⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4174 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1427 91),(R Z5532 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2350 u38 38),(R (R Z7256 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3158⟩,⟨⟨(R u91 Z558 91),(R Z4498 u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6738,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u57 Z2503 57),(R (R Z7479 u16 16) u80 80),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3276⟩,⟨⟨(R u65 Z866 65),(R Z4680 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1891 101),(R (R Z6912 u10 10) u74 74),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2675,Z3512⟩,⟨⟨Z1138,Z5171,Z1138,Z1138⟩,⟨(R u121 Z2109 121),(R (R Z7079 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2870,Z3823⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R Z4276 u36 36),(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1501,Z5736,Z1501,Z1501⟩,⟨Z2380,(R (R Z7281 u10 10) u74 74),Z2380,Z2380⟩,Z3192⟩,⟨⟨(R Z640 u5 5),Z4542,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6779 u16 16) u80 80),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2563,Z7737,Z2563,Z2563⟩,Z3300⟩,⟨⟨Z930,Z4726,Z930,Z930⟩,⟨(R u101 Z1936 101),(R (R Z6945 u16 16) u80 80),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u37 (R u21 Z2710 21) 37),Z3613⟩,⟨⟨(R u88 Z1184 88),Z5293,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u44 Z2172 44),Z7149,(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z2946,Z3860⟩⟩,⟨⟨⟨Z317,(R Z4344 u22 22),Z317,Z317⟩,⟨Z1538,(R Z5774 u36 36),Z1538,Z1538⟩,⟨Z2416,(R (R Z7400 u16 16) u80 80),Z2416,Z2416⟩,Z3209⟩,⟨⟨Z691,(R Z4580 u36 36),Z691,Z691⟩,⟨Z1765,Z6842,Z1765,Z1765⟩,⟨Z2588,Z7783,Z2588,Z2588⟩,Z3337⟩,⟨⟨Z985,Z5037,Z985,Z985⟩,⟨(R u37 Z1974 37),Z7007,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2797,Z3651⟩,⟨⟨Z1351,Z5390,Z1351,Z1351⟩,⟨(R u44 Z2233 44),(R (R (R (R Z7188 u10 10) u16 16) u74 74) u80 80),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2978 121),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4084 u36 36),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5403,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R (R (R Z7196 u10 10) u16 16) u74 74) u80 80),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3052⟩,⟨⟨Z352,(R Z4360 u22 22),Z352,Z352⟩,⟨Z1544,(R Z5780 u36 36),Z1544,Z1544⟩,⟨Z2429,(R (R Z7407 u16 16) u80 80),Z2429,Z2429⟩,(R Z3233 u59 59)⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4596,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1801,Z6853,Z1801,Z1801⟩,⟨Z2600,Z7789,Z2600,Z2600⟩,Z3353⟩,⟨⟨(R Z1011 u24 24),Z5072,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1995 101),Z7023,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2803 u120 120),Z3690⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1399 27),(R (R Z5465 u22 22) u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),(R (R Z7243 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u27 Z518 27),(R Z4456 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1580 91),Z5851,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2464,(R (R Z7456 u16 16) u80 80),Z2464,Z2464⟩,Z3265⟩,⟨⟨Z766,Z4652,Z766,Z766⟩,⟨(R Z1866 u108 108),Z6896,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2648,Z7849,Z2648,Z2648⟩,Z3441⟩,⟨⟨(R u21 Z1053 21),Z5131,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u72 Z2055 72),(R (R Z7051 u10 10) u74 74),(R u72 Z2055 72),(R u72 Z2055 72)⟩,Z2852,Z3780⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4188,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1447,(R Z5594 u120 120),Z1447,Z1447⟩,⟨Z2358,(R (R Z7263 u10 10) u74 74),Z2358,Z2358⟩,Z3174⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4512,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R (R (R Z6749 u10 10) u16 16) u74 74) u80 80),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u121 Z2529 121),(R (R Z7484 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3281⟩,⟨⟨(R (R Z906 u2 2) u22 22),Z4690,(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨(R u101 Z1896 101),(R (R Z6917 u16 16) u80 80),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2683,Z3564⟩,⟨⟨Z1148,Z5177,Z1148,Z1148⟩,⟨(R u44 Z2128 44),Z7122,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R Z2884 u24 24),Z3829⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4296,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1512,(R Z5758 u36 36),Z1512,Z1512⟩,⟨Z2389,(R (R Z7290 u10 10) u74 74),Z2389,Z2389⟩,Z3197⟩,⟨⟨Z650,(R Z4556 u36 36),Z650,Z650⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6787 u16 16) u80 80),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2577,Z7754,Z2577,Z2577⟩,(R Z3311 u120 120)⟩,⟨⟨Z935,(R (R Z4956 u22 22) u36 36),Z935,Z935⟩,⟨(R u101 Z1941 101),Z6986,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u101 Z2738 101),Z3619⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z5366,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2214,Z7163,Z2214,Z2214⟩,(R u57 Z2951 57),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1379 91),Z5409,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2285 37),(R (R (R (R Z7200 u10 10) u16 16) u74 74) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3093⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4376,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1548,(R Z5788 u36 36),Z1548,Z1548⟩,⟨Z2435,(R (R Z7434 u16 16) u80 80),Z2435,Z2435⟩,Z3245⟩,⟨⟨(R Z722 u74 74),(R Z4608 u120 120),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1813,Z6870,Z1813,Z1813⟩,⟨Z2623,Z7794,Z2623,Z2623⟩,Z3375⟩,⟨⟨(R u88 Z1016 88),Z5083,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1999 101),Z7027,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2811,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4156,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z1403 27),(R (R Z5470 u22 22) u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2332,(R (R Z7247 u10 10) u74 74),Z2332,Z2332⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z544 91),(R Z4474 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1590 91),(R Z5863 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7464 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3269⟩,⟨⟨(R Z772 u80 80),Z4662,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1870 u108 108),(R (R (R (R Z6902 u10 10) u16 16) u74 74) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2654,Z3489⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5150 u36 36),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u57 Z2076 57),(R (R Z7068 u16 16) u80 80),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R Z2856 u120 120),Z3792⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4240 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1483,(R Z5671 u36 36),Z1483,Z1483⟩,⟨Z2369,(R (R Z7268 u10 10) u74 74),Z2369,Z2369⟩,Z3180⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4526,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u88 Z1647 88),(R (R Z6759 u10 10) u74 74),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2547,(R (R Z7488 u16 16) u80 80),Z2547,Z2547⟩,Z3285⟩,⟨⟨Z920,Z4704,Z920,Z920⟩,⟨(R u101 Z1901 101),(R (R Z6936 u16 16) u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2693,Z3570⟩,⟨⟨(R u21 Z1164 21),Z5184,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2164 u108 108),Z7131,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2931 121),Z3835⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z4312,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1527,(R Z5767 u36 36),Z1527,Z1527⟩,⟨Z2403,(R (R Z7303 u16 16) u80 80),Z2403,Z2403⟩,Z3202⟩,⟨⟨Z668,(R Z4568 u36 36),Z668,Z668⟩,⟨Z1753,(R (R Z6791 u16 16) u80 80),Z1753,Z1753⟩,⟨Z2581,Z7765,Z2581,Z2581⟩,(R Z3315 u120 120)⟩,⟨⟨(R u27 Z954 27),(R Z5018 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1961 37),Z6997,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2764,Z3635⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R Z5377 u36 36),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7169,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u57 Z2955 57),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4112,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1388 91),(R (R Z5433 u22 22) u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2304 101),(R (R Z7207 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4400,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u27 Z1554 27),Z5799,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2440 44),(R (R Z7445 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3252⟩,⟨⟨Z739,Z4624,Z739,Z739⟩,⟨Z1845,(R (R Z6884 u10 10) u74 74),Z1845,Z1845⟩,⟨Z2632,Z7808,Z2632,Z2632⟩,Z3382⟩,⟨⟨(R u88 Z1026 88),(R Z5090 u22 22),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R (R Z7038 u10 10) u16 16) u74 74) u80 80),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2824,Z3745⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4166,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1423 91),(R (R Z5490 u22 22) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2342,(R (R Z7253 u10 10) u74 74),Z2342,Z2342⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z554 91),Z4490,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1597 91),Z6722,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7476 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3273⟩,⟨⟨Z776,Z4672,Z776,Z776⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6908 u10 10) u74 74),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2662,Z3508⟩,⟨⟨(R u88 Z1135 88),(R Z5156 u36 36),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u121 Z2100 121),(R (R Z7076 u16 16) u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2864,Z3813⟩⟩,⟨⟨⟨Z139,Z4268,Z139,Z139⟩,⟨(R (R Z1498 u85 85) u89 89),Z5733,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2377,(R (R Z7278 u10 10) u74 74),Z2377,Z2377⟩,Z3186⟩,⟨⟨Z634,Z4536,Z634,Z634⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6770,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2557,Z7699,Z2557,Z2557⟩,Z3294⟩,⟨⟨Z925,(R Z4716 u120 120),Z925,Z925⟩,⟨(R u101 Z1932 101),(R (R Z6942 u16 16) u80 80),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R Z2699 u120 120),Z3579⟩,⟨⟨(R u88 Z1181 88),(R Z5248 u36 36),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2168 u74 74),Z7146,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2940 121),Z3854⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4328 u22 22),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1534,(R Z5771 u36 36),Z1534,Z1534⟩,⟨Z2411,Z7371,Z2411,Z2411⟩,Z3206⟩,⟨⟨Z679,(R (R Z4575 u36 36) u120 120),Z679,Z679⟩,⟨Z1761,Z6833,Z1761,Z1761⟩,⟨Z2585,Z7773,Z2585,Z2585⟩,Z3322⟩,⟨⟨(R u91 Z979 91),Z5026,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1971 37),Z7003,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R (R Z2778 u22 22) u38 38),Z3642⟩,⟨⟨(R (R Z1330 u10 10) u25 25),Z5382,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u44 Z2227 44),(R (R Z7178 u10 10) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2975 121),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4126,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1395 27),(R Z5452 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2313 101),(R (R Z7238 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z443 65),Z4428,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1566 27),(R Z5847 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2447 44),(R (R Z7450 u16 16) u80 80),(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R Z3260 u123 123)⟩,⟨⟨(R Z747 u16 16),Z4640,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1854,Z6891,Z1854,Z1854⟩,⟨(R Z2644 u123 123),Z7833,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3388⟩,⟨⟨Z1030,(R Z5100 u22 22),Z1030,Z1030⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z7047 u10 10) u74 74),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z2845,Z3754⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4176 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1428 91),(R Z5544 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2351 u38 38),(R (R Z7257 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3160⟩,⟨⟨Z560,(R Z4500 u120 120),Z560,Z560⟩,⟨(R Z1628 u24 24),Z6739,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u121 Z2516 121),(R (R Z7480 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3277⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4682,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u101 Z1892 101),(R (R Z6913 u10 10) u74 74),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2676,Z3517⟩,⟨⟨Z1139,Z5172,Z1139,Z1139⟩,⟨Z2112,(R (R Z7080 u16 16) u80 80),Z2112,Z2112⟩,Z2871,Z3824⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4280,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1503,Z5737,Z1503,Z1503⟩,⟨Z2381,(R (R Z7282 u10 10) u74 74),Z2381,Z2381⟩,Z3193⟩,⟨⟨(R Z642 u5 5),Z4544,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6782 u16 16) u80 80),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2568,Z7740,Z2568,Z2568⟩,Z3302⟩,⟨⟨Z931,Z4728,Z931,Z931⟩,⟨(R u101 Z1937 101),Z6951,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u37 (R u21 Z2716 21) 37),Z3614⟩,⟨⟨Z1193,(R Z5294 u120 120),Z1193,Z1193⟩,⟨(R u44 Z2175 44),Z7159,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2947 57),Z3861⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R Z4346 u22 22),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1539,(R (R Z5775 u36 36) u120 120),Z1539,Z1539⟩,⟨Z2418,(R (R Z7401 u16 16) u80 80),Z2418,Z2418⟩,Z3210⟩,⟨⟨Z705,(R Z4584 u36 36),Z705,Z705⟩,⟨(R Z1786 u36 36),Z6843,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2589,Z7784,Z2589,Z2589⟩,Z3339⟩,⟨⟨Z989,(R Z5038 u120 120),Z989,Z989⟩,⟨(R u101 Z1985 101),Z7010,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2798,Z3661⟩,⟨⟨(R (R Z1354 u74 74) u89 89),Z5394,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u44 Z2235 44),(R (R (R (R Z7191 u10 10) u16 16) u74 74) u80 80),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2979 121),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4088,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z1363 27),(R Z5404 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R (R (R Z7197 u10 10) u16 16) u74 74) u80 80),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u72 Z380 72),(R Z4364 u22 22),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1545,(R (R Z5783 u36 36) u120 120),Z1545,Z1545⟩,⟨Z2430,(R (R Z7408 u16 16) u80 80),Z2430,Z2430⟩,(R Z3234 u59 59)⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4598,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1808,Z6855,Z1808,Z1808⟩,⟨(R Z2616 u59 59),Z7790,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3359⟩,⟨⟨Z1013,(R Z5078 u36 36),Z1013,Z1013⟩,⟨(R u101 Z1996 101),Z7024,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2804,Z3691⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4150 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1400 27),(R (R Z5466 u22 22) u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2325,(R (R Z7244 u10 10) u74 74),Z2325,Z2325⟩,(R u121 Z3132 121)⟩,⟨⟨(R u27 Z522 27),Z4464,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1584 91),(R Z5853 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2469,(R (R Z7457 u16 16) u80 80),Z2469,Z2469⟩,Z3266⟩,⟨⟨Z768,(R Z4658 u120 120),Z768,Z768⟩,⟨Z1867,Z6897,Z1867,Z1867⟩,Z2649,Z3443⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5141,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R Z2058 u120 120),Z7057,(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R Z2853 u120 120),Z3784⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4192,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1455 21),(R Z5610 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2362,(R (R Z7264 u10 10) u74 74),Z2362,Z2362⟩,Z3175⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z4516 u36 36),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u88 Z1641 88),(R (R Z6754 u10 10) u74 74),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u121 Z2532 121),(R (R Z7485 u16 16) u80 80),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3282⟩,⟨⟨(R (R Z908 u2 2) u22 22),Z4692,(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,⟨(R u101 Z1897 101),Z6924,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2687,Z3566⟩,⟨⟨(R u21 Z1160 21),(R Z5179 u120 120),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u44 Z2131 44),Z7124,(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R Z2885 u24 24),Z3830⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4300 u120 120),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1513,(R Z5760 u36 36),Z1513,Z1513⟩,⟨Z2392,(R (R Z7292 u10 10) u74 74),Z2392,Z2392⟩,Z3198⟩,⟨⟨Z656,(R Z4560 u36 36),Z656,Z656⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R Z6788 u16 16) u80 80),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2578,Z7755,Z2578,Z2578⟩,(R Z3312 u120 120)⟩,⟨⟨Z936,Z4988,Z936,Z936⟩,⟨Z1958,Z6988,Z1958,Z1958⟩,(R u101 Z2740 101),Z3620⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R Z5373 u36 36),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R (R Z2217 u108 108) u123 123),Z7164,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u57 Z2952 57),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4100,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z1380 91),(R Z5412 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2290 37),(R (R (R (R Z7201 u10 10) u16 16) u74 74) u80 80),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3096⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4380,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1549,Z5789,Z1549,Z1549⟩,⟨(R u44 Z2436 44),(R (R Z7439 u16 16) u80 80),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3246⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4612,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1814,Z6873,Z1814,Z1814⟩,⟨Z2626,Z7803,Z2626,Z2626⟩,Z3376⟩,⟨⟨Z1018,(R Z5084 u120 120),Z1018,Z1018⟩,⟨(R u101 Z2000 101),Z7030,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2813,Z3727⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4160,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z1404 27),(R (R Z5472 u22 22) u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2335,(R (R Z7248 u10 10) u74 74),Z2335,Z2335⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z546 91),(R Z4476 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1591 91),(R Z5865 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7465 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3270⟩,⟨⟨(R Z773 u80 80),Z4664,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 Z1879 37),(R (R Z6903 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2656,Z3491⟩,⟨⟨(R u88 Z1132 88),(R (R Z5153 u36 36) u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u57 Z2083 57),(R (R Z7071 u16 16) u80 80),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R Z2857 u120 120),Z3795⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4248,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5710 u36 36),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2371,(R (R Z7269 u10 10) u74 74),Z2371,Z2371⟩,Z3181⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4528,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u88 Z1650 88),(R (R Z6760 u10 10) u74 74),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2548,Z7559,Z2548,Z2548⟩,Z3289⟩,⟨⟨Z922,Z4708,Z922,Z922⟩,⟨(R u101 Z1902 101),(R (R Z6937 u16 16) u80 80),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R Z2695 u120 120),Z3572⟩,⟨⟨Z1167,(R Z5187 u120 120),Z1167,Z1167⟩,⟨(R (R Z2165 u74 74) u108 108),Z7132,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u121 Z2932 121),Z3837⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R Z4316 u22 22),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1529,(R Z5768 u36 36),Z1529,Z1529⟩,⟨Z2404,Z7344,Z2404,Z2404⟩,Z3203⟩,⟨⟨Z669,(R Z4570 u36 36),Z669,Z669⟩,⟨Z1754,(R (R Z6792 u16 16) u80 80),Z1754,Z1754⟩,⟨Z2582,Z7770,Z2582,Z2582⟩,(R Z3316 u120 120)⟩,⟨⟨(R u91 Z971 91),(R Z5020 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1962 37),Z6999,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z2774 u38 38),Z3637⟩,⟨⟨(R (R u88 Z1249 88) u120 120),(R (R Z5378 u36 36) u120 120),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R Z2222 u123 123),Z7170,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u57 Z2956 57),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z1390 91),(R Z5441 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),(R (R Z7209 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z406,Z4404,Z406,Z406⟩,⟨(R u27 Z1558 27),Z5820,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2441 44),(R (R Z7447 u16 16) u80 80),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3257⟩,⟨⟨Z740,Z4628,Z740,Z740⟩,⟨Z1847,(R (R Z6886 u16 16) u80 80),Z1847,Z1847⟩,⟨Z2639,Z7809,Z2639,Z2639⟩,Z3384⟩,⟨⟨(R u88 Z1027 88),(R Z5091 u22 22),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z7043 u10 10) u74 74),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z2827,Z3746⟩⟩,⟨⟨⟨Z88,Z4168,Z88,Z88⟩,⟨(R u91 Z1424 91),(R Z5491 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2345,(R (R Z7254 u10 10) u74 74),Z2345,Z2345⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z555 91),Z4492,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1598 91),Z6723,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2490 57),(R (R Z7477 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3274⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4676,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1889 101),(R (R Z6909 u10 10) u74 74),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2665,Z3509⟩,⟨⟨(R u88 Z1136 88),Z5158,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u121 Z2102 121),(R (R Z7077 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2865,Z3816⟩⟩,⟨⟨⟨Z141,Z4272,Z141,Z141⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5734 u120 120),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2378,(R (R Z7279 u10 10) u74 74),Z2378,Z2378⟩,Z3187⟩,⟨⟨Z637,(R Z4538 u120 120),Z637,Z637⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6773,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2558,Z7701,Z2558,Z2558⟩,Z3296⟩,⟨⟨Z927,(R Z4720 u120 120),Z927,Z927⟩,⟨(R u101 Z1933 101),(R (R Z6943 u16 16) u80 80),(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2700,Z3589⟩,⟨⟨(R u88 Z1182 88),Z5256,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R (R Z2169 u74 74) u108 108),Z7147,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z2942 121),Z3858⟩⟩,⟨⟨⟨Z298,(R (R Z4332 u22 22) u36 36),Z298,Z298⟩,⟨Z1535,(R Z5772 u36 36),Z1535,Z1535⟩,⟨Z2414,Z7385,Z2414,Z2414⟩,Z3207⟩,⟨⟨Z680,(R (R Z4576 u36 36) u120 120),Z680,Z680⟩,⟨Z1762,Z6839,Z1762,Z1762⟩,⟨Z2586,Z7774,Z2586,Z2586⟩,Z3325⟩,⟨⟨(R u91 Z980 91),Z5029,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1972 37),Z7005,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2784,Z3644⟩,⟨⟨(R (R Z1331 u10 10) u25 25),Z5383,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u44 Z2229 44),(R (R Z7180 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2976 121),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4132 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z1396 27),(R (R Z5454 u22 22) u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2316 101),(R (R Z7239 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z447 65),(R Z4432 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1570 27),(R Z5848 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2449,(R (R Z7451 u16 16) u80 80),Z2449,Z2449⟩,(R Z3262 u123 123)⟩,⟨⟨Z761,Z4644,Z761,Z761⟩,⟨Z1856,Z6892,Z1856,Z1856⟩,⟨(R Z2645 u123 123),Z7834,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3390⟩,⟨⟨Z1031,Z5108,Z1031,Z1031⟩,⟨Z2042,(R (R Z7048 u10 10) u74 74),Z2042,Z2042⟩,Z2847,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4178,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1429 91),(R Z5548 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2353 u38 38),(R (R Z7259 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3166⟩,⟨⟨Z565,Z4502,Z565,Z565⟩,⟨(R Z1629 u16 16),Z6742,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u121 Z2519 121),(R (R Z7481 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3278⟩,⟨⟨Z883,Z4684,Z883,Z883⟩,⟨(R u101 Z1893 101),(R (R Z6914 u10 10) u74 74),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2677,Z3519⟩,⟨⟨Z1140,(R Z5174 u120 120),Z1140,Z1140⟩,⟨Z2117,(R (R Z7081 u16 16) u80 80),Z2117,Z2117⟩,Z2873,Z3826⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4284,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1504,Z5751,Z1504,Z1504⟩,⟨Z2382,(R (R Z7283 u10 10) u74 74),Z2382,Z2382⟩,Z3194⟩,⟨⟨(R Z643 u5 5),Z4548,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6783 u16 16) u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2570,Z7742,Z2570,Z2570⟩,Z3303⟩,⟨⟨Z932,Z4732,Z932,Z932⟩,⟨(R u101 Z1938 101),Z6956,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u101 Z2729 101),Z3615⟩,⟨⟨Z1194,Z5295,Z1194,Z1194⟩,⟨(R u44 Z2179 44),Z7160,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u57 Z2948 57),Z3862⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z4348 u22 22),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1540,(R Z5776 u36 36),Z1540,Z1540⟩,⟨Z2420,(R (R Z7402 u16 16) u80 80),Z2420,Z2420⟩,Z3211⟩,⟨⟨Z706,(R Z4586 u36 36),Z706,Z706⟩,⟨(R Z1787 u36 36),Z6847,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2591,Z7786,Z2591,Z2591⟩,Z3341⟩,⟨⟨Z992,Z5039,Z992,Z992⟩,⟨(R u101 Z1986 101),Z7011,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R Z2800 u120 120),Z3663⟩,⟨⟨(R Z1355 u89 89),(R Z5399 u120 120),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u44 Z2236 44),(R (R (R (R Z7192 u10 10) u16 16) u74 74) u80 80),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2980 121),Z4060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24248 ok24248)
