import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s33663 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457327) (lf 140749300170800) (lf 90117)) (node (lf 12148088997) (lf 1080977169192976462) (lf 12148088997) (lf 12148088997)) (node (lf 1026932878448541828) (lf 9298185936127558189114) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789388489) (lf 1022425979681292348) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1646737) (lf 3391835) (lf 1646737) (lf 1646737)) (node (lf 1062946280492531852) (lf 1135030260460388448) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 112713499443340) (lf 1144031961552699476) (lf 112713499443340) (lf 112713499443340)) (node (lf 1974385) (lf 7231916387398939181068) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 102263641554990) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 1080983764853276718) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134423) (lf 1022408384273760268) (lf 14430134423) (lf 14430134423)) (node (lf 2023655) (lf 6125057704176870785044) (lf 2023655) (lf 2023655))) (node (node (lf 14698373275) (lf 981884783385329718) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 9298077847537477845046) (lf 12685107381) (lf 12685107381)) (node (lf 15101272225) (lf 1022425977802244128) (lf 15101272225) (lf 15101272225)) (node (lf 17249050849) (lf 7969840204539308245024) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335431) (lf 3326265) (lf 8560145037491505184828) (lf 1335431)) (node (lf 819747502366670982) (lf 125351037140997) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8486466154191170060422) (lf 1035940071327039564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 140754334236734) (lf 1958125) (lf 1958125))) (node (node (lf 13624270987) (lf 3309929) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 1135039055815114757) (lf 1450033) (lf 1450033)) (node (lf 1071970524325265550) (lf 1135033558256894036) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153054011731804336) (lf 1044912086343876620) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12147957909) (lf 125353386082350) (lf 12147957909) (lf 12147957909)) (node (lf 101717107859607) (lf 9297978767246163886132) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384921) (lf 140752723230734) (lf 14564384921) (lf 14564384921)) (node (lf 17248985305) (lf 7231979442191768993812) (lf 17248985305) (lf 17248985305))) (node (node (lf 103364831641740) (lf 102260219002885) (lf 103364831641740) (lf 103364831641740)) (node (lf 34638576148527) (lf 9298140897932261146678) (lf 34638576148527) (lf 34638576148527)) (node (lf 59930162274341) (lf 124805576261668) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260681) (lf 747687703466000420) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1351813) (lf 3178821) (lf 1153040264614051902) (lf 1351813)) (node (lf 11342766245) (lf 1026938371845161046) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 8412724216084984234060) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 1044959922616074328) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171471) (lf 3473779) (lf 1171471) (lf 1171471)) (node (lf 12550856883) (lf 837769590141796398) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298454544) (lf 8486529214475047567450) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056439) (lf 1153009475066789902) (lf 2056439) (lf 2056439))) (node (node (lf 5972893719) (lf 927840488345157684) (lf 5972893719) (lf 5972893719)) (node (lf 3825639449) (lf 9298086853637220974644) (lf 3825639449) (lf 3825639449)) (node (lf 6107603021) (lf 1044916485665652756) (lf 6107603021) (lf 6107603021)) (node (lf 1024123) (lf 7969840199041750106134) (lf 1024123) (lf 1024123))) (node (node (lf 1564827) (lf 1144016568994218042) (lf 1564827) (lf 1564827)) (node (lf 4094107681) (lf 7896125300132025040954) (lf 4094107681) (lf 4094107681)) (node (lf 65427989127207) (lf 1022435873809694758) (lf 65427989127207) (lf 65427989127207)) (node (lf 3227925) (lf 8560262117887677497380) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598033) (lf 3211601) (lf 598033) (lf 598033)) (node (lf 1400971) (lf 1080983766396960858) (lf 1400971) (lf 1400971)) (node (lf 14698504387) (lf 1144027563506171982) (lf 14698504387) (lf 14698504387)) (node (lf 7584211047) (lf 6051207673089068548108) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 3473791) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593222676) (lf 1144026463994478638) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972254741) (lf 9372081019704308629600) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 882783597659455502) (lf 7852564533) (lf 7852564533))) (node (node (lf 14564139161) (lf 1080962875676033076) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 9298185932829023305780) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2089185) (lf 1022413882771505178) (lf 2089185) (lf 2089185)) (node (lf 1139548161054703804) (lf 1153011675298037792) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2617548835) (lf 1035940071326973957) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1035930175722389562) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 1022420481854636088) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244321) (lf 140748629082150) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155655) (lf 3391797) (lf 1153024871048380472) (lf 155655)) (node (lf 1368103) (lf 1135020364117164039) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 9372026955618059157562) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175145129) (lf 1022435875286089788) (lf 16175145129) (lf 16175145129))) (node (node (lf 7379454317793767374980) (lf 3318163) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189349415) (lf 1035953267681312868) (lf 26941189349415) (lf 26941189349415)) (node (lf 129756131000460) (lf 1080983764853276756) (lf 129756131000460) (lf 129756131000460)) (node (lf 13577312605488510795824) (lf 8560117989505461846028) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 113258623778862) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 1135030259721961518) (lf 34638441930791) (lf 34638441930791)) (node (lf 16577650839) (lf 882782501033508876) (lf 16577650839) (lf 16577650839)) (node (lf 17114783959) (lf 8560027921910960783380) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403094669) (lf 1035927978779656246) (lf 10403094669) (lf 10403094669)) (node (lf 16980091067) (lf 9298086854736732602422) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 140752723378208) (lf 827491) (lf 827491)) (node (lf 3187075) (lf 882793493264105504) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3473723) (lf 1153030368875036732) (lf 1597579)) (node (lf 1035927981061849222) (lf 126450682986501) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528773) (lf 8043744298613848326220) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 1044959921273897028) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 3457387) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795094032) (lf 1144046255808168048) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 44535523155985) (lf 1144052852273938516) (lf 44535523155985) (lf 44535523155985)) (node (lf 958515) (lf 7231790287708884205582) (lf 958515) (lf 958515))) (node (node (lf 10256632912558071889926) (lf 138546786975749) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135801968320663) (lf 8043618184630142189620) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 1022408384810631188) (lf 1794139) (lf 1794139)) (node (lf 16443449529) (lf 7969876226739257507860) (lf 16443449529) (lf 16443449529))) (node (node (lf 1319067) (lf 981886982274367546) (lf 1319067) (lf 1319067)) (node (lf 12819325111) (lf 8855446061760190873654) (lf 12819325111) (lf 12819325111)) (node (lf 107598382910851810972958756) (lf 140752723410980) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195149) (lf 1153018272636338212) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3342661) (lf 1044942872669454404) (lf 188423)) (node (lf 11879653541) (lf 1135024762902249558) (lf 11879653541) (lf 11879653541)) (node (lf 1044953874296258756) (lf 9371954907919625748556) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315693645) (lf 5903597691702104670220) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961593089371192508422) (lf 3187075) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550824083) (lf 1026920777309929518) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 9298194960918998990938) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 6936723447322287325198) (lf 2056419) (lf 2056419))) (node (node (lf 3825475609) (lf 98965106884660) (lf 3825475609) (lf 3825475609)) (node (lf 12416639157) (lf 1135006070466052148) (lf 12416639157) (lf 12416639157)) (node (lf 8389402709) (lf 1022407285433204758) (lf 8389402709) (lf 8389402709)) (node (lf 2072827) (lf 140747555340310) (lf 2072827) (lf 2072827))) (node (node (lf 1564815) (lf 112159112200268) (lf 1564815) (lf 1564815)) (node (lf 1441185969646010416) (lf 8486421110491804434490) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 108203214782563297027211302) (lf 1022418282294476848) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162391) (lf 7010591501604692099110) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79791760605869320014184452) (lf 3375445) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12685025451) (lf 1144034160575987717) (lf 12685025451) (lf 12685025451)) (node (lf 44535388921869) (lf 9298140911126400680014) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735143) (lf 6493974566855176880140) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 100064618266629) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995733) (lf 1135020364117164078) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 9372026978707803340900) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007221) (lf 140747018469390) (lf 2007221) (lf 2007221))) (node (node (lf 10404369013426299748362) (lf 1135006071204577332) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105016045559963) (lf 9298239976024551850036) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794255) (lf 1022421579353014298) (lf 1794255) (lf 1794255)) (node (lf 1720444884832141374) (lf 6936768493214165762080) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12013838499) (lf 1135019264605519877) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021443) (lf 8265105217603160948794) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454227529) (lf 1022425979412856888) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195173) (lf 1153022671488221232) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548875) (lf 3408183) (lf 1153029269094957112) (lf 548875)) (node (lf 30239724199971) (lf 117653516222469) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217785703672605851654) (lf 8265069198701746569292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007725) (lf 140752723607612) (lf 1007725) (lf 1007725))) (node (node (lf 5033271307) (lf 3457381) (lf 5033271307) (lf 5033271307)) (node (lf 61026184060967) (lf 1135032459483644004) (lf 61026184060967) (lf 61026184060967)) (node (lf 43435743043599) (lf 1035951066443415636) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192074417) (lf 846753701128798220) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7748434236364146507923) (lf 8926167086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1080990361923141678) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 140752723214348) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 7969786154746709934100) (lf 16577650871) (lf 16577650871))) (node (node (lf 12684894357) (lf 1135007170581987382) (lf 12684894357) (lf 12684894357)) (node (lf 2072765) (lf 1080963973643927606) (lf 2072765) (lf 2072765)) (node (lf 1876195) (lf 1022418281489170468) (lf 1876195) (lf 1876195)) (node (lf 3416479) (lf 972865486348484640) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 1153040264479834172) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 131950321729620) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 8855401037858544992332) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 1044959921408114758) (lf 1958059) (lf 1958059))) (node (node (lf 1207006482650996740) (lf 3375473) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1466419) (lf 1144052852877934716) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 9298185951520720978006) (lf 53331750412305) (lf 53331750412305)) (node (lf 811059) (lf 6936651389728249266190) (lf 811059) (lf 811059))) (node (node (lf 12282175639) (lf 139647037456430) (lf 12282175639) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 9371783757939645825076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569931) (lf 1022421578950361108) (lf 14698569931) (lf 14698569931)) (node (lf 15638143161) (lf 6789122477532624715798) (lf 15638143161) (lf 15638143161))) (node (node (lf 12819112079) (lf 1035930177802911802) (lf 12819112079) (lf 12819112079)) (node (lf 139650796044470) (lf 9298185933928534933558) (lf 139650796044470) (lf 139650796044470)) (node (lf 134705812644005) (lf 846767996055027750) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326221) (lf 1153024869706203172) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1237127) (lf 3260743) (lf 140750776565830) (lf 1237127)) (node (lf 15637815465) (lf 1008926172358901850) (lf 15637815465) (lf 15637815465)) (node (lf 6107553867) (lf 9298194953222417596492) (lf 6107553867) (lf 6107553867)) (node (lf 16175177933) (lf 1152999579327774732) (lf 16175177933) (lf 16175177933))) (node (node (lf 927820697673220230) (lf 3416479) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538930286629) (lf 102260219002926) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 8486529217773582450784) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 792711605111881742) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 981883683739484212) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 8412697181293080428596) (lf 12416622745) (lf 12416622745)) (node (lf 15101288663) (lf 1022420479572934678) (lf 15101288663) (lf 15101288663)) (node (lf 2072701) (lf 1153024869035114522) (lf 2072701) (lf 2072701))) (node (node (lf 6509830161) (lf 963882479503720524) (lf 6509830161) (lf 6509830161)) (node (lf 1441184869865881632) (lf 927843783457488954) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 135805189808295) (lf 124806381568048) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293463) (lf 7010609516003201613862) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384583) (lf 3424599) (lf 1384583) (lf 1384583)) (node (lf 11879620749) (lf 1026943869403299936) (lf 11879620749) (lf 11879620749)) (node (lf 59928820162629) (lf 9371954909019137376334) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735087) (lf 6125057699778824273932) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 138547525812229) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 131948912214062) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384979) (lf 9372081028500401651824) (lf 14564384979) (lf 14564384979)) (node (lf 2023543) (lf 6789077440436839301140) (lf 2023543) (lf 2023543))) (node (node (lf 1794203) (lf 837769595309211702) (lf 1794203) (lf 1794203)) (node (lf 9224218816401005428890) (lf 8412553067204515938358) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2089167) (lf 1022408385615937568) (lf 2089167) (lf 2089167)) (node (lf 17249067199) (lf 6936804522011184791584) (lf 17249067199) (lf 17249067199))) (node (node (lf 55528894275619) (lf 1144026464464650316) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 8486484160886587736122) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960214593576) (lf 140752723574840) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3162407) (lf 1153025970023153712) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 7231979464182001549372) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 119855827861588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 963882476215369804) (lf 127008023044291) (lf 127008023044291)) (node (lf 909355) (lf 104460249071678) (lf 909355) (lf 909355))) (node (node (lf 9597722763) (lf 3457383) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 1135033558861054054) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920480632667160590) (lf 1080989262411497556) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1153054011731837160) (lf 1153025967607234572) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182836929063844724740) (lf 119855827861550) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957927) (lf 1144052852273938478) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210438467608) (lf 846754801915494414) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577798361) (lf 846758099175309332) (lf 16577798361) (lf 16577798361))) (node (node (lf 87971266199692) (lf 918836583665713157) (lf 87971266199692) (lf 87971266199692)) (node (lf 8523341883) (lf 8412679167994082541622) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 1130507971080994852) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 6789149506826970382372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 303109) (lf 3473729) (lf 8560172060188781084734) (lf 303109)) (node (lf 7046766629) (lf 138547525812308) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 8412697194487219961932) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 127558583386192) (lf 2056363) (lf 2056363))) (node (node (lf 13758472331) (lf 3482023) (lf 13758472331) (lf 13758472331)) (node (lf 12282405043) (lf 981883680853491758) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 8412724223781565628506) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056437) (lf 6493974567954688507918) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 837768495663366196) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 8265060178308352278580) (lf 3825655861) (lf 3825655861)) (node (lf 1126020317460381850) (lf 1022425976996937748) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1108019664322756792) (lf 1153009475603660822) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12819062935) (lf 1135009369605242938) (lf 12819062935) (lf 12819062935)) (node (lf 4228325425) (lf 9372026953419035902006) (lf 4228325425) (lf 4228325425)) (node (lf 8707908163813707907236) (lf 1022424878693253158) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260687) (lf 7305793448880598712356) (lf 3260687) (lf 3260687)))) (node (node (node (lf 204805) (lf 3440975) (lf 204805) (lf 204805)) (node (lf 3154468875) (lf 1035947767908483077) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 981897974504915022) (lf 13758980235) (lf 13758980235)) (node (lf 1941733) (lf 7231790286609372577804) (lf 1941733) (lf 1941733))) (node (node (lf 3288473615) (lf 3359103) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 1144016568389681198) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 9298194964217533874272) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566565) (lf 7969840194643703595022) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393365) (lf 1026919680013271092) (lf 12416393365) (lf 12416393365)) (node (lf 33539064487979) (lf 8486511179185817124916) (lf 33539064487979) (lf 33539064487979)) (node (lf 17114603735) (lf 1044959918186889238) (lf 17114603735) (lf 17114603735)) (node (lf 1153060609606975724) (lf 7231862355198526914592) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1843361) (lf 1008918475643289676) (lf 1843361) (lf 1843361)) (node (lf 13356277955) (lf 9371873833230728282170) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 140752723509296) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244315) (lf 7305793449980110340134) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1384581) (lf 3227993) (lf 1384581) (lf 1384581)) (node (lf 15906250893) (lf 1080987064931844192) (lf 15906250893) (lf 15906250893)) (node (lf 100344827885064449117683724) (lf 9372081009808703979598) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175194319) (lf 7305649320498383061004) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 98965106622510) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 1080981565829988398) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384919) (lf 1022398488668962828) (lf 14564384919) (lf 14564384919)) (node (lf 7986798679) (lf 720657309608706068) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627475) (lf 100061195714565) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 7896125297933001785398) (lf 8389107771) (lf 8389107771)) (node (lf 6510288929) (lf 1022420480244023328) (lf 6510288929) (lf 6510288929)) (node (lf 141304359002353) (lf 7969822190140798730272) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11342749859) (lf 981897977524863054) (lf 11342749859) (lf 11342749859)) (node (lf 125907840344261) (lf 8486511182484352008250) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404873) (lf 882808887701962812) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326247) (lf 1153029268558086192) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 1153040263674527792) (lf 155653)) (node (lf 15369314469) (lf 1080977169327194190) (lf 15369314469) (lf 15369314469)) (node (lf 1026932878649892996) (lf 9371972912422530613306) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638241481) (lf 103360737443900) (lf 15638241481) (lf 15638241481))) (node (node (lf 1384601) (lf 3490139) (lf 1384601) (lf 1384601)) (node (lf 1062952877965000844) (lf 1144037459580928096) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1062962225558880396) (lf 1008926169741606996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129454063665) (lf 792710505600253964) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 112159112134702) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 1135026961187029038) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 846753702403866636) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023639) (lf 6936714443421567451156) (lf 2023639) (lf 2023639))) (node (node (lf 10805797013) (lf 1008906381015384118) (lf 10805797013) (lf 10805797013)) (node (lf 12685107381) (lf 9371864823832450269238) (lf 12685107381) (lf 12685107381)) (node (lf 17248821409) (lf 124805307826208) (lf 17248821409) (lf 17248821409)) (node (lf 17248952545) (lf 1153024869437767712) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597575) (lf 3359035) (lf 1153025970828460092) (lf 1597575)) (node (lf 1035920284480454790) (lf 125353251864660) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489772093574) (lf 1080976068271833164) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941731) (lf 1022425980218163268) (lf 1941731) (lf 1941731))) (node (node (lf 11476885643) (lf 3342697) (lf 11476885643) (lf 11476885643)) (node (lf 3288719401) (lf 1135039056419192944) (lf 3288719401) (lf 3288719401)) (node (lf 44535523156041) (lf 1144040757645852756) (lf 44535523156041) (lf 44535523156041)) (node (lf 1153054011597586608) (lf 140746884251660) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 810731505810817156) (lf 126452763508782) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669463) (lf 9371765743541136310324) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272265) (lf 140754333843470) (lf 15101272265) (lf 15101272265)) (node (lf 17248985273) (lf 8560145015501272629268) (lf 17248985273) (lf 17248985273))) (node (node (lf 10805797015) (lf 102263507550266) (lf 10805797015) (lf 10805797015)) (node (lf 69823216705591) (lf 9371927874227233570870) (lf 69823216705591) (lf 69823216705591)) (node (lf 64328208785445) (lf 90168208523300) (lf 64328208785445) (lf 64328208785445)) (node (lf 3293449) (lf 1153012775078117412) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3195205) (lf 1153049060707205182) (lf 1613957)) (node (lf 11879653543) (lf 1080981567373705302) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 8486511192379956658252) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 140752723837016) (lf 8389533805) (lf 8389533805))) (node (node (lf 43433863553039) (lf 3539315) (lf 43433863553039) (lf 43433863553039)) (node (lf 12282388643) (lf 918834384642424878) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461164236816) (lf 8855464095949909688410) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023651) (lf 7231862345302922264590) (lf 2023651) (lf 2023651))) (node (node (lf 2214797333) (lf 98961684070405) (lf 2214797333) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 981883680853753908) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8389353557) (lf 140752723279892) (lf 8389353557) (lf 8389353557)) (node (lf 1040507) (lf 1153024868766679062) (lf 1040507) (lf 1040507))) (node (node (lf 12819030159) (lf 927853682350473292) (lf 12819030159) (lf 12819030159)) (node (lf 4094042145) (lf 8043699252721969889338) (lf 4094042145) (lf 4094042145)) (node (lf 57731273252903) (lf 1044959919260631078) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277077) (lf 6936768496512700645414) (lf 3277077) (lf 3277077)))) (node (node (node (lf 335897) (lf 3244369) (lf 335897) (lf 335897)) (node (lf 12550758563) (lf 1135026961187028997) (lf 12550758563) (lf 12550758563)) (node (lf 14698504331) (lf 8855401038958056620110) (lf 14698504331) (lf 14698504331)) (node (lf 8523751535) (lf 7231799293808627335180) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288604689) (lf 3506559) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740197) (lf 963883575726948398) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704818709) (lf 9298194966416557129828) (lf 5704818709) (lf 5704818709)) (node (lf 7852433461) (lf 8560172033800502018062) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 1135006070465789957) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 9371972909123995729972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698602703) (lf 1022418280818081818) (lf 14698602703) (lf 14698602703)) (node (lf 2089087) (lf 7969741125347505913888) (lf 2089087) (lf 2089087))) (node (node (lf 3422871587) (lf 1035940073541779532) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 1080966172667183162) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 1022421581366280248) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277089) (lf 6936804530807277813808) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548871) (lf 3424565) (lf 7231979461982978293816) (lf 548871)) (node (lf 30239724216359) (lf 1135020364855738446) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630151012419) (lf 9372080998813587701818) (lf 56630151012419) (lf 56630151012419)) (node (lf 8855486620552901755048) (lf 1044938474623098940) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 26941189349391) (lf 1080989263955099748) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 1135026961187029076) (lf 1695823) (lf 1695823)) (node (lf 13577312605488242360368) (lf 1153022669072302092) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14161207443) (lf 113254932529159) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930775) (lf 1144037459110920238) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116066455) (lf 124803965648908) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783927) (lf 1153011674492731412) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684845205) (lf 1035927978913873974) (lf 12684845205) (lf 12684845205)) (node (lf 1548469) (lf 981884780365381686) (lf 1548469) (lf 1548469)) (node (lf 843875) (lf 140754333990944) (lf 843875) (lf 843875)) (node (lf 3195139) (lf 7969876233336327274528) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3506491) (lf 972880879511273532) (lf 1335443)) (node (lf 1384489) (lf 126452763508820) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 8265105227498765598796) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 140752723673156) (lf 1958115) (lf 1958115))) (node (node (lf 1206973497100812292) (lf 3506539) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16174686377) (lf 1144052852273938437) (lf 16174686377) (lf 16174686377)) (node (lf 53331750412361) (lf 9298140915524447191126) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007735) (lf 8559955861018387841038) (lf 1007735) (lf 1007735))) (node (node (lf 10256777027746147745798) (lf 138547391594542) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 7010591510958326464662) (lf 8264979113515059462196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107586587) (lf 1022418280415428628) (lf 6107586587) (lf 6107586587)) (node (lf 17248887001) (lf 8560172037099036901396) (lf 17248887001) (lf 17248887001))) (node (node (lf 10805764239) (lf 981886982408585274) (lf 10805764239) (lf 10805764239)) (node (lf 140200551866551) (lf 9298167919530025418806) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678058756990325784612) (lf 140754334023716) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244301) (lf 7231952429390097743908) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3162439) (lf 140750642348100) (lf 319495)) (node (lf 12416524453) (lf 1144031962157006934) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 8486529206778466173004) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 6051171644292049518604) (lf 8389501005) (lf 8389501005))) (node (node (lf 81605370723237347941498886) (lf 3219847) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 6863008549520194945170) (lf 1135007169977434158) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 9298239996915272777818) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 747675608838094862) (lf 2056403) (lf 2056403))) (node (node (lf 5972959257) (lf 963869285229969460) (lf 5972959257) (lf 5972959257)) (node (lf 12416639145) (lf 1144013269855010868) (lf 12416639145) (lf 12416639145)) (node (lf 8389402701) (lf 1022408384944848918) (lf 8389402701) (lf 8389402701)) (node (lf 2089211) (lf 1153018271965249562) (lf 2089211) (lf 2089211))) (node (node (lf 855771900466610318) (lf 112159246417996) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1441185969646010400) (lf 8855355991966666555450) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 131407277777063) (lf 846773493613166640) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211543) (lf 7231952430489609371686) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 11879669901) (lf 1144034161046044762) (lf 11879669901) (lf 11879669901)) (node (lf 5167996997) (lf 8412724217184495861838) (lf 5167996997) (lf 5167996997)) (node (lf 7449927759) (lf 7231844329804901122060) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715087) (lf 9060384773) (lf 10805715087) (lf 10805715087)) (node (lf 99517816152213) (lf 1144027563506122798) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788998) (lf 9372081021903331885156) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980549861) (lf 1153040261392826382) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269907) (lf 1144013270325116980) (lf 1269907) (lf 1269907)) (node (lf 9224227824150620029098) (lf 9372026952319524274228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2089179) (lf 1130507970409906202) (lf 2089179) (lf 2089179)) (node (lf 1720444884832075838) (lf 7010555469509138186272) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12013854883) (lf 1135019265209892940) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 9298122885732774887482) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227497) (lf 101161714188344) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227941) (lf 7010609521500759752752) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 972878680488017976) (lf 286739)) (node (lf 56628003266595) (lf 117656804573268) (lf 56628003266595) (lf 56628003266595)) (node (lf 98531217821732469624815622) (lf 8412643151291691417676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 140750105829436) (lf 892971) (lf 892971))) (node (node (lf 1812062219) (lf 3359079) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994319) (lf 1144039658604183652) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758551622) (lf 1080987063388209236) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 141303419363505) (lf 1153024868095590412) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220629) (lf 9060384814) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 1135033558256893998) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 140754333827084) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249001705) (lf 1153018271562596372) (lf 17249001705) (lf 17249001705))) (node (node (lf 12684894349) (lf 1135007170716205110) (lf 12684894349) (lf 12684894349)) (node (lf 1564735) (lf 1135007169977679926) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 846766896543399972) (lf 1892579) (lf 1892579)) (node (lf 3449251) (lf 140748226428960) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1153049060572987452) (lf 1089541)) (node (lf 7046766631) (lf 131950455947348) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 9298122895628379537484) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 140752723689542) (lf 1859787) (lf 1859787))) (node (node (lf 9731940491) (lf 3408241) (lf 9731940491) (lf 9731940491)) (node (lf 3691421747) (lf 918833285130780718) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434513) (lf 9371981935014948159574) (lf 62127843434513) (lf 62127843434513)) (node (lf 679987) (lf 1153003977508569102) (lf 679987) (lf 679987))) (node (node (lf 12282159251) (lf 819754097153851444) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 918833285667848244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569883) (lf 1130507970007253012) (lf 14698569883) (lf 14698569883)) (node (lf 1153056760913527000) (lf 720658409120333846) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1319055) (lf 1080966174076698682) (lf 1319055) (lf 1319055)) (node (lf 4228358201) (lf 9371972910223507357750) (lf 4228358201) (lf 4228358201)) (node (lf 128108474179749) (lf 1022420480646676518) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162383) (lf 7231979450987862016036) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1368199) (lf 3342663) (lf 140751984590928) (lf 1368199)) (node (lf 15637881001) (lf 1026940568519524357) (lf 15637881001) (lf 15637881001)) (node (lf 13893214411) (lf 9298239989218691383372) (lf 13893214411) (lf 13893214411)) (node (lf 1974509) (lf 5903624713299868942348) (lf 1974509) (lf 1974509))) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 981886979388424238) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569923) (lf 8855464099248444571744) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 1153018271159943182) (lf 1728691) (lf 1728691))) (node (node (lf 12416393367) (lf 981883683873701940) (lf 12416393367) (lf 12416393367)) (node (lf 833265998702641304) (lf 8855419039062914973748) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101288655) (lf 1022424877619511318) (lf 15101288655) (lf 15101288655)) (node (lf 8389566573) (lf 1153025968546758682) (lf 8389566573) (lf 8389566573))) (node (node (lf 1297089471455625232) (lf 981896874993221637) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1597507) (lf 8265069188806141919290) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 1022435874480783408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326231) (lf 1153024869840420902) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646727) (lf 3473751) (lf 1646727) (lf 1646727)) (node (lf 15906250917) (lf 1035951068523839584) (lf 15906250917) (lf 15906250917)) (node (lf 44535388872717) (lf 9298185947122674466894) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 6493992581253686394892) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879587985) (lf 138547391594503) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025317) (lf 138546787287086) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 138001326563388) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800679) (lf 7969669061156398088212) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627475) (lf 918834388467810358) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 9297996782744185028662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144037465285902542) (lf 1022413883174158368) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 17114783935) (lf 7010591498306157215776) (lf 17114783935) (lf 17114783935))) (node (node (lf 55528894308389) (lf 1144026464598868044) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115941660810297348) (lf 8855419042361449857082) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404901) (lf 140754334187576) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211559) (lf 7305793455477668479024) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 7305766440476973973564) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 123151745449989) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 981896874993287244) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 124807321092158) (lf 811051) (lf 811051))) (node (node (lf 10403029131) (lf 3539303) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 1135033558995271782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040714439) (lf 1135032458745249876) (lf 16040714439) (lf 16040714439)) (node (lf 9445818464107210014896) (lf 7305793435686459179020) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10182981044251920580612) (lf 123154228576302) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957911) (lf 7527091336166825705524) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210304249880) (lf 1022424877082640398) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577798329) (lf 7969840197942238478356) (lf 16577798329) (lf 16577798329))) (node (node (lf 103364831690900) (lf 918836587491065914) (lf 103364831690900) (lf 103364831690900)) (node (lf 4228309039) (lf 9298122883533751631926) (lf 4228309039) (lf 4228309039)) (node (lf 59930430971941) (lf 1022424878559035428) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178761) (lf 7010510435711887654948) (lf 3178761) (lf 3178761)))) (node (node (node (lf 565253) (lf 3522881) (lf 1153029269497610302) (lf 565253)) (node (lf 3825606697) (lf 139646433132549) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 8855419052257054507084) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 17180680272) (lf 1663147) (lf 1663147))) (node (node (lf 1187981) (lf 3359091) (lf 1187981) (lf 1187981)) (node (lf 12550840499) (lf 1008905279020367918) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192721) (lf 8855446081551400173658) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007267) (lf 7231844330904412749838) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 918833288956182580) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813353) (lf 8855355988668131672116) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510305365) (lf 81370504888340) (lf 6510305365) (lf 6510305365)) (node (lf 1153056760108089528) (lf 1153018271696814102) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1269911) (lf 1135009369000722439) (lf 1269911) (lf 1269911)) (node (lf 4228325409) (lf 9372080996614564446262) (lf 4228325409) (lf 4228325409)) (node (lf 9003056068993060733092) (lf 1022425978204897318) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326223) (lf 882795692287361060) (lf 3326223) (lf 3326223)))) (node (node (node (lf 335877) (lf 3457359) (lf 335877) (lf 335877)) (node (lf 3959775267) (lf 1035947769988956250) (lf 3959775267) (lf 3959775267)) (node (lf 13893198019) (lf 1008919572671791182) (lf 13893198019) (lf 13893198019)) (node (lf 16980484301) (lf 666609716033650700) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957263) (lf 3383707) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 112155823800366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385285) (lf 9371981940512506298464) (lf 5973385285) (lf 5973385285)) (node (lf 8389566549) (lf 1153024868229808142) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877013) (lf 1026919677798285319) (lf 14563877013) (lf 14563877013)) (node (lf 33539064487963) (lf 8855446060660679245876) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843415) (lf 140752723296278) (lf 1843415) (lf 1843415)) (node (lf 9445872513900345131196) (lf 738678305187987488) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15100813465) (lf 1008918475777507404) (lf 15100813465) (lf 15100813465)) (node (lf 13624713411) (lf 981886979388637242) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 140749300523056) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277083) (lf 882796791798988838) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1646725) (lf 3277145) (lf 1646725) (lf 1646725)) (node (lf 12684927117) (lf 1135030259721961477) (lf 12684927117) (lf 12684927117)) (node (lf 112713566560397) (lf 981902372551442516) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 738667310071709708) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 100064484048942) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 1135024762163740718) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 1022405085738827788) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 7969714097152671875092) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 100064484294710) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860085) (lf 8043699250522946633782) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510223393) (lf 1022421579755667488) (lf 6510223393) (lf 6510223393)) (node (lf 17249067249) (lf 1153022670414479392) (lf 17249067249) (lf 17249067249))) (node (node (lf 12148056227) (lf 1008919575154917454) (lf 12148056227) (lf 12148056227)) (node (lf 918844288368394372) (lf 8855446063959214129210) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257865) (lf 1022424880169648188) (lf 15638257865) (lf 15638257865)) (node (lf 3359023) (lf 1153030368069730352) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 1153049059767681072) (lf 548869)) (node (lf 15369412773) (lf 1135020364117164037) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 9298194943326812946490) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 124807186874428) (lf 15638241449) (lf 15638241449))) (node (node (lf 1646745) (lf 3539291) (lf 1646745) (lf 1646745)) (node (lf 1062952877562298508) (lf 1144037459110920199) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 129756131049612) (lf 1026940568519524436) (lf 129756131049612) (lf 129756131049612)) (node (lf 13577312605488510992464) (lf 1153018271025725452) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161191059) (lf 112159246352430) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1144034160575987758) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 1022421578413490188) (lf 16577650887) (lf 16577650887)) (node (lf 2023607) (lf 7231862348601457147924) (lf 2023607) (lf 2023607))) (node (node (lf 10805797005) (lf 1008906381149601846) (lf 10805797005) (lf 10805797005)) (node (lf 1548475) (lf 8265069186607118663734) (lf 1548475) (lf 1548475)) (node (lf 141302345441441) (lf 1022435873407041568) (lf 141302345441441) (lf 141302345441441)) (node (lf 1157564759124345056) (lf 7231979448788838760480) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1204363) (lf 3391803) (lf 1153029269363392572) (lf 1204363)) (node (lf 8486322021408760414342) (lf 125351037140999) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 1135019264605585484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056429) (lf 124807723745348) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 3359083) (lf 13624369291) (lf 13624369291)) (node (lf 7583703087) (lf 1135039056553410672) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412365) (lf 1135039055815114836) (lf 53331750412365) (lf 53331750412365)) (node (lf 974965) (lf 8560262104693537964044) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 126452897726510) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 7527109350565335220276) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272217) (lf 1022405086275698708) (lf 15101272217) (lf 15101272217)) (node (lf 16443580633) (lf 1153025968144105492) (lf 16443580633) (lf 16443580633))) (node (node (lf 10805797007) (lf 102263641767994) (lf 10805797007) (lf 10805797007)) (node (lf 69823216705583) (lf 8412724203990356328502) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280644) (lf 1022435873675477028) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326217) (lf 7231916400593078714404) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3227973) (lf 891820483728162884) (lf 1105927)) (node (lf 12416524455) (lf 1135024762163740677) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 8855446073854818779212) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 140754334449752) (lf 7584194637) (lf 7584194637))) (node (node (lf 43433863536651) (lf 3252619) (lf 43433863536651) (lf 43433863536651)) (node (lf 12282388627) (lf 981884780365135918) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 9298185953719744233562) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 738668409583337486) (lf 2023635) (lf 2023635))) (node (node (lf 3825410069) (lf 98964972666932) (lf 3825410069) (lf 3825410069)) (node (lf 101717107974313) (lf 1008905279020630068) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389353549) (lf 140754333892628) (lf 8389353549) (lf 8389353549)) (node (lf 1007707) (lf 1153025968278323222) (lf 1007707) (lf 1007707))) (node (node (lf 1237135) (lf 927853682484691020) (lf 1237135) (lf 1237135)) (node (lf 3825606689) (lf 8265060181606887161914) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563847118798918) (lf 140752723427366) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293461) (lf 8560081975002093977638) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598041) (lf 3260753) (lf 598041) (lf 598041)) (node (lf 12550758539) (lf 1135026961791287386) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 9298122896727891165262) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 1153003977374351372) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 3539327) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740181) (lf 1008919572671741998) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974708232082422267924) (lf 9371981942711529554020) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2072821) (lf 1153029266276384782) (lf 2072821) (lf 2072821))) (node (node (lf 1270046982567772170) (lf 1135006071070359604) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 94905178124558541550600218) (lf 9298194940028278063156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114554583) (lf 846761398985261082) (lf 17114554583) (lf 17114554583)) (node (lf 1720444884832141422) (lf 1153012774809681952) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 11208532131) (lf 1080976069681348684) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 1135009369000935482) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243913) (lf 1130507972423172152) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326241) (lf 7010591507102250238000) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155659) (lf 3473717) (lf 1153025970560024632) (lf 155659)) (node (lf 56628003282983) (lf 1144027563976278094) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630687948871) (lf 927853679062138956) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 1044959920737026108) (lf 909421) (lf 909421))) (node (node (lf 1006739467) (lf 3375461) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 1135032458745249797) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523139599) (lf 1144034160575987796) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312604388730732592) (lf 7010609501709550452748) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013756563) (lf 113258757996590) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 1135032458745249838) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 1022435872064864268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 7231916391796985692180) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684845197) (lf 1080963975187660854) (lf 12684845197) (lf 12684845197)) (node (lf 16980091061) (lf 1008906378532257846) (lf 16980091061) (lf 16980091061)) (node (lf 811075) (lf 1022408385884373028) (lf 811075) (lf 811075)) (node (lf 3227907) (lf 7969885240535582031904) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3522875) (lf 140750105477180) (lf 1597587)) (node (lf 2751782949) (lf 126452897726548) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 8412679180088710447180) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 140754334285892) (lf 2056431) (lf 2056431))) (node (node (lf 9887797105876965343236) (lf 3539307) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686353) (lf 1144052852743716988) (lf 16174686353) (lf 16174686353)) (node (lf 62127843434569) (lf 8855446079352376918102) (lf 62127843434569) (lf 62127843434569)) (node (lf 974947) (lf 1153002877996924942) (lf 974947) (lf 974947))) (node (node (lf 84023517546404981246148614) (lf 138547525812270) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 8412553066105004310580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107521051) (lf 846758100450377748) (lf 6107521051) (lf 6107521051)) (node (lf 17248886969) (lf 1153029266679037972) (lf 17248886969) (lf 17248886969))) (node (node (lf 12819112087) (lf 1026922978548154426) (lf 12819112087) (lf 12819112087)) (node (lf 17114325179) (lf 9371954895824997842998) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076771388835266596) (lf 1022413883576811558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260685) (lf 8560118002699601379364) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 3211591) (lf 1153049061109858372) (lf 581639)) (node (lf 15637749925) (lf 1008926169741606917) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 9298185946023162839116) (lf 5302231115) (lf 5302231115)) (node (lf 16175177957) (lf 7231763265011608305676) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956875) (lf 3375485) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 1144014369366392878) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 9372026973210245202010) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 1153012773601722382) (lf 2056371) (lf 2056371))) (node (node (lf 5973155865) (lf 963869285364187188) (lf 5973155865) (lf 5973155865)) (node (lf 12416639129) (lf 9298122882434240004148) (lf 12416639129) (lf 12416639129)) (node (lf 8389304397) (lf 1022418280549646358) (lf 8389304397) (lf 8389304397)) (node (lf 2056411) (lf 1153022670011826202) (lf 2056411) (lf 2056411))) (node (node (lf 1318945) (lf 963882476215304197) (lf 1318945) (lf 1318945)) (node (lf 1441185969645944864) (lf 9298077849736501100602) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 128108608413863) (lf 1022420481317765168) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227927) (lf 8560118003799113007142) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1187975) (lf 3359063) (lf 1187975) (lf 1187975)) (node (lf 11476967565) (lf 1144034161180262490) (lf 11476967565) (lf 11476967565)) (node (lf 42336231399437) (lf 8855446074954330406990) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 720652911562194956) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456911) (lf 119855827861509) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447589) (lf 119852807913518) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419557713788950) (lf 9298240003512342544486) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980549813) (lf 1153049057485979662) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269899) (lf 1144013270459334708) (lf 1269899) (lf 1269899)) (node (lf 9224227824150620029082) (lf 9372080995515052818484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1761487) (lf 1022424877887946778) (lf 1761487) (lf 1761487)) (node (lf 14093884496544902529086) (lf 792721500716531744) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8338730055520019054755) (lf 1135019264605519879) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 8265123232001670463546) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282128667113555558440) (lf 1022435875017654328) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260709) (lf 7969840213335401267248) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548883) (lf 3473719) (lf 140749837041720) (lf 548883)) (node (lf 56628540203047) (lf 119852807913477) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486189767) (lf 9298086866831360507980) (lf 127007486189767) (lf 127007486189767)) (node (lf 909411) (lf 140754334220348) (lf 909411) (lf 909411))) (node (node (lf 2885804043) (lf 3408231) (lf 2885804043) (lf 2885804043)) (node (lf 25841409253391) (lf 1144039658738401380) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364581849158054887438) (lf 1135030259721961556) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 141303419347121) (lf 7231979437793722482700) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 46732801122323) (lf 117656804573230) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123407855638) (lf 1135039055815114798) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 1022405085873045518) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249001689) (lf 7010609506107596963860) (lf 17249001689) (lf 17249001689))) (node (node (lf 12684796045) (lf 1144014369836744758) (lf 12684796045) (lf 12684796045)) (node (lf 4228341815) (lf 1144014369366638646) (lf 4228341815) (lf 4228341815)) (node (lf 1859779) (lf 1022420480512458788) (lf 1859779) (lf 1859779)) (node (lf 3514795) (lf 8560262115688654241824) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106501) (lf 3408193) (lf 882809985938522174) (lf 106501)) (node (lf 3288670245) (lf 138546787287045) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 9371909871923351961676) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 140754334302278) (lf 1859755) (lf 1859755))) (node (node (lf 1155211) (lf 3441009) (lf 1155211) (lf 1155211)) (node (lf 3959857203) (lf 927840484519739438) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192781) (lf 9298239994716249522262) (lf 62128917192781) (lf 62128917192781)) (node (lf 111830139851395718072385586) (lf 1153006176531857422) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429905047) (lf 819754097288069172) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 7896125296833490157620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698504347) (lf 1022424877485293588) (lf 14698504347) (lf 14698504347)) (node (lf 1153056760913526968) (lf 7969714098252183502870) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1564833) (lf 1080966174210916410) (lf 1564833) (lf 1564833)) (node (lf 4228358193) (lf 9371981917422762115126) (lf 4228358193) (lf 4228358193)) (node (lf 9003074085041039229124) (lf 1022421580158320678) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211535) (lf 855774094523088932) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1630343) (lf 3440973) (lf 140753058463824) (lf 1630343)) (node (lf 1400875) (lf 1026940570734198874) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 9372026965513663807564) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 6051198665889813790732) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973581) (lf 3473789) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 1008908577555300398) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 9298185957018279116896) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 1153022669206519822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877015) (lf 1008905281503756340) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 9298140896832749518900) (lf 1531963) (lf 1531963)) (node (lf 17114603739) (lf 1022425977131155478) (lf 17114603739) (lf 17114603739)) (node (lf 14020088513050675347516) (lf 1153030366593335322) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1319065) (lf 981896877879017548) (lf 1319065) (lf 1319065)) (node (lf 4765294659) (lf 8855364999165921312826) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 1044959919931719728) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162395) (lf 7231979452087373643814) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1187973) (lf 3178841) (lf 1187973) (lf 1187973)) (node (lf 12685025421) (lf 1035951068658057312) (lf 12685025421) (lf 12685025421)) (node (lf 5436448781) (lf 9298194954321929224270) (lf 5436448781) (lf 5436448781)) (node (lf 16175194343) (lf 7010501415318493364236) (lf 16175194343) (lf 16175194343))) (node (node (lf 792721505079378060) (lf 139647037456389) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 134702591025301) (lf 139646433132590) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384967) (lf 124807724097604) (lf 14564384967) (lf 14564384967)) (node (lf 8523800663) (lf 6789122476433113088020) (lf 8523800663) (lf 8523800663))) (node (node (lf 12550627467) (lf 918834388602028086) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 9371783759039157452854) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1022418281220735008) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106302) (lf 7231952427191074488352) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10773132748219717271556) (lf 113258623828046) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 97926681115943860034904068) (lf 9298140900131284402234) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638257893) (lf 855787289937690684) (lf 15638257893) (lf 15638257893)) (node (lf 3227943) (lf 882802289357127728) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 855787288662622268) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 123154228576340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7896134315035445444742) (lf 1008918473160163404) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 614443) (lf 1022435875420307518) (lf 614443) (lf 614443))) (node (node (lf 10403045515) (lf 3211625) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 1144040758115811430) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893165199) (lf 1144039658134208596) (lf 13893165199) (lf 13893165199)) (node (lf 1085498367919587504) (lf 1153029266142167052) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10182981059645284720644) (lf 123154362794030) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015777091751) (lf 8264961099116549947444) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 78071970005006) (lf 15101272279) (lf 15101272279)) (node (lf 16577667257) (lf 8560136008302017871892) (lf 16577667257) (lf 16577667257))) (node (node (lf 103364831690892) (lf 918836587625283642) (lf 103364831690892) (lf 103364831690892)) (node (lf 8523341879) (lf 8265123229802647207990) (lf 8523341879) (lf 8523341879)) (node (lf 57731139018789) (lf 1022425978070679588) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211529) (lf 7231871364596804927524) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3547567) (lf 1153030369009254462) (lf 1155205)) (node (lf 7046832169) (lf 139646903238740) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 9298140910026889052236) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 17181728848) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13758505101) (lf 3391859) (lf 13758505101) (lf 13758505101)) (node (lf 12148170915) (lf 1135006070465789998) (lf 12148170915) (lf 12148170915)) (node (lf 101553310987325458780586000) (lf 9298167939321234718810) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 720654011073822734) (lf 2007251) (lf 2007251))) (node (node (lf 2214797335) (lf 918833289090400308) (lf 2214797335) (lf 2214797335)) (node (lf 3825655849) (lf 9298077846437966217268) (lf 3825655849) (lf 3825655849)) (node (lf 6510305357) (lf 1022435872601735188) (lf 6510305357) (lf 6510305357)) (node (lf 1153055660596461752) (lf 7010609507207108591638) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12819062927) (lf 1135009369739460666) (lf 12819062927) (lf 12819062927)) (node (lf 4228259873) (lf 7600977394952135344186) (lf 4228259873) (lf 4228259873)) (node (lf 9003074083391570215076) (lf 91266109538342) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178773) (lf 8560172045895129923620) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204817) (lf 3490127) (lf 204817) (lf 204817)) (node (lf 1400995) (lf 1035947770123173978) (lf 1400995) (lf 1400995)) (node (lf 14698537163) (lf 1080977167783460942) (lf 14698537163) (lf 14698537163)) (node (lf 2072813) (lf 8559955859918876213260) (lf 2072813) (lf 2072813))) (node (node (lf 2214731789) (lf 3408255) (lf 2214731789) (lf 2214731789)) (node (lf 93091568007182266614972436) (lf 963882476215304238) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7852466261) (lf 9298240000213807661152) (lf 7852466261) (lf 7852466261)) (node (lf 8389566517) (lf 1153025967741452302) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416458905) (lf 1026919680147488820) (lf 12416458905) (lf 12416458905)) (node (lf 32439015923739) (lf 9298167918430513791028) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114603727) (lf 140754333909014) (lf 17114603727) (lf 17114603727)) (node (lf 1153060609606975676) (lf 7969732118148251156512) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15100813457) (lf 1026932874152804428) (lf 15100813457) (lf 15100813457)) (node (lf 14161584323) (lf 1008908577555513402) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 140754334122032) (lf 1908841) (lf 1908841)) (node (lf 3178785) (lf 1153029267886997542) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253521) (lf 3293529) (lf 1253521) (lf 1253521)) (node (lf 846773498378748044) (lf 1135030260326170720) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 130305886822541) (lf 1080981565829988436) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 8560027917512914272268) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 100064618266670) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 1008926169741606958) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 1022407284762116108) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 8560009907512451268628) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 963870384875814966) (lf 12550627467) (lf 12550627467)) (node (lf 8389107765) (lf 8265060179407863906358) (lf 8389107765) (lf 8389107765)) (node (lf 53332287299617) (lf 1022424878290599968) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249067233) (lf 7010609512704666730528) (lf 17249067233) (lf 17249067233))) (node (node (lf 15369281699) (lf 1026933973798649934) (lf 15369281699) (lf 15369281699)) (node (lf 8412634141899923931268) (lf 9298167921729048674362) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257833) (lf 882808889312575548) (lf 15638257833) (lf 15638257833)) (node (lf 3408175) (lf 972874282441506864) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90119) (lf 3375413) (lf 7010609525898806263864) (lf 90119)) (node (lf 8412526037914533249156) (lf 1135020364721520718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 47834058006599) (lf 9298239979323086733370) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175145161) (lf 972880880249536572) (lf 16175145161) (lf 16175145161))) (node (node (lf 1646761) (lf 3342685) (lf 1646761) (lf 1646761)) (node (lf 1062952877964951692) (lf 1035953267547095140) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1062962225558880396) (lf 1035947767908483156) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510992432) (lf 7231952416195958210572) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 113254932529157) (lf 10403111059) (lf 10403111059)) (node (lf 31339772796951) (lf 1026943867054456878) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430036119) (lf 1022424876948422668) (lf 14430036119) (lf 14430036119)) (node (lf 17114783975) (lf 7305649324896429572116) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684894363) (lf 1026920779524898870) (lf 12684894363) (lf 12684894363)) (node (lf 16980091067) (lf 8412643139197063512118) (lf 16980091067) (lf 16980091067)) (node (lf 140752589619360) (lf 1044959918857977888) (lf 140752589619360) (lf 140752589619360)) (node (lf 3162371) (lf 1153025968949411872) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3440955) (lf 7969885255928744820796) (lf 1335435)) (node (lf 1035927981128999046) (lf 125353386082388) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1646665) (lf 1144026463994544204) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 1022435875822960708) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 3391851) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703057) (lf 1144046255673950320) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434573) (lf 1144046255204073556) (lf 62127843434573) (lf 62127843434573)) (node (lf 958563) (lf 6051198666989325418510) (lf 958563) (lf 958563))) (node (node (lf 47832447000599) (lf 131950321729582) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 837768492375031860) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008925627905540248) (lf 1022407285298987028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443580601) (lf 882786896194338836) (lf 16443580601) (lf 16443580601))) (node (node (lf 12819112091) (lf 981886979388424197) (lf 12819112091) (lf 12819112091)) (node (lf 69823216672815) (lf 8486511180285328752694) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280612) (lf 1044959919126413348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178765) (lf 792723699739787300) (lf 3178765) (lf 3178765)))) (node (node (node (lf 122887) (lf 3293509) (lf 8560181070686570725444) (lf 122887)) (node (lf 15637749927) (lf 1135024762768031830) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 9298167931624653324364) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 140753059471464) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961448974183116652550) (lf 3449251) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550824099) (lf 1008906378532012078) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 9371972930014716657754) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 1153011674090078222) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 98961684070407) (lf 5972893717) (lf 5972893717)) (node (lf 101717107974297) (lf 1080962874132299828) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510256205) (lf 1022405086409916438) (lf 6510256205) (lf 6510256205)) (node (lf 1007675) (lf 1153030366324899862) (lf 1007675) (lf 1007675))) (node (node (lf 1564823) (lf 112155823800325) (lf 1564823) (lf 1564823)) (node (lf 11806195463340117327904) (lf 8412634134196832010298) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 108203214782563847118798886) (lf 140754334040102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326229) (lf 1153018272770555942) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598057) (lf 3342673) (lf 598057) (lf 598057)) (node (lf 11879669925) (lf 1135026961925505114) (lf 11879669925) (lf 11879669925)) (node (lf 44535388921925) (lf 8265123242996786741326) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210991) (lf 6051252709085342334988) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436219409) (lf 98965106622469) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995749) (lf 1080977167783411758) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 9298240002412830916708) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 1153030365788028942) (lf 2007269) (lf 2007269))) (node (node (lf 1270064574753816586) (lf 1135006070465789959) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 94905178124557991190806554) (lf 9371981916323250487348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1794263) (lf 1022420479841370138) (lf 1794263) (lf 1794263)) (node (lf 14093884496544902529086) (lf 6789194540624220913696) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476967587) (lf 1080976069815566412) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1144016568389894202) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 1022424879901212728) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178789) (lf 828759093828583472) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286731) (lf 3522869) (lf 882806687403638840) (lf 286731)) (node (lf 56628540153895) (lf 1144027564110495822) (lf 56628540153895) (lf 56628540153895)) (node (lf 98530627489893313900199942) (lf 7896134317226884448332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 140750105632828) (lf 893027) (lf 893027))) (node (node (lf 1812045835) (lf 3424613) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 1135032459349426276) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 1026943867054456916) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419363561) (lf 7231970430594467725324) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161240211) (lf 5637521413) (lf 14161240211) (lf 14161240211)) (node (lf 65424767508519) (lf 1144039658134208558) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 1044959917515800588) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 792714903646765076) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805747853) (lf 1135007169977434117) (lf 10805747853) (lf 10805747853)) (node (lf 16980091061) (lf 1026920777310175286) (lf 16980091061) (lf 16980091061)) (node (lf 811043) (lf 1022413883442593828) (lf 811043) (lf 811043)) (node (lf 3260675) (lf 1153030366995988512) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3309885) (lf 8560262131081817030716) (lf 1597603)) (node (lf 3288670247) (lf 131948912214021) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 8486466156383682871372) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 124807857963078) (lf 1958091) (lf 1958091))) (node (node (lf 1207006482449645572) (lf 3285391) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 131953274978448) (lf 1144052852273938439) (lf 131953274978448) (lf 131953274978448)) (node (lf 62128917192783) (lf 9298167937122211463254) (lf 62128917192783) (lf 62128917192783)) (node (lf 974899) (lf 5903633721598635327502) (lf 974899) (lf 974899))) (node (node (lf 100615582834835) (lf 139646903238702) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 9297996781644673400884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388194831515674) (lf 1022420479438716948) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17248755897) (lf 1153049057888632852) (lf 17248755897) (lf 17248755897))) (node (node (lf 1319063) (lf 1026922978682372154) (lf 1319063) (lf 1319063)) (node (lf 17114325175) (lf 8855464076158700388406) (lf 17114325175) (lf 17114325175)) (node (lf 130307766132901) (lf 1022418281623388198) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293453) (lf 1153022670682914852) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1171591) (lf 3227975) (lf 1044943972181082182) (lf 1171591)) (node (lf 12416589993) (lf 1008926172224684122) (lf 12416589993) (lf 12416589993)) (node (lf 6107537483) (lf 9371972922318135263308) (lf 6107537483) (lf 6107537483)) (node (lf 16980517101) (lf 639588118269378572) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892706443) (lf 3391869) (lf 13892706443) (lf 13892706443)) (node (lf 29140480991253) (lf 918836583665713198) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134467) (lf 9372081016405773746266) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 6936768483318561112078) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 981883680853491717) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 8265123228703135580212) (lf 12416622761) (lf 12416622761)) (node (lf 1567320846489043020) (lf 846759199962005526) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 2056379) (lf 7010609509406131847194) (lf 2056379) (lf 2056379))) (node (node (lf 6509830169) (lf 963882476215304199) (lf 6509830169) (lf 6509830169)) (node (lf 1441185969377509408) (lf 9371864826031473524794) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 131407143297191) (lf 1022424879364341808) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277079) (lf 1153022670817132582) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253511) (lf 3408215) (lf 1253511) (lf 1253511)) (node (lf 12685025445) (lf 1026943869269082208) (lf 12685025445) (lf 12685025445)) (node (lf 5436448837) (lf 9298167932724164952142) (lf 5436448837) (lf 5436448837)) (node (lf 8523735119) (lf 8560009903114404757516) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 131950455947269) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447573) (lf 123151745450030) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419007622332438) (lf 9372081023002843512934) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443547829) (lf 5903633724897170210836) (lf 16443547829) (lf 16443547829))) (node (node (lf 1532059) (lf 837769595174993974) (lf 1532059) (lf 1532059)) (node (lf 9224227824150619963546) (lf 8264979114614571089974) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2089175) (lf 1022407286104293408) (lf 2089175) (lf 2089175)) (node (lf 17249067247) (lf 1153018272367902752) (lf 17249067247) (lf 17249067247))) (node (node (lf 1351717) (lf 1135019265344110668) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 8412697184591615311930) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282160193960348811304) (lf 1044959920468590648) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3309861) (lf 1153024870511509552) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 1153049060304551992) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 119855693643860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007486173379) (lf 9371873843126332932172) (lf 127007486173379) (lf 127007486173379)) (node (lf 909387) (lf 1022424880303865918) (lf 909387) (lf 909387))) (node (node (lf 5033385995) (lf 3424615) (lf 5033385995) (lf 5033385995)) (node (lf 34637770743823) (lf 1135033558256893957) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322920481182758551566) (lf 1144037459110920276) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419314353) (lf 7969849200743446724620) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 46732801155093) (lf 119855693643822) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091763) (lf 1144046255204073518) (lf 105015777091763) (lf 105015777091763)) (node (lf 103971162662587912732344344) (lf 1022408384407977998) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249001657) (lf 7231970434992514236436) (lf 17249001657) (lf 17249001657))) (node (node (lf 846764701211852940) (lf 1144014369970962486) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4228341807) (lf 8265105215404137693238) (lf 4228341807) (lf 4228341807)) (node (lf 1859747) (lf 1022421580024102948) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 1153040262600785952) (lf 3547567) (lf 3547567)))) (node (node (node (lf 172037) (lf 3440961) (lf 7969876249829001691198) (lf 172037)) (node (lf 3825541157) (lf 138547391594580) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 8265123241897275113548) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 124809065988176) (lf 2056395) (lf 2056395))) (node (node (lf 13758472331) (lf 3457393) (lf 13758472331) (lf 13758472331)) (node (lf 3959873587) (lf 98961684070446) (lf 3959873587) (lf 3959873587)) (node (lf 53331750395921) (lf 9372081014206750490710) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023669) (lf 6051252710184853962766) (lf 2023669) (lf 2023669))) (node (node (lf 7896026202252887867526) (lf 837768490630152197) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 8043699249423435006004) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 882786899080019988) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153056760913395896) (lf 8560009908611962896406) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10403111055) (lf 1135009369000722437) (lf 10403111055) (lf 10403111055)) (node (lf 4228358177) (lf 9298239977124063477814) (lf 4228358177) (lf 4228358177)) (node (lf 9003074085041039229092) (lf 1130507971215212582) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244303) (lf 1153025969217847332) (lf 3244303) (lf 3244303)))) (node (node (node (lf 204807) (lf 3408207) (lf 204807) (lf 204807)) (node (lf 3959808043) (lf 1026940570868416602) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 9372081008709192351820) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 6493920523659648335884) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731791) (lf 3539325) (lf 2214731791) (lf 2214731791)) (node (lf 33538661720085) (lf 1135009369000722478) (lf 33538661720085) (lf 33538661720085)) (node (lf 981902380672499858) (lf 9371972933313251541088) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 7010609502809062080526) (lf 2007157) (lf 2007157))) (node (node (lf 10805780629) (lf 1008905281637974068) (lf 10805780629) (lf 10805780629)) (node (lf 34638710399003) (lf 9371927873127721943092) (lf 34638710399003) (lf 34638710399003)) (node (lf 1843419) (lf 1022435872735952918) (lf 1843419) (lf 1843419)) (node (lf 141304224719037) (lf 140747823775770) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319057) (lf 981896878013235276) (lf 1319057) (lf 1319057)) (node (lf 97322144410151951708749891) (lf 9298086856935755857978) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8781695141208057757862) (lf 140749300326448) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195163) (lf 1153025969352065062) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1253509) (lf 3211609) (lf 1253509) (lf 1253509)) (node (lf 15906349233) (lf 1080987064797626464) (lf 15906349233) (lf 15906349233)) (node (lf 5167947789) (lf 9298239990318203011150) (lf 5167947789) (lf 5167947789)) (node (lf 17114734831) (lf 7231862344203410636812) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 98964972404782) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 1008923970718318638) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577667287) (lf 1022395190134030348) (lf 16577667287) (lf 16577667287)) (node (lf 8523800631) (lf 7231844334202947633172) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698373275) (lf 927841587856785462) (lf 14698373275) (lf 14698373275)) (node (lf 4094124085) (lf 918834385179476022) (lf 4094124085) (lf 4094124085)) (node (lf 6510288977) (lf 846764697520144416) (lf 6510288977) (lf 6510288977)) (node (lf 17249067261) (lf 828750297735561248) (lf 17249067261) (lf 17249067261))) (node (node (lf 88255274414891845003001860) (lf 963883579015348302) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 9371927876426256826426) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175145191) (lf 1022421581634715708) (lf 16175145191) (lf 16175145191)) (node (lf 3309863) (lf 7969876242132420296752) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3309881) (lf 7969849227131725791292) (lf 1204359)) (node (lf 127005875298467) (lf 123154362794068) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 1026932871938080844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133264657432618) (lf 140752723623998) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476787339) (lf 3228009) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 1144040758250029158) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532684431) (lf 1080990361923141716) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731837104) (lf 1153030365653811212) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12147925139) (lf 125353251864622) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 8412535051706494795828) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384969) (lf 124804099866638) (lf 14564384969) (lf 14564384969)) (node (lf 17248985321) (lf 1153024868632461332) (lf 17248985321) (lf 17248985321))) (node (node (lf 103364428988556) (lf 927843786880041018) (lf 103364428988556) (lf 103364428988556)) (node (lf 8523341871) (lf 8855419040162426601526) (lf 8523341871) (lf 8523341871)) (node (lf 64328745918533) (lf 90166597910564) (lf 64328745918533) (lf 64328745918533)) (node (lf 3227913) (lf 7305658340891777351716) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1220741) (lf 3457347) (lf 140750239694910) (lf 1220741)) (node (lf 7046897705) (lf 139647037456468) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 9371927886321861476428) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 17181925456) (lf 1941613) (lf 1941613))) (node (node (lf 1679501) (lf 3424627) (lf 1679501) (lf 1679501)) (node (lf 12148170899) (lf 1144013269854748718) (lf 12148170899) (lf 12148170899)) (node (lf 101553901283135817486237712) (lf 9371954915616207143002) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007219) (lf 7969714093854136991758) (lf 2007219) (lf 2007219))) (node (node (lf 3825410071) (lf 927840488210939956) (lf 3825410071) (lf 3825410071)) (node (lf 3825639465) (lf 9371864822732938641460) (lf 3825639465) (lf 3825639465)) (node (lf 8389402715) (lf 1044959918052671508) (lf 8389402715) (lf 8389402715)) (node (lf 2056315) (lf 846759198686937110) (lf 2056315) (lf 2056315))) (node (node (lf 1269903) (lf 1144016568860000314) (lf 1269903) (lf 1269903)) (node (lf 4094107697) (lf 918836584202731578) (lf 4094107697) (lf 4094107697)) (node (lf 1892455) (lf 124805710479398) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 1153029267752779812) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335889) (lf 3178833) (lf 335889) (lf 335889)) (node (lf 1532075) (lf 1080983766262743130) (lf 1532075) (lf 1532075)) (node (lf 13893197963) (lf 1135020364117213262) (lf 13893197963) (lf 13893197963)) (node (lf 1941709) (lf 1153002877862707212) (lf 1941709) (lf 1941709))) (node (node (lf 3288473613) (lf 3441023) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 1135019264605519918) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973385237) (lf 9372026976508780085344) (lf 5973385237) (lf 5973385237)) (node (lf 7852564565) (lf 7305793436785970806798) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563942553) (lf 1035926879402246196) (lf 14563942553) (lf 14563942553)) (node (lf 94902964506261946789871642) (lf 9371954894725486215220) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843407) (lf 1022405086678351898) (lf 1843407) (lf 1843407)) (node (lf 1153060609606910140) (lf 8560027928508030550048) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1335331) (lf 1026932874287022156) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 1026922976333430842) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 846777891659677752) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211553) (lf 1153030367398641702) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384593) (lf 3342681) (lf 1384593) (lf 1384593)) (node (lf 1062952877965000868) (lf 1135030259721961479) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 129756131049668) (lf 1135024762163740756) (lf 129756131049668) (lf 129756131049668)) (node (lf 1144046262788341966) (lf 1153011673955860492) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10134659219) (lf 102263507337262) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 1035947767908483118) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134471) (lf 738667312957390860) (lf 14430134471) (lf 14430134471)) (node (lf 2089207) (lf 1153009475469443092) (lf 2089207) (lf 2089207))) (node (node (lf 14698111115) (lf 981884783251111990) (lf 14698111115) (lf 14698111115)) (node (lf 1423205656064114740) (lf 8855355989767643299894) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 17248821465) (lf 882793496149786656) (lf 17248821465) (lf 17248821465)) (node (lf 17249050865) (lf 846764696245076000) (lf 17249050865) (lf 17249050865))) (node (node (lf 125906229436579) (lf 1035941173053407310) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 9371954898024021098554) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145189) (lf 891816086956720188) (lf 16175145189) (lf 16175145189)) (node (lf 3440943) (lf 1044931877553176624) (lf 3440943) (lf 3440943)))))))
set_option maxRecDepth 524288 in
private def p33663 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f1e3168a898c0e1a624d7c62d0d3e2f1c544874f22ca38541bc89af135a459a8b2cbc7151e2a448b34c39978e2a2436086b90e6a18243038e151be60f0461c516381760a0a5e3ca890d821d3c35c8bc71c2a458c39b8df302be0f046c551638bfe0d448b18c0106ee2d828b1c3510bfe2cb61be837916592f1e36086b90e66058439a4a898d821ae45e387371512458c0af8d8aa2c72a2435c86c1178e1cd4303860922ca30e66c586370c5a1a7c71f916d01e60224854804f1c6a1284691848f13f92a2635c86c1178e1cd42fb86070c121cdc8b291630e9a18b48bb869f1c7e2a2428e9174951345b431b862d18720224854804f1512290471a84a1081a27f261cc0f11a2638fc3a68637090a11d461c8543183d45e62bd8e3ea2ef1ae43608bc70e6e45948b185250e9a38fc8bac57b1972150c6474a5594ae29540445173842a45be3a5874f076245ba8b8c7e90f3945be1138db6989f014c84d8223069a006c8564bc78c5a2f1c34f47a18f42046c45787c2978f45ac3988e4522ca2f1c0c981951b16161c6a2857909be323a5e3d16522d645b415085f70c0e0cdc1ba8637178e12142014c4b8f3e23144314bc79a2638fc3a586370e9e120c716847318962f1c627839920ba446a8b6ce3f0c6e010c01e84831c5a344c23989dca2d718b434c47eb918a1faa8b4ca93152a02228b2c6c90c5a1ae42ff869b04de16da8b1c62d0d821ae48b187370e6a1824303869f15222a3c8b29167855a02228b2c74d198a149466a853b1935458e1ba862d0d3e0a8419b874b19d61d3c60083990e9a331431686990bee338c334876b20bb41741e4516191c2453c89e515f873238828aec1610111456e26683e10839456689f85390c7a1354269826104ba00c2832c16f070a41928abc2c9058e44428aac74b0e0e19ec3ba488b8e8e0e8c893425b84b607d23b5c7450ed521c6463887090bb222c42e5153907a20b28a8c815229f22e444c50e78c3e439c41450e18e8e0e8c870476b87321daa8a6c41b0ba5452e46c882322931d0c3b386af06c1451e84888cca28b1d1c1ca90e0a287103471950ed8b1643b28a0c6f30cd21d9289fc6330d9e14e289ec40d0b89444e2228088a19f1d3c132837120b20b1c16491128fab23243ea5057a19e01a2132c74f0c76098c1329056903f222440f44ed899613b289dc6510d3144e6454861ea243194c22e91208f231e444675137894e1a2289ac6d90f331e64466875486db05bc1b651318cbe44c2899c25f070a44c605f8282a25f1d0c3b5512d8cde1daa83ec74f20f944ae46788d1106944a633c90b0a24f1bdc3b450e58e9e0b04872436d8e9e0b041d4836ca24b43643fd51238ce21d0c37b83a70ecd448633c863ca23f117c22d8030a23b200c88dc7430de619a43b345c98b16172288cc247048216da452c799114a187a88bc61f119a236c45248838b26165c11147958f2a220a88ac8d11101444e23184610061444622c84550061423e8478880a21f02941f1810f0061443687988dea21716542cb8030a2131bd43b2417982f205f401847898f121ecc0645107a0b622c2882c65f2161440e33191018e861d9a87fc5910cb242c287ec711026a0cba87dc0bf0501200e86c88d88f2f1e5c40147938e861db446f8793102623743c8882504ae0adc86a836121f30efc18950f78b8e43d63ff90f3918e225a878c257053543be1c2836aa0c3418430f50ed881a1722875c899117221ca874c0f1055d43563b690d50535439e45c88a8a1cb0ea41b550e3817e0a12870c2b706c1437e12b82b706cd437626384ea8ecb1d0c3b250db84ae0a9414d50d991b6233286bc8b91001435640088b911c1434e07f8122a1a3014c11050cf915e1e82866c3d9083d172e02985cb0445432e020824103ca081a181c31f06a50be617c86bf0605432602982430441431e3df90c591961f7a081c10502061b52861c2bb06d5430615c832ea17f13c427b86d4a17b043c29984d6a17700fc0ac80888a0b17342208504a1731ba417e43df80aa0f7c229841ca16f014c12e8222a16b090c120827ea16710f423f50b18e9e097c31e50af82c2111c856450580a61412856c053048a0222855c4570c791416112802f084113fe28284ff0da942a602a84410111429e3418f92a14b164c3a587070da9428e1a990a18dd20c0284fc18f03260c023f4c8cb0fd14276120805303ca089284dc0530486089a425c8c9109542663a486550dd61d6a84bc8cd0f32208c45d83610c361ad2307c60f0c26425635a8361212722fc463882682ff01f4293417b82f605fc018509191b6208a847c79111b942363a183a50ce2095c3b5906f06c9422e19c83caa1130aec18050878dca421632e90838e920e443b050818e9219741c886e50eb541fe2c885b4a0fb0db41b786bf0c521d8283dc7cd118a1eda83cc74d08ae14e283bc7490cb6115c3b086bd0a7141d647283cd10771e5c41d507388861cca838c201011141ae3a19070a0cf1d0c8358799119a419c412879111ba41c63b4876b0d4a18343aa506786c61aa4833506f91ba41b64688824a0d71d0c41188d906c61abc3b45069856a0d82833c3650c261d52832c25f06dd2c463388b10a0c7187c46e906191a2229a82fc3d9087a1b9c1ff505d9066416e46d88d8a0b314e43698370a0af14e426984d50061) (ReplayFast.packedGroup 6 0xfc01e80330082010c72e80ab0f52232c3ce806906823ebc142825f13720ddc78b859d1e393ebe1ba838505b626e4403874704ae236c41183609f3f00f4020869b1e0f18c41404e5d807e00f40218e5d0b3a3962780ca99146e399e02185e107d6413272ace3500d6006c03c82229c8b035c06a8e668f3f00fc01e80330082010c3db87b3118a23243cf87a700d2045c72a8f0507da02b271fc041008617841f58fbc9c6b19d434c4a478eda010c6258a47151d38b602080431f323f342ce8fca9be719d42ea4a47860a1ba44b280770082010c03c833906a6405c7d7859d20211db60218c4b151e1b043b68aad0dfe19dc39987750a1e291a6e3c393066e0eac1a489b9125625943a38257056a0ddc1e383611b5742444194a478b1201ac00d801d0082010c03c807b0ad615bc2b883af14ca291c503841d125608844c884cb0ce6174c54c840d042a462c7cf859d1fb11db63b68d8b940e357633c869893ab1c0c28e87328edb19bc3a1892b1aba264437b83a70eda23744688825125600f402086990c620a144ea83751372095c8704d5d8e8600f402087050e6a0cdc1cf912d11b2236c41986990d4618c4150828506ea0f226a2c03f00823c2478385c31e01312e2c88c4a9a271d0c12a825f13720e943b682b511ba41b41b04c4b8dce17fc2da49d5807a01044d7c38505091b0636089d5007a010c31b8483135e27aa4eac6c1007a010c3a68637090626bc4ea854313912f1e45c8890935f38fc71684731a251e2602387888b8b19a42e2497d918a1e7c03447e590ce074c41887e490f3130439fcc4b00d11b066e386b90d822f1c8b586090c5a1a7c4d7873f12fa46ac2fb86811c7e362c43c8731219a0224290815502b635148d48e35085600dc6ae80491be6052471f80e50c5a1a7c8bc81df1c8a36ac11b82d522e301a48b881f49c8b37cc1378e44a3671b64323858905fe0bf40f783752363169c3aa91ad911e231c46951a9884200bc8bccdf30e961b34360874f04460cc41d883bb1c4143366f981491c7e039407880ed1a26348c046804701921ecc46487dd22f2074a722c3c11c2921e671f86b90d8246ac6c580e50e6e391421b814b0afa1304431885f118a232443c87b30a36146427390cd08420f6426d8e2ca19b38d402684e91aba054c04480f101da344c691808d0191371e35c86c1178e45ac304862d0d3e26bc39f897d235617dc340848b1c7e362c07291ad0e6e391421b814b0afa43342118dc71c6a03b402680892176054c6a291a91ab9433671f8e45086e122c36586c109ce146443c88c510c6130c8668dc70a1a03b48d7c15301114336866846f1c5946b68d68521011203b427a8dc6a35b122c3a6874b0846371c07680890a4a15ca854d0a90a3146ae8bb898b0e6d46a607c84e90a3204ac43ac87522eb23243e449f78a4a02224c5c15d22e925f631685f70bba162431b804f00aa12844be87311316371c4fb48bd91a222f435a4dc79c7e38d42478d2293ef1b2c02880550d8214344fb8e4509d238d24c5c0511ab925f631b804f0c5a0154250805300a21d343a586cd0d821ae439b833112fa35744c5830d1be5262e0298dc692fb143c4cb8981131625dc33491a90a3a25f4265840d231546a629f89848f431e840344c4f83a6313c3e651a7a342046c8d2c8770f7f232c3df51a38a8632fa8d0c4330a35467e03480ab233b46043ce51998a7e46628cdcc830a9a30da8ccc5450a8630728cbc0f902551cfe316873f0d3d46568ca9197188e150464a51978a7614f46125195997a30f42a38c8aa18b43143d45185873246128c9c3951775464618a88df1027231c409518f8dc246364639189917e1ad2404c8d1101145ce4628878a2c31f748afc8c90f6542a643c8c4f918a1f8239fd16b0bee18244d78bc70e961b043a786b922c21cdc627873f069a426c1d88e20a1370e641ce8b729b6f1bcc334850d080a1db488685c48e7f18242fb86c10d721cdc627874f0e7e0d2484d8db72152301456b8b73073e45ca854c74b0e9e0ec48af4db78e961d3c1d88a9b125a264c1cf8db68e7f17742c4873f0d961b0431b862d0e9e0ab404490a900a2013c4de8a9b125a25a428684a10cd21bcc1cf825706ee0ad45248a0b06c244f48bfd14f1051313e3a58ab122ce1d2c58c8cef0e9e302c03e834d189e2eec1d883971b6d45868b0917f2311462e37c84eb21d617128c4c74b0e9a333c654853b19c1461e05f8482a30b0e5c58c517f978e45ac304874b22c22ac42928089195203c43a5874d199e18dc242917d8a82315a8b0d16b0bee18242ee89af0b3216245e386370d0245f42ba85250a3a45fc8c286f50e7e18dc316874f009e01544de8a9b07321284334876d22c2282a8c2c08901a603c40768485080638fc6898d231c5a00d423a808d0862130c056918390c2460646587a8a2ff29248b3517d8e9a45fc65e8a6722f945fe8b587310bee18242ee89af0b122f1c39f86cd0d821d3c8bf8bfd19b219a437991810a4205546578c9509961b7c1cc876d11c2237c45c88c7113222fc2e386b504120adc1988baaa3032a048b3517fa2da45f65e3916b0c1245dc71f857b1b1545ee09a8330a2ef057c8bac0f3011145b629d8a389b6f08546db49af8c5a26bc8b2c5ff0d3130e61bb820512d126be5e3862d187226bc12786090d35)) (q (ReplayFast.packedGroup 6 0xa3c503841f1fea123c7f942cf92560a841f48259059e1b844b243e980860fa44c842cf8bba162401f80430e0a09644b281f30bc61db477b8d7f1f0a371c06282cf062e2ab441b86d50de6231c26291888bc709644b28705007e010c2f18f2105aa402a2f1c9650b1200f4021879f05620b044dc874704ae0ddc1b0882311b622342d2864913d6120c22b8a65146e13242f1479f8daa131436b476d84b21c1447987310f3e0c5c3b686d48f3f035c01f803d0066010c81a8f211d2a40dc0a1808d015610dc08a476d898a259436bc3a90bc6095c4dc45e387520ebc4dc8aad0e8e0ddc15a86f32129178684986b48b3701e403580910bee006c111892b15321adc35f86e90e4e25942cd85c1865a071c19841f183e228da1f4c2151fb9096601f804107d107c6360892b09b202442fb8a990bba010c6258a8f0dbe07c412c803d00821026783869e84b324ac54c8589007e0104150825912ca10244c883e985720fa2204c66d0df6085487b829e84b301d41508a99125619b4035803d0032010c0f9825913d610242418ebb08a603422cdc2cd00ee010c03c899106a6085419c8fca88132a644798075007e00f4019801900d60074021807b13d6120c2298a07083e034476f8ea91c9a10240a180dd07d5096636f85890c92169444688db0ff609620f8c5dd00861ba439389650b3607c41e290108b3700fc0218ef705aa3dd20f8c92b0b1201d401e801900d6010c2cd87fb11b622342d2864913d6120c22981f08b3719b412cc259053913661cf8e9b0dfe2ab224fc8db0ff5102e01f803d00820a04143825504be0dd44dc8747228a0d844c882b1056a25941f4c34905fd07c60688ee4812302440208da90122010c6258a8f1c5616747234117845a370a08ad19d00d10246360804318962a3c3b686b70dae1ba451b8a471c6a178c04881f112ca0fa449581171d36045208bc03d0082036c06a8e7a822b01e4035801b04462a6471f801d00f6102c1f681151a8a357420f4115822e0454479803300d21e6c46487c9007a01041f581291cea06b4730440b80f201ac00d8223153238fc479803d003a0104021807b1cee3c74046841f0f3e122c06443e99c6a2a6403c806b0036088c0218c4b151e1db451b86c10d6e1b5c3748a470bc602440f8849f12563a6c27183e887d701a48ce80b087d301040218ec303623eca0f8ca99132225947cf82a112563a6c336825907d20fac0f882b513720ea483243eb9256030c6c543e9839a00fc14e87fb11b620cc06283e90b3a3c8c0d88eaa87d300fc0218ea903623c8212cc03d0082095412b835f050907c64b281cd153224ac33681f104b2399c20542599cc617841f58043207206c477141f19f3e24ac15087b304b20a743fd87fd11b6234441988a70b36031616a82d7078d02463b686e912ca02440f889af018907c603a801900d60fa2062c5e303e224ac06285e303e224ac12c8e35153219b403c806b0036088c048804318962a3c3b68f010dd2259451b86d70d6e1624479803d00660104360849f022e3a6c034879d1f3e232c15087a9053a1ffc46388bf09520fb426c80b11cfa39c467f85c10d6912a602080431f7d02462f181f10086312c547876d1c6a3c0454c86e912ca1adc01e86c11c8a3e7c150892b0cda3a6c12c87b3053a1fec3fe88db11a220cc41288a70b360b5416b83c7012212a407280dd0b3a3a82048c6e912ca166c16b8a37022e0b54479803d006601a43ce88cb0f5202441f684e10b3a02c47434091807a010c0488d091d1e0d841afc385137102462c480330086024404780b106be19244dc861f070a37f22cdc589007e3974048859b0b3a16846a0861e8b37162401f80431a6e3cac2cd861e8f6724ac062c0c51b15178e71a8a990eda1ba44b28a370086312c547803f0082178c0f98f091f7a13847e08729067e3eb20f8c76d0dd225940f889af0f6539164b289af856a26e43c6c03d0082097c4d741f180ea006403581f107d30fa46ae80d087d30fa401e80411c96037475b43e9807a010472241f18eda1ba44b28a370086312c54788f3007a00cc0f88e551cde0b5408a84a907da0fa4270859d002e1e3446287ab015e3a1e74487291d4912a603a803d003201ac02186990c5e19e450380d109063b8425489ea9cdf00fc0218e5d01ba3bf272ac03d0086035c06a8e6b0b3a39ba3d9ce550086312c547876d1c6a3c0452386e9146e1b5c35b86c10f663a1c4958e3515321db43748965146e010c6258a8f11e600cc24f8117022a01a43cd879d1192232c3c387a9015600f40198041008639dc73883e90426005a24fc075007e006403580411d4e3514068849f0d313a1e4958e9b1cc724ac4b281f111e601dc01e8033008601e478b82d5022e0454034879b0f3a232446587870f921ea400b80ab07d23a5474383030252398a3d9c7b312553c7602080431f3a3ef42e18fb89dfb3bdc2ce8efc9d370e4c1cf8aad1cf319dc3ba47b39caa010c6258a8f0eda38d478086e912ca28dc36b86c10f66102c1c9839720ca26e23d9ca9911e600f4019806b003a010403d879f0192122c20f8d45022e01a43ce88cb0f5202ac73e8e790b8639c2205ca9911e600f4019806b003a010c03d81f11e2e045c08a80690f361e7446488cb0f661e1c3d480c9002e02ac245840b07d2107c74d4f1791e6) (ReplayFast.packedGroup 6 0x2a4c54e839b05660ce42c4866d0df6085471683130bba205c2e3883d11350f1e0358079003600cc110846b00ee0b341a986c10f1a1f244ca83b1125e2a741cd83c68f931bfc73c81c1007e00f40cc47b384ae45123cfc25720d111ae2fb87011be500ce16680910e82010c6258705006611ac3c687b3123e26b459685a10f3d1ece0e680910c8e1b743a0803d00820df42d085a30eaa233446788db11a2208c41a83cd05420a04167825520d226c2235c6c10e0a00cc3d48043189611ac54947a9836a39e2134c2690c7900ce38280910e82010c62586c10066247c1be859b15260e7c3cf878d13591e7e33880431896095c15a8361105220b445c883d1002239488d8a870bee37cc167879984120a8414d459b875e39e2254c6790d3d0b3e2fb86750d3500ce04882cf0f1a11ac2d086470b121b743a0803f007a00cc02080430d020df42d18f611f7e3c2c73f87550286037446a88cf1172234444888350b4e177421a8f9f05420f2419f85ef113e228446288890f561e8c055800700d111ae3608091059e1e3438284a91cf224bc4df837d072e11aa254c39301220b3c3c6837d08d60df432385890dba1d0425485dd236112a633b869888d7191c2c486dd0e8224bc4df8257056a0d8441188db111a201c2d682df09c628f2167c0910d8211ac3828e790c8e1b743a0837d059e166c25485f7153a248c4d8839f0ce21b5e12b86918eaa43648a544a9808612a42d08690895339e42544691a086167481d45e39172216a167c37d0e0a39e432386dd0b36168c49789bf059e0e5c7cf85dd0189168e23685a1873e0e6447f42cf86fa191c2c48741008624bc4df8397059e0314134859d2031166e160825f21dd11ae04886470dba1d041c9859b0bee11ac491837d0f1a168c4d8446b8b3617741c980910c8e1b741be846d0f1a0ebc062c6470b121b743a0803d008626fc062892f04ae0ad41b0844b1046236c44685a508d6121c4f8459b812216842ce8f9f05420e4c323803f06fa1b743a0859b1e5d168e12b82b506c21e6441145a19f3e0a841c98647007e010c1be86dd0e823cb42cdc75505aa136646b883b079112a671a8a9c88db1d0488e8754859f00f402180c5089618f433c8a0d09060b3a205c4e1234d0b3e22689f0818b26fc4978257056a0d8433690e68123031436180910bee2a642ee804318962a3c2c486c112563a6c1678965125619b431986350bba00f40208043050a0dd424189eb06be192437085890e8e095c15a8361104620a446d88b9111a22a42d2861f08da119c68542598dd20962062c0c50086312c54780910bba24ac2c485f715321b0426c82cf12ca1b843c689b90e8e095c15a837706c2208c46d888d0b4e19244f58043007a12221e3c21506723f22062c04318962a3c2c480910bba17dc54c86c11256136406282cf925619b4374825913221bec10a85c7112a225c46888c7104a1ffc2d140c58d8224ac26c80910bee2a6433685dd0086312c547858912ca03144c886fb042a171c0f8d151081103160218c4b151e259437086c11256136404885dd0b1200f4020878d13721d1c12b82b506ee0d8441188db111a0314140863b090e27ac324859b0b490316360892b09b226e43a3825712ca0ddc15a8361105222e445488011046236c419804318962a3c0f986e1012217dc54c866d03e207342ee8589007a0a8434880c5053a0f1c19b8341059e178c2d087a8859f1b0449584d913721d1c12b896506ee0ad41b0882311b622340218c4b151e1b8404885dd0b1223cc01f803d00661c9416785a51e5239647938649086e03541f543e985760e0c18041f183e201e403580910bee006c111892b153201041f489650dd209644c882151f450fa60f8807900d602442fb801b044624ac54c807700820b341f4899106a6085419c8f9887d3010c6258a8f125607c437086c109b2010425483e908163ea41e28f60881700f40208281050e102c12f8375104626e446d82b5100e0b621f4c7050086312c54786e1059a024435f8727146e1b5c1f683e913d51b5e02080431eb23e941e28faa8953010c6258a8f0dc207c401e84a90dae192424489ea83e302442fb8a99125619b42ee804318962a3c2c486c109b207c44c886fb042a171c44a88971132234446388b9104a1ffc40a840912ca1ba42d1c40b125600f402082a10536095412b8285070226e2204c2b306720c4a0f8c04318962a3c0f885a30b4200f402084090daf0b3c12c89650d8224ac26c80910bee2a64336807900d6006c111804318962a3c2c4803d0d221b5c3cf82b1058226e43a3825706ee0d8441488b911521ea630f844b090618f44f5826908da119c74846d784b225943828a990b121b5c3ba8aad15321bcc3a1892b0cda1ea412f89b906ee344a3d4c03d008218f4142844b06ea41944dc8257056a439c1b046d784b22594382892b0b121b5a167c7050d8224ac26c807900d602442fb801b04462a640218c4b151e162401e86bf0dd21c9c51b8965065a0fb416789ea8f3f09644b287050f3e0cb23b6d0d710511b5e18b879e8b370fb451b43e992ca1b0449584d900f201ac04885f70036088c54c804318962a3c2c4803d065a0b3e241845714ca132436b41f18d8224ac26c807900d602442fb801b04462a640218c4b151e007403d81f10b360b3c34f8fdd0cf2))) (q (q (ReplayFast.packedGroup 6 0x449a44fc4f121790d963a383648b4b16242d24119806e04620fbc03903ed07d601c81f487e300ec1f843ef80760fba1f9c03b07e502be01a80ae815700d405540ad806a02b2058c035016104b6024812c825701240954129809204a2063c047018d032e02380ca8193011c06442198096086210dc04b0435085e0258216843b012c10e411d806e04721fac03b07e9046e01b811a882301342084413809a104a207c04d081d1da63a187688b8f162c2e347a591b61e92449c8db112521b646d886c802f22bc00b47ed915e1fb23d6c8af0f591ee645787b890cb22bc4324851915e2142427c8c5113d211646288448feb23143fa47cd918a1f323e0c8c50f8120f6462884e902f20f440b480f907a203a451c8b922710f5e45c83d6911f22e445b480b918e202a435c8c710d5221e463888e906320c4443484990622122450c831114521fe418887e90cf20c443348539062214a444c889114120be444882e900b222440247f791121fda3f7c8890fdd1e2e465878a9087232c42147d791961f5a3c3c8c90f0d1fc646487f08d6b230c35a483f91821ad23d2c8bb0d69187e456861e8f4722ac30f43d7907e0f5a034c7a500d11e763d180688f371e74034478f8f3601a200bc78f002d1e2e3c5801691a307bc2d6488191ba2344440852e9a131d0c89643618e8e0d821b3c74706cd0d8e3a383628a5f1d1429745a78b12169a2d5c5890b5516a62c485a88b5b16242d648918ca62242048c74b012133fe3a58e789897164c6f944a98ca212a2596c65f22651b063a486c0951301548ad4a738e9e41922e5c2430b95299612090d094b7164488c4a47807e434a506c66f221127de3a790c28a0b091c282422380a6088a112c053044908a6029822888430154210442580aa109220fc055083d107602a841c8847015421147758e961dd2113c053044d0dce3a783728a731d3429c475d8e921d720f6c59703d90f962ca83e481a3013c06845db8b26176a09bc051026d048e01f81228b6f16442db45bb8b2216ea2ecc5930bb1175e2c985d68bab164c2ea45d38b26174a103c041040d0ff602183fc87f7010c1fd4401808610021ffc04307fd100e021840286d71d3c1b5436f8e9e0dba1b8c74f06e116e62c885b88b7b16442de47618e921d823afc7490ebd1d6e3a4875a8eb31d243ac48cf8e82233a454c74111511ea602087a89363193462549af8e9a44fa441c0531105260e021905e8f0f1e1c00b4879885621e2050c0a10c7925fe03481190f7e1e724acc4210b2a0f8436a494b899e1344018493f9f0640b42be9030926718d4499440b828e00ec20549338c66029c885491b9f0640241e28fee91e719a42e348d98d761b0c39948cf8e8a1d1c5fa47ff8dce16442db873504961ffa45fc6e70bfe1cca454c7450e86333a453c7030cf2164c2fb914c9133165c31a82070501225e2c4858b19c5224615684a88ff73b741478fd68e7b0d343fd45b58dce41cc2da473b8e761adc39e4837905a161a067c45f019e029a416c52313ed20960aa81530e6d1ffe399873502c20d4a3fdc34b01111f26382860906961cd23d4c0710042081a3b3c05100a60cd2098c705069a04c419747558cf22a2236bc58b0cda1bec10a85c68d231d0434845a3933615344d1459ba1ea0a6a235c6d90c8e0f1e3a08754818b164c23540918dfe39e2035cfb11e3e0b5480440338122010c62586c100661e3406286c30b260f1c0358e79105a168470f406b876215ac2b0806b00f2220c2c98dc5112e20dc10a8890878f096436b83c6818b1e3401986c30b2602440218c4b0d8203143ff882d1cf206d43e440c581221b743c680330d86164c0218c4b0d820df4062891f1246191c2d1859b125d0316048837d0f1a00cc36185930086312c02086c10ece39e43d48a9d137e0e5c6cb8e171526167406247a9873e387a3b3c0330c6a010401e878d01220df414082a10dba1d040218c4b007e0e4c6a18da905aa0f2441a88d1119e20943aa879f0c8e26b2110c03d00820a12019c0910086312c36080330ff61e343b1806b003601e42d086d704b208841d8846b1fae1d9c48f88ff1246191c36c837908d91d9e3b38379136208544b747678ce21d043d486f7042a1d9c54388d90c8e44d236bc5a10e82256447b89390c8e1b6433883790dad216e1c08823807e010437490888f53261c36c87a88ff7208c035807900361fec110846b0086312c41686ff1cf215bc2b08571038215ac0da885b112f245c29f891a90b701ac03d801d084201e400d8221106e216c448ca5b0a7e29ca42dc897042a224442d4897807e00f41ba819691230e2c7e9485b929624fc2068fde906f25fc29f8982905b01ac03c801b044201040218995125e2a4c54e83b1137e0e6c2c4866d0df608547ea8f9b06f2095c2ce914522fe171a411c8230dfe0eb473c4801807e01044008932904700fc020896b10031ba41f447fb8e0a09641e3c59b12d500ce0488043189601ac00d80790066088423583c70ff61ffe3b18077059a01e41a983b10dba0df42d087a9067240323fdc077059a01e41a986dd06fa1fec48f88fb1246191c1ce846c8ff70df436e839f0f520ce41c290088f53261c4c4864708d90f1e0358079003600cc110846b0086312c36083c70ff61bfc3d447fb80ee0b3403c835300d6006c1108995125e) (ReplayFast.packedGroup 6 0x3b32285c5030a161b5291cc04b1d9a48e40268ee7064a07ac9158224a473090c12292379da60f1476a52358fbe1efc08c522f80963b340268ee724621414917923382a61cea918c32906421cda917c1370a0a00ac39d922d848a0892915c5cd0ba21cca523c14f148d3f0e14c8fc2a453081c865824d0ba9489e163826306d539862ed8e610ba5489632b83f70b79488e32f8284a44303c4241521f8e2e1c8c36a521d899614ba90dc6f7220148660e08370a42f00ac1034f9f8dca3e7a90ac6750bee1a62909c7b90fb51d96297879511c62832351ce790ec91a8635186210d4123162c588c48a671b4c299826506e5484615986fd0f49483e2268492a41b454c4729100a417088c1965209873a4402903d1010c320d82902c8a3107d480e2228402a40317d439c51ff881a283447085e3092518462068610a3fb36ac1e451fb8e961c2c8fcc2b90da947de2ee82a10d0d47d60f290d0a3e7115c23083fca3e31b1c17d51ef840a196413f51ed857e047c17e51eb850e0a0c0fd8261006147a62ef85a4a3cf1b1439c50c18e0a0d2486051e58dba0dec1e351e3a20e1d92468c3e711a147860ad8526a3bf05dc8eec4cd20f13c0632c8f00a3b718240198088a3b3042408591d78e4a1c6436a51d58532085a8e9c2d503e947460a987310e521c742ea8321239f04dc8e6c10b02121b528e5c8530f751226310862f09051206244862709011f9607287e50979472615e82c306a5471e163826306e1471607291c38fc2074a8e0d175025146fe01a80e10f1d46f606e8035009203e43d051bb8c5218ec24251b985e2048a402c6ef0b790aa63ce8805055146de1cf839707362dd28dac08701021a0415751b387de46c642487b0a3573e8c29351a9855e40028d3c0870106149a7d1c0831f4546763da9197a30202aa8c5c2af049e094439d51898882108a8bfc6210c5e12128bcc8490f8d45ae3178621230d456e0c98280a2b3024c3c45151885e25f2895c087055d3c86790912b229b190c36e837d078d41a615c9068a297189c31d827ea2931974376c6ed0ec10cce11b8039009204fc82b432b86661b1c195513f8cbe121a89ed14f107d043608686d4a27303e408d513583d2081a899c119001a02aa191c6e70b6d0c6e191831b0da944b63f787ae9f573eac08d51278b660ffa88ec0fb0235027e04f80d0a2331f2c3df811aa227003405650f781f2046c3de9175117143be10d87e78fe21f9a3e2c7ef0f89438e1ec88f30bea0ffa86ac08d21a9437e8c087b49f7304647dc812aa1ab032486a87b4a1b303f40b3812b0f9a1f6286ad1810159434e3ea87a6a19b416c8489148a1871b443618330a17b228c41488e12291425635686b121274404845d06f06c141f61248206a0e70acc19c82d8a0d31c141965065827a404407e87b70f9a04aa82fc0432225416682b80690f9e214c0968015081d41362298e88a073132c2638c8a8bc317843cf50378d5e0d8281ac0fd0251405e06c80d71ed9404604980c89d73039406d8eb89e0b00dc01d80391e09402e33882570d213fce26f811a8be31e7444485f09fbb04440184fd984ae0a72479c43d11e53f560f081f49f9b34fc16b8da69f971b745a84fc9808600f42414fc184be0dba7dfc6bf06e13ef608c8fb98f7e1f2a7d9c67122013ebe2528c309f5b08e482b4f298c923ca27d5c7ad0f853e9615a837706c53e8e03e82ae9f3f19741c3875a918f1c144634f9d8dea1da218ac33905660c52797c3491f092f5612f838506d52f2e5ea84a51795231e3748f2e8e1b19c4463441b8cfa1c3420d85d29f3718741b34f9986f61e7a7c7c671225d3e1615c90b89eeb1bb43ad4f638dca1cda7acc2c304453cbe1a487369e5b0ae41a482fa9e5703740584f2987da16b2791c205060127de1c189f69e430df48454f1d84920aba78bc4510ce61262785d11f0c79365e3778d969cfb1b9c73e4f09813200c2783c7010bb53c0610285b69dfb443436b4ef7a2a20c4a771c67311493b862ee85d49dbf25f43db4ec3848a089a716c3851c593aee1028eb78cb216f2755c65707fd3aa60bb90ce9d4f115c7444ea582ee41e274dc1771d353a8632f80bf09111cfe39f84be9d370e2483e4e9584be27da748c1fb04fd39f63808e7c9d1f0f741fd4e898cbe3a1e05f84849cfb17d473bc5d30bb2188452d8e7721a139e640183c69cef07942db4e75856a0dec7374e7187b21072737c3c7228e0d8a733c7070bf61ccc33d8707087e111c2e94e639f263e3c2478ec09cc3091c8684e5d82b20d4a72cc1eb21a139561f78e4d909201a2725c6550dd61d62722c6030b690fe632b83f920fd38fe45e88dc9a831b946a04e3584a6182a716c25f06e137f61c183709be7093c1a94dc7846625f26dbcf630b863e52689c6491a25365e10282fa9b171e2c3da4d7f825a45d43c74d458cb61d7a6a0c65b0eb134de128860a9a270fb42d24c3984ae0d9a42cc859131721c427548f387b2108246dc7431b6d21e6026887887d700d41f548cb8e8246ca464c74d22b1231e3a190d48f270e943c948998b222262308c58b2315183e308860e8b6b16442da48c58df244f2461c379187123063a790589177162c479479f8e8e1e7a45cc049232d17162c585c4916f093c4c5425b8072096a181c153060522be32f90e2915b0e8486f48ab8e86)) (q (ReplayFast.packedGroup 6 0x2c48d883f08197004406553378b66081a7f9c0fb028e3fca99ac23f029a25f21f7c6530d39002e01d884512fa002c1f753338002000c0b35331a3024c22997c4e3218d4cb601183fea657008c1fd40a58c4218c413f40a3814a028c31e532988ca4b9252dca5b04454c9e15e8030a64b19e422986510c794c8e93482daa16338b4858932182ea4c7e0b9910aa63b0a9434352ed8d7a1b1439b46ada02203f497646ab8cce0a7230fc6ad0d56187a691c6551a454c6e472912e9d573aac24251e98c8247a298cc64323c94c5e05c931584c2029a989c1a90a714c4633a869ca61f059c3ea87bca23303e488c5139827644e2986c7c710fe146a8e0c7b7254920661a191c11031043e92a85ec821b043c086530b88ea4c2604680d501594c1e32b85b6a60b078410b5303807610c482b53018916404297fc43f01114bf604992c6a5f71e6c8c0928aa1ab11d486a52f98e3a1ca408152f7a4d602b297ad05710f61462979c85300d14bc682b92ef8fc6074a143c57b03a509f613e8629050d4bb683d8128a57f057c95f5235a46a074a975c47f23294ba622283fe8ba3174410352e7811a02aa972c3d9087a0fea971c4430a4d4b0607092c0a507023c05647bb82861eea627c13d189e04aa88cc13b22324a0a970c321048a0d4a96fc08d01aa032296ec5ff0c9a1a6a048c77b01214b6e21f841c8f7703e486340658f76457c43387dd097a01940e95151809a4542179c2f305c61b52899d18122654b6623b80aca5af0f6c1fe52d5917a22542e452d385c6081a17ac12305ca0bd436a52d187b223cc20e92cf8cfa1752966c14322394b2e2d983fca24f111489352c98532031a963c48f01911e8601b87a0a58b00dc0a384370f414b0e04692c188e602b292dc65324b54afe01e80ef01114af63ed87ad01594aee1bb83970f3d4ae61d790d0a56f1bdc1ce833920ba44028a4c38d229146661ee8400a32b46648ca519b8c9a35728cad195233615242a58c1aa33346648ca512d89d204aa057c0af225a3f5295ac0fb05aa04622d8c5b121954ace025842f0b861e743fb821aa56300bc01583ff010a048a957c0390282012421d8faca34b04f407e8c4f0251145e08d91a50a2d4ab624e841c82ff02040bf52ab845a07840fb50f7827643da002c85120ae001420750c783a6431c08d52a9887a127473852a7807610cc82b52a58126031a951d0b5044537369508dcd078a3782950c3c10786372294fc09d2215419606b9064a53b0d2491d528580a2014c8614d9180da0aba695d2851b22378416b8d2aa537035c68f50838cba1aec84152999a4a051c6c2529781ce360a94ac47301c202c2949c2d3028a0462948c13b250703e40944d958b3a365293fd27f1c5210c471c4117a506045c6d3528f85ae3f52946c14b028634f2945c0dd2513023c05552878b22165c83e5285a50a34bc1688d26a50b0b4c16a8d94a50708e41198d8ca50300ec01c8d9aa4ff10e421a8e24a4fb07848b8527b81ba0394685527992fa1e6c3d591338f7e44ca93bc037007634d293ac0ed055d49ce178923a9a2f012c0238d16a4a302640684dd58d0649426d6cdad1baa08bc6e14dad847a08cc6d65253887e494a938c0fb081521d609588750a2d49be06a9056a4db037404780ab24d743140e9523b8b22165c91d5269a122201a933c59d1af9499609e812aa4c701340248d54a49349849248d84a4c315ec2bc8e36a4bf16442cb824d040d497671584e11c85496e156869ea4b316442ca83fea4af16442c98e351a6e48ca92ac8890f39494e2c9859509ea1082928c28f0551493e836836083e31bec1cd86d7042a07c2926ce431c7a15f46c4524b8bbe391a924c5771b0548a601f9228a48f369c69f82d51bdd49162c88593193a329c2ef8ca286c723748368362a48716442c9807300e2182a920c1ab065d48fe6c8859d1bcd29d62c8859314ea29c42ef8a78a47b0584044824f04960a0291dc24b040d48ce6c48df1078a3762918c243044548be1298352a453040404d910aa39b16442c980850106182a780c3911a471bac3b049478dde3c02084c04902123aca2e8c65920fd173e0aa84fb026d042608486e900963b342e783211daa04240268ee7148e3ab44a38eeb13061b9c3928ee5219617447764947948e3ab40258ecd0b9e0c8476a8109128e13846918ee4928f012c766894705aa3b1c37390ca9a47042402689831dcd173e0268ee70a0e173a512c6e9148d256e1ec83fe8b9f04240258ecd009a3b9c2828eed12b63bac5128085010e04dc01580ff0b9e0892512c95b1dd60134773804b1d9a14147768a25246604da512c109009a3b9c016802b01fe10842e7cead009a3b9c0258ecd0b9e1adc37489830dce48a47728ec709c21674512495b809a3b9c0258ecd0a0a3bb40848155026e03fc37489830e521b9c7568ee51daa432c2e8cec705aa16744ad410980963b340268ee71a463484084815509f610fc9178137005a47342e88420a45f0144194832506421cd42e68958821348bc760804b1d9a013477392312456012c766804d1dce348c690923b005a00ac08482250a16021c210523b82a2012c766804d1dce348c69081370a1606b40f58edd044a090c1228ed307723b52918c04b24623b3291cc679055d48be0268ee71a46348491c850b245e0134773804b2456) (q (ReplayFast.packedGroup 6 0x4f4e0bb935ca307460c25e53d1870a3aa29e7c1e5044516e632c85b8a79b03248b0d16103a54f263ee81d2a5ef023c06e92f6a78f195c83f53c59f7a04a291ac0fb02313f9607d814324691e8e3c1877d0f024f343d193d0955f094415747a3a7923f943be93c50f021e8c5b693cf279a2aac5578575209a31e49e384510cca0ddc1cb915725760cfc1a088292122435c2f1888f10663f641e680d703a61f844be84ad0d1610bc24953c98efa4f249e747a38efa4f343c087a327a33a9c66747a38efa4f3c9e6878115622ab47f293c5071648946758b190b121904264904d18f21144332874704ae1e8c3ca936902c614ba87ac58b21e94f3e3c08cf0a79b1e043be8c570a82155c66753cb88c611843bc803103f60bea796c6e91e594f2615293c78f022c629e2c78118154f0e1cb825706c94f068a788c4a77f0e2c05f91bb22614ef633a83ee962f1d7c58b53bb8ebe2c629dcc58b0cd6228a9dbc4cd0da94ed633588a4858b0b1401853b38e1e17629d7c665275d4ec61ff84808cb7196c37653af894e1a1287ac6f92319171e14d90f50b8d3b8686b888f05361a1c1048ee0a75b02fc8bf51fd84ae0a948fe8360a6c70af49b153ab8cf61c1c2ea53a98202048a9d3c44307f547164be91c4a74b02d40ce536384ba4d8a9d1c6270c760a129d0c3dd27354e7e020803d04f90d661ac918ca73b20d41e45399900a4e642db539b9d76251c9ccc44507f54e5e322864118994e5622984849e471bbc79150ab8ca242aa9c9c39b07994e460fd82849fcb1df47f24bd585822f529c7c0bf03413a561c08e94a2fb114429751378cca44da23ec47b08fa18f2803c58b0df608544084fe582de0e143c08ab1155a097c1b890cf05760b246678fe50246055c0ce80bf22f93f960ec819a9ee7401c7f283c31ee54e361ed8400a717110c1ff53898cce1a1a9c3c5f5270b1c042ea41ff83fe00c29c1c3db07f54e062db85bb087a0f6432b83fa9013202441a410f8872043a9bfc15b02454df61228222a6f7177c67743e387c6135a9bcc13300610dbe0b7836ea6ef1204242804322214dd63a284c911794dce0b7937185820ea41b9521b873a486a9b7c8a511614db6329869e9897095c15b8215102b0c4c14d90d710291e6633a869d0f32312a9b5c209053547c635b91f09d2309747485369817e07640ce53678c8e1b642d3531d8cce4c729b2c21f03d944fe22b80bf227d441622b910487c300bc1f092dca6c707ec0f6536187624d7e0b7935d857638b2468c0bf2376120446888aea6b7194c9a6c25f04fd166e10a859b26994d661bc825708d6451c8a253578efa1bfc3ba535586f20f1c466909107321bdc8a286191cf14d16466861926894d4e220841ca6a319b42ef931ca253194c22e9128a44705dc1608370a0fb197c911907d050539e673c9100a69f47948a38f98a69b177c36b52d58b164b528edc60723b5236e2c588daa0c71d0c831463f8c8618fa001c42d00054cbe0a1932e80cb03940324819827e2062057c22d015d4ace11992b285eb056417a4d9180e23642863c143218d47462c991d092b301544ac47938ce21e4a870c6f721c11d7e1bb875ea44b0e2c912533588764cd298ec6432639313e07e8c4ea1ab036c86a51ff827a074a8dec13d2379425633791fe8c2b185484a48998c46226296ec67b25b9486e331921aa56b051495a52fd81b64bf2963c0db258d4b4621e92d0a25b050489652c381b64b0a947c22d251d4d2e09e926ca3a708dc8e950e3888a438a1ebc58d07ad3c0632b8f00a60f05549835337849a4cda376c38f0dd94c5e22c9316a5a7092c96952cb888a4b2a7eac22d1fa946e60ac91b8a0d30d2483448c58cd6231280bc0db202d3ae60738eb891771bcc45d48b9827622e22e2c6f30b8922b63a388ac913f0f7444f53278f023502084c0470211256e21e895aa4a303a4928520d8886496275dc6ef1d7539c621e8e708d8318943604a6583ca2992870c3a3241a438296ec7071cc1418e2c590632235455e1bb82a50ebd43961be82a509b245323bcc2bf264d1abe888915702e60dc231fce79243516d631f85b5192619043218c8f1e0232522dac6af17ba0e1412f860d0c7e287c50e9341192a191c3258779191e30745a285b5165a0df464b82a1256e43945c645b58ef616d228bc1470a2d1d7e1cb91fd25751abe9a58b450d5e325c3bd863f26962d143578c970ebe32543238c8f143e28742dac6770dfe17fc37392dd0b6a1cd43ff82ad0e794d2e3bc914919291de61c58a1f143a191c3258c8f244a30723afc3910ef21d7a357c2b506ee1aba9a4c3910ebd4d1e0eb81d501114d1684883608c0318041fc52258dde0814457922504c2097401882bf023e0c027bac38d1ee91abe1cc860d0c7e184c1b0933f10521bcc86b8c91018a0824577829b0d5e0a8464a877f059d4d0e97285d2a6831dfc7cf533f8c1a184c849533d8e1e176a357c671073e095c1bc933d0d5e0d8498dd15326354cf61bc839f0ce2095c86688cd08d6323c88088dd20da4aec1b08b450d520f1c3218c93267717fc4a3515d849e4572983c4fd026d41668e390d0902322f44088312800b0fec98383fe800701342749059000a000c3e7812ca473021c04290d1005604da050c087010248e204fc0ed01a2027c05053398e02174a8d8c06700be) (ReplayFast.packedGroup 6 0x12c93e54978cee44ea87dc65f21f55256359852ea24b04942764c378e8e30da76fc6671dbe011c892549386f22f9aa48cff90b3a3ea2a47c243055d52361bc83991cf11c361d2870ca9172f1c689454f8a5e153aa44c44d28911c3612b870c91570e744555487873240daa42c671073e44ba401c803225d520e1d2912ea06f44bc3b48619206d520612b93dca0f305c483c4fbd81f204ec7de50bd8e8619bc22690bca8ff1fb440e547d8cc644ba892c25706f20a94235912505393b7e15286670e8219042c48379072e095c23588d5119a235c86b888f1146424441d90f11fb24e649c493c307920f3411980db091a17a480881491dbd51ee37b9402a8f30de480542bb8cbe4eb415d5475817e517e32f945ea8e72354447931ca64f19dc5fc5255a4aa17ba8b2c43f0841458e1529136980b1c0c39c4bf98c9a45925f8c65322c52f862478f4897932f846028bf117f251cc9938bc8a8e751d45f8855717f141de327907697e32fc42a38be0a0ef1b94a3c4bf1979230145f0853b17e205c41c89076980b3014a398be10aae150c5f854798efe1d62a3bc2b30dc622f2a3ac54117e1482637b9208a8e751cc5fc50e586724392a39c54917c149f6116927c818f02340635471a5f2048aa37d0031e2613847fc546d877a4032a35c0170fb60592a34c6792275519e4478828a8cb03e43d053b58e8a4ed29f8c43527e142ae3a690aaa8c71bd4a224f298dbe3ca22e4c6f30b914e5e328940082fb18d40be4d138dbe344a9b2c643272d4b4e161936483d307a4969546195f62c4c2068ae8a8570adca1587b2a1cf095c87387b29877150c2a68c3aa7f71c1c9fd545f890a12048bf845525d244ea9c0ca65270116f632a85bca8bb151c62b545b8cca12bc342545981264362a2bc11303353ee609d80f91f71515612b8360a26f191489b545382e25022a28c37705b13e6e83691151f35513e33c84a0a89b12bc344544b8cc61a12907c4a5241d3c2e33c8f0a90eb050443a51f78966124a8f7c94723ee47ba7cdcf9b0a5d4f7e32593dea893162432494478e8e19c412b88a2982712bc25a8c12905719747ba4617a2a6239441587950996440430b852ea88b19bc88054418ce25102a01c2b70746500aa21c26704e618f2a20c66f15d150fe17881a0a87b04049bf543b880a124a377c65722221bbc018414f829e04da377c3f708fd07fe32686ef03fd50e699f8e78a867007ca1954378ca61a6a31fc6630c7d50d63288fc8a86701bc0915431849e42eaa17c6630cde31b2a16c051009e072a73bd07f25ca39daa15c215104e204c189540582a604da61bc2572849293e5278a510c96191ca028c3686df0e241b7508fa11e4422a14c66322114fe638793f8a84f0ad416f5093874a19c412b9092a84b19cc22688a4a7bb11449ee498b9316237aa11c6310505508632982808b9319a42e4541f8c82228a224c401089150766238c6f094e3372162c2c30589506e06b81d2a0cf0e6483354198c761184231822100611c2638486d4a82f138c81d41ff8b7a07fa173c2e70da94d0e1cf8fb2a0c719a483145f38cea17cc9a1907ea8235044595837d17f950560b78e2ca82719e434e461b8e86186aa01d33f26a9481e1c4836c95cb1d1c83694028d6b19c4572461b8c2a1ad48c6915311be481a30ac61b0c29502ea058bff073e2b52572c66f15c950461bc837716b9503e818902509c23c7aa06c28503ca4a8aa05c399072e2c2aa04c0bf03394ed62c58451276944ae040912aa80f1e7c584470b875e1c2c3ba4cff8e160ebc67f5405a44a32e2a01c6b111791e8e26387a2a803114c24142bb87160aec12f90b1115e07ec35753c581f204ec9e253fd875e43f21a3c2b902420d1c17e53fb8cf6174a9c4c2a527114fae2218402a7330a9433386888b7b010c02085bc83ff07fc9cc53e3875a29ca032c78300c94f8622b8484a6e305640914b05a5762c1298fc71122f505f636182c107524dc40be8767263d49e612f9372a12f038493c40978a9a150c61f406580ca1df49f58c551d4e025a3d1c3790e820e5415b86fd0c1e425c1e34365a1221ac204bc0650f461df42a18ccc80cb155c03287a30efa4ff49f04065a7d61e8c36d864327c20de41e388cd21221df49fd861d08960d8415a93e30aea1e8c32193e106f21b6c1e388d521ae223c46b883b27d64fec46690910c3a0d9404b806502c61df4a0040658c2e1874152829d079a1a2406b848d00ca03229fdd3eb0f461b6c9f0877d27f60de432183c7119a424435888d50e820d841b288a3056a058c3338abf28032b849ffc38b26d14fee12b93faa7fb0e5c9fdc54316094fe633e85d2a7ef0e2c6cb53f58ef21b52358c61b0d620d829f9c7050dd20d2439c53f18b3a0fc29f7c43925e14fb61c98a72a7c31df49f687a30a862fdc2a693e0a3cf1af48f34dfd857637f29f6d3eb0b061df49f6825f070a05dc46091c7033a38b422b846308c200f416489f300614fb69f585830f461df412f854314da29ac61f8e89070a02fc35793a3271e12040fd81fd25614fae2a687a2830306049b853e9887212f29f3c1ef20e5456606d84bd22b2217a14fc04b008e0a7a9f2d3611d294f8e7448b3ea7c33a9c5e753df889a228a9eec67311450b6e19c82daa7b7014c02a85daa7b318ec14053d78b72247a9eac0e30551))))) (q (q (q (ReplayFast.packedGroup 6 0x331a059d10b0c4616548f580b320e12ffe2ee862303e618ac5ff869c9807164454a8a930c5618cc368862306f242c46014bff85420cdc60481f30c460d249308bff00661e0c54185491479498636186d10b2225b454a876706fa0e4c26cc4d908d52ffe1a482a1066e16445ff8b63161e1d7c97a4bff83e630242ee834924ce1e0c39783370c5618cc36886230c8e1b6485883d185420f445af8bff0ebe2c2a1e8c2a124c22cc41be83d0a4c30a841bc83d1878e235c41d926107a14bd60be8c02a5434c841b852678c56188c34c4c098bba07cc315862318121a626e6c5930b2e48c48614c099b9a2db45588aad071606c20dcd2671add06c61a486bb0d861b442c9859705fa0bec0d8824904e2302411180ff065a070c0dc41b18da21aec17e8b17036247b40c78183126537362c882cd03e61e0c35d85dd0d861b442cb92a10e72373410390cb010e020c19881350a4d373667092f5155a2ac40f98dcd017e315c43e853d199d373636186350da2188c140937905560cc46e68133038624ca97ac2cd03e61b0c3688591065a432c97a93798c6a188c14082ab11054bd636886c3065e2ab455885970b2a02d49bc52a183e61e0c5568ab125ea4a8405f887d23294bd6556817ca5430b3491d83370c6a188c605828105424eea920d37b19d5331e29f887d198d2aa63198623276921f62cb8595248107ce2c8859310fa07cc71a87310e5a11147218e2b1c7a18cc26d8e8929e11d6631186bb0eb107ce43e834903e62aa436186bb25424bd4399878100ca164c6548b4b1946453446a888f26a22bd297ac72f29b6391a950c34b0d861b4436485910b261aec6728c9d00ca391c46c85230a3a256471985c311063712925c2b506f60b620f9d2a103e52a1631186bb03261d820f9c87d24961cc40f98e430aee38f20f9c87d0b261644925929d1c6a11149408441084e0d2439885dd155218d43118cd7150a336c5af86410cc2390c6d48e3303e6420c670837d229a384446a888f0d0e0a84153828125ea064c6c452f582960ef497a8e1f09d20c7c6ad524b955216442c994e719ae492c66d54e790fa391c46c859129b6420c67585492489536e94e8da90b3a4834715487d8d861b4435d94e710fa536aa76c24711054a86841878490fb420c43e4dd38b22164c040807f0c1521f63c28dd3060a2aa4a7394ed29de21f433087850b22539ca768aa900ca327403286430bba18cc31a86230db24a8444393670b4a07bc1f3827f06ea529c46a888f0d0a11fca78c46f184d4a8631a86d10c461aec469846b06ea0efc950827f050635d492f818f05f953be3c2859300ca328a43ec78510fa374e0328ca890fb177433086430d0e22cc3c888b5110e37243958dd31ba210dc0a685750b221774032914d0a3621f440f8343046e4d9c64e54ed8b261644a738aa90d8618ac31986230d76094469b92750882111422384a10e6e420c3c2847f00ca309c6548ca318c2129c717840d0a8a32042a88c8ca9d7019464e524182f626ba0d8c6c30da206c492054e98d063762a73c6c30d76420c39a87390afe1e120dcc1b9126553960ca8280a9c71cd439c851d0f09373636186d10b26165c1118616981318d431185930b2e539a58bcdcd1af235d41df8d7295532a9c58b8c09155218ac31986d10c4642c258bc6c30da21aec58b94e329ca536ea6d8737065a0cc422381ad24ad538e84194e2a9cf4a8c86154e58d861aec39a54e38f0a4bee0328ca6962f538c1a48b1696d735f46838d6d01ba050c97d4b1796d60cdc1508b16a9c7538494e8aa9154e1b3c31a86d10c46165c2ca8281031a02d40ca803102660442a70c3490c6a188c91d827ea9bf47b405a910aa9bb1cdc2238d36a53f041c94f54db8d8616442c986bb048e1cdca6cc4470c15535e3c294d580ca4912a69c0650f0917268a0910d0b9153461cf82a51fe142fe39490bea99f19642fa8322a99b15ec2bc9052a9970ea4160825f06e553261778352a98f181c3048088a98b085448054c380e601bc29354c18cf2015402794bf88a61282a5ec44d21294f6e37390848e0f19ec38393daa97719e43138698a97317dc99c54b7887e173c27d802d083952d612290d0a9671bdc1ce8408a947362c06442c38e220b0c36a45d58dce17529c3d3870cb217d453283228bab17d42ea53cd811a4f3297fc3c3077a408a44ac05525fd1e5e33982b7072a1bf410a94af112a226c8368797102e1ecc87cd0f921e13f2631d86291f91032e034897d10a61edc065841090230acc371833910213efe33694a29f3719c434846198cba0e1c12f8fbf0ec1185e19681b906610d9e26586171f360d9c46e86192201522ea4588e0a963177446254af8df243b29fac6e90e9a18cc23193f4a95b131c37a861aa8571beca15541f8b12507aa55c3971fe14ed605b8486a1eb132c3a390f506ba4ed21b2c747078e235446683652901445e2c48647222e11aa9aac0bb04f9422e36c93548d231a44a5586a9211552ae88086a50d2152a68aa8222a94f190c1e354a58c9e3dd2a43c79511c622148a99486a9470e843d982150eda0a6a131c2c704c60dca876c66b21d9528604d8030a76f1d349db543982260b7a9a2c399267e50e49a283c6a93f23341e3549d8dd2010401f82fea70305bc6fe45d58e0e19ec9fd93810ba9526e8a39454a933) (ReplayFast.packedGroup 6 0x350c674837507a20d4ca6482cd05da34fc6d3814709c249f451e80d301110f460258433007606e419b80b30b22164c09c815d02b2054c6c38d3f1ab2138464e8ca3172a32a41e8820f06224f5426c4ce98b2602cc2cb82250372370c6a186350c4638341108ce902b2358669f84e119520daca494d438166164c0f84ce98c4618d4110862b01120ab41f74c559a7e2d7e27083d115e92c3e0dc8e4713ef1dfc08e41f1932e2a7c10a8930823b07c4841923b059a0bc40dc89f71c5234fc72387850e5e15d47208433028e1384986811c93ef07c4841923b05da01042c989f729ae2c3c70883791806177c54f836b17912c3e2c88593248127de2c8908313ee4914319862319d20fb48c38c5493ef535c71541f183e206e484187850e5e535431986231c52390426d8a3f147a32a443e8c8d0a8a3a1c61349339c8e38ac2ce8da883e307c42c980b30b2e093c11281b90b22391c7158da91b8a16746728bb3042a2c3a0f8c1b90b22391c7158da91bb2167467482a5161d06e605982530e621cb40dc81f1239a0d4c4fb893305e22c2c36886bb213e161a585c6350c460a12499c72d13ee094c05981f1239a0d4c9218dd320be1cc436890a3126638f47158d6104e211bc9df8c26949738246fd84e11a5d27de12980b303e247341a992431ba6417c396873105de27dc13a8d6093ef07c49218dd304a6473482f80b306a60bbc17682cd0e5a16442c98e35084e1cc42cb82251b5238f46ec927701ce390c6e28d43028e52621b5c6350da24a820f8c72d0e6207c4361862b0c661b3c2c98051009e015454f84a10a1a283c8a18a4a83e31cb42c980b30b2e094c11281f11b8907ce6dc84731a0107c60f9836b0e5a1cc42c8859525d207c21b5c6070e5a094c315925b217507ce3968253016618d436881f300fa27dca648b5f06d62c2a5afc6350da248641d849f78e621cb42c980b30b221654974893307a107ce2c980b30c0e094c85d81f307a3328c10a8b9483e71cb439885910b2a4ba44994179816618d436885970b2a24bc5668931072a2b640bc8372837307cc05985dd076206e43968731036a49320dcc0b30c6a164c9c081b883e707cc1e8872d016618d44fb8b0ba36e387a1e8c1f30e5a02cc31a8acd13ee2b641ca8e1e83e71cb439885930166094c2ee835302ba49340dc41f192662bd20dccb5f19b62c2c0f88bac8167420c059417d9a0e11d471240b382fa2ac41e880b303e618ac31181b90e5a2cfc078869e837305f4059834916da4a741e881b903e618ac311915b1f9a3f74706515b82fa02cc1a48b6d15620f440dc9229032a18d43688e0d06e242c61bb8c0a96630df41bc8b309c7300f405a811f221505f61e881f30c56188c0be8e391fbb09d434e4e3987a200f405981b91c1a0df41bc83491ac718ac31986d10c462cc44b690b082fb0f4401e817d1ac602cc1e8803d03e618cc3678607031a02fc05d85390e7a363e5368a3f0a8227ca6b1c3d11ac603c46c74d63a9c202ca6b0c6330c46120c71e8d111c563584499d25d1a850f460f980b312664a741a48d63066e18d431182810542363c1e88c0b16321d7c5b64d8f81660d240dc81f30d8618ac31986cf0c46164c3988b3f00a2013c02a896d153e24c44e084a10a1a4aec5078a4b278220a21e8c93301660d243118635253a07cc0dc828505024de46878da7022e499c39787831c820f440a581471b0e064469f43d18372390471c843701c2370c025803501660cdca4c83eb0dba192c1e84d638c6a188c15682809ac311cc6134b3f869a1cb48ed4933870a18d40598623253a0a12196c28f1ae104be6b08d63078a357a059c32d126602cc94286d10d76363c17f8fdd007a21f40978b6d16ae02fc2a28b3e825f06e4059832d12662c5c0f992851b1e3f7401e85970b2a491c60480bb016a00c409794c69fbb02cc4998df18c6a188c1404d8f962e18d431194e498131b3c31a86d10c46165c2ca8281032a02d40c68fdc92670cb40dc81f3126630246c386971b11302660483c11bde1a5c6f849338da21b0c0f980b304ea4de42e0432d8b26165c49992310659302670686971c210cb64998dcd0d861b440d6832c926702cc4998bff8c4618d413f4933816624ca412c247044506c611b823b1b1d02ce36186bb03621ce492f80b307161aec1a340b383e61b0c35d81b10e6e1ce434b860724be010494286d107160bf408f80b28363010494281f30c56188c412869d250e09bc0d8482580824a14361862b0c461aec30386090e56496c34f8089104a3732499c6350c46456a0dccc0903e61b0c35d85dd17fe1ce4942862b0c461a746e68155126641c48b3920d0371459e020824922cd06e631586230bba07cc34e86810b26165c918923f0bba49fc6e683050d861b4419681ad037141c62c9859509f61082499c6c30bba2ffc35d87390c56188c0f9869d1b9a302434083050b26165c03d8087084e110c21f9071246206b449981b9247d24ce2c985972462373494286c30da21aec943826f04e20bf407f81c30c2e24ca0dcc23f250206e40a4920b009649846d08d9d01ca170c92a52618b3a07847128e2301ca4aca905cd8d0b3a36e2838c6c30da2164c2cb920a99af15242a58c26981307cc36186bb0bba2ffc39a8783181216449428a939526335a663c5930b2e48c2549c5911526)) (q (ReplayFast.packedGroup 6 0x2dd43df804f19d2366c6728d7d0286343c01e8099221603dc13a8dfb05ae0462687cac11b7217bc3f48b7519d233946be91811a0e05f47954ce9809e17bc8c08041247609c41668d0722664a2409d8d6d253e354a672c5ef0fd22b046dc8d9b19ca2e0c68385ef0fd22b046dc8b752302061c6b6817d250533960c98b83a51e37ea5bace2501ce03840728dcf1a0e35f40c982711bf64a3c6cd4ac1848a220a2f7c7cb0bde2e0c62a45ef822600dc6dc804b16ea17bc6a9813b15822eb43cd8e2501c2341c36880e701ca373c6be824f04e2064c0ae90a2975b2eb47124c0381aa031a5d6c43724fe1cc471345ef8bde071c70b45ef8bde2eb46e74bb58d061cb47144bad877a2ed22f7ce2b049e054c5ba8db9009600dc39685ef1c520d4c39782331c4e051c3cd8e250da21aec07280e11afa341c138909e96eb36e45d68b74977303940e94bb5835e35f25d6cac1063e385c18287f3253a366c0f091d5038a346a560c233158238a25bac3050f962dd25c1c321060a2dd69488d529647012c119879a95831cb4715497f868651fc0fa45ef8b22164c21385ef0b4a38a22f7c4270bde10bc4b6d0711c450bf636886bb04de0bf494348cb81f225fa2c2ce270b0a38aa2d2c2510d2e182a1b9c14302310dae0b6910a82f30e74560411d8b26165c14c82291b7102ce059811d073604741c98178816702cc56680b3132a265c08e83930c6a1b448db932106e504761b5811d016625b44ca89970c461aec1ba875b19ca2eea1b5c11d1c2204740598e1f070a0ec208ec0b30b2625b45da8591176604742ee836b06ea420c5dd864708d6235444785a505421a5c6018bb88b4b18d431180b30b2225b45d99083177604742ee836b06ea11ac46a8bc726ce07bc14086330d9e02fc0c68539012e2e521b5c0b312da26544cb86230d761d845dd836b16ea0de41d88df6823b02cc4b68593176a16445d985a50bbe2ee43c18bad016625b4361811d0d761ce43198623241a11fc5c1854717291696059896d0b4a420c5dd45a5816625b42c88bb30c8e1b64674837508d623545e393670b4a07bc68780b30b222ecc08e86d10d76491c4658b229a1f0f9c05986330c460654687848708ee2e0a674c0b312da26544cb8e0d19cb0de41b58b7499b71b0c2c885930d76537439a4cb38b26165c1218224952752744b5409d807e165c2ca809d020200c24b6ca93070a25b2549ca93016625b408e83b11bc60ce41c58abe961f070c0884a9d8b26165c123822492db25b46fb8a9d01660ec254ec96d023a378454e8b0f067225ac1b54b0f8da218d41b88de1153a52749904a9d80a2014c587496d823a164454e8cb3003e01bc3d4896d024634aa659ca9d210632cc5568b6d06ee0dac6054cb386fa349a601c6610d0d2d9e6a58d590b8635525afc6d1293a1aeca6f4a9d952624c43688a930c6a2a741b88b5f06f22b625afd08315262c6254ec6bb0c462a743b08b18953b0474368949d06f24c8456c4a938166164c2cb8229153a0ec46da821515262d7c6fb8379210633ba5afc5930b2e02cc1148a9d076236d410a811d1bc60ce45b38b5f071e33ba5afc5930166165c1148a9d076236d42c8821519ca4d645494a9d8da238b42c98597016608a408e8a9d1b5e36d41b481a71b660f046b84a9d8166164c0f88215153a4c82587cd51061a36ca549cbc9042a2b6234dc085010e0d4a1e8c3d11b011006319862309090f466b885c31b0d07ce8d18c96823b04740dcc6330b2216547448400823b07cc08e82ed247504760f9811d037202cc31585910c460f4454a8b0f1ac2093c34d877f0f062a4c6754b0f961e1cbc2c883d1193a300c4fbc4db09c634f22f7c4350876389a1e8cb0f0b260f440598c55241607cc6a18d6113ee2d7c2e1842f023a1a0436186cf0e5e328c0328ce919b6389c2888cb30bde1434166815306a535860ac94c88bdf164c0598c55241606e408b8ca30e5e17bc674889d1b361fa47ea4d438c56188c0dc811d049e1a7262ac5930b2e48b2601cd3509be389a4fbc11d161e1e0c58789f700aa2d8c8ca887d1506335c5564b638c66188c23f4b5f9c4616746ce41f383721b0c35d8b5f0e6607cc93981f3023a1dfc62a86330c462c2c0c4847f149726bc8ca41f3823a1dfc5af83d10da2164435d81f30602300c5258b6319d2366c69a82d716da349e4b583791ac533a62ce8ce896c733ac1be8b6299d336942708d26980716446548c9d16960df46ca8dfa83e72d7c08e877f07a206e405986330c46164c84e923b059a350c138927f0906300c6518b9515ea309c10a81f31b7d300e3198623090633e46748c031a6933a693b8c031b72389c712804b0466051c84b4c0398061b441f6941519d133e66838d0d09c233e26a1c62b0c4606e434e811c980716446758c9d1806292a674cc57184e2f3c1bc8a4a98ab04743c18b0e96bf1cbc587c11d0372499a1e8c1b91c8e1cbc0dc8e290166164c2cb8e4116be08941e88dc3010a2c3ca648c54961f2d7c05983d1010a0d4c03d8073161e06e47208e291c1a33a41788d6099d302cc1a986350da2188c8518e3905092d7e31a86230496093c13f81b91c8238a431a8623049e092c14081b916be065469f4b5f837209146e180b30b262d7a1e8c1b91c523904219803b023a1a0405985930b2e08946e1804b161e) (q (ReplayFast.packedGroup 6 0x25524a8c6530f1924ee1d28f98922f15344f28543150e297a236c46d0db601d403c82af1b72379c4d9446d922e1b6c03c801b060a43440628923008626c448f8647073a36e423688ff06ea097c3298220922f245c36d8043224623743c8854d12a226c46f68de3127537b6021803d08ae37a632884829bc71ba401f804113ba36e4235899b06ea4222543c043227d254689188df102619c41d3807900360c1486886f7150e191c4a88de1842a52ca543c6db13530df473c49179bc6245a4a8c0431362031454349179bc226a42a1891712a219c41be92b70542379e1c2939e9bc7378442d89a98a8626a26f0c6db1b7137561598d869ba300fc020939f05f20a8426cc33709b1373e3bf94a49b731bdc1bc94029b6b41748974db38cc61a1a6d3cff908e63a126bec041008635f26cec209018925b6024896c9b37441c90d4d958e0217dc3994d7f809235fa6c3c589231d1e8e36d87a29afb1b9c75b4a9392d60ae45494d7b881a4372063c08d01aa467406346eb8e221ba415c93b68b7b1bac2de4d79a612123c8c14d6da42e048a6b1c035008e49ba6acd1d30f8b1f1495a4cf781b64c0a542ccf7170600241f386330d9e18d436886230d762a140c78189032a357c3b085391af20dc46c1847f01b611bc68a8883023e35645e68357039235ea6accd7906fa355659b85431665354e05f9194950b33dc54281851706354c6aa4a8599ee2e0c36786d10222220c6aa8cf7150a1b3c319853900120f9c311847f1aaf07648ca4d559a2a036c6c14d5399ee00f436786d1009e220c1b581109aa34a5c6b94883807a165c2ca88829a3f0e2c1a94cf799ee038406a8d1f170606cc6c14d3d80120f9c2ce920b247e0c346a44cf7970633ec69e81b319ed34f606d8d0a970749ec0728d3d170609d470281c9076e386a02fc06100be22242f64d4387aa103a69ec0e301ca374269ac42b20ad349e21790569a3736b413881169a1f41ec9484d078372121c9314cf584a6417a0fac05103e933a60a5813d1aad06e6026804b1b7500260dc800898ab05246f64bb59c020f046f44bada2c24a925c1c0e5253521d607e88748b4b16442c985a496eb0b345234b6b84a642ea587c2f724bd0dae0b5836a95831b0c35d873892db04eca32448786423152234c6470db211b20bece4729d238f204ec051020e2c3a004c09d001215fc715409b82561f4c43f85188013389c2348d7d029602742ba80091a6a389407284871ada026c0c48d1b1a0e05f49359308890f11a46be8e2501ca0274713814b0aea164c2ca81d30fba457c2ad855f084a388c97e8d1b038a354c2748c4e88d3076404e42918aea074a08ec2d1103102760048d35007e18cc31a809d00a203fc0d781bb038e07148858d7d1c2e029c0ca83b71bf502766a9811d013a35b208ec0091a6a00fc36186d10202026c0b681c12216346c70b80530ece36e408e831111f9027614880091a6a18cc31186bb08d2063c0c88487013911a614880091a6a18cc31186bb08d206543b092ea9107013c78444699afa341c9a5857b1c490a460b889ae83eb03fc885409d8ec2465204dc04f013902668c092888013002404c8de7022608ec11b8dcf05fa366a004ce250132379c0a280091aa603e40fa8d07052204643e1809b0fda039c5ba8dcf1b72373465942918132379c16a82d31b3609ec6fd41f58012354c07c80491c4a02646f38145022600dc67a862b0b22188c070809b02320b3416a82d31b360bf4865925f1b9e36e48618e2924fe1a74841830d0d060fac5d782a9176e11a41488289222d026e07c80491c4a02646f38145006e164c2ca87bd0f8645d482b842724fe10ac711842109ce04b4182830d153a36e2004ce250132379c0a2803712da220c3e18ac10012346c023879b0fd2026c6cd82d50232004c0fa4b0f8b2e165401e94a081373894560803712da02646f381450012346c023879b2302220c3e180510b2e16540208b0f059a046407b80fb006235b404d8d0702fa4c22587c09902260bf46e780471bce051401b85912196497c6dc8dd51c5100267128ac111061f0c4b680510132379c0a280370b222c3c6e780091b36010494f8d6d01f6046416682d32196497c6fd8db91c5209ec5918d0723021612004c8830f863894560896d0132379c0a2803705aa0464004801322e12c3e04c8de702260bf46cd92b5036e35b2560c0db01ca346c0d58d7c910738943f6888301ce2dd46e78cc71b71220e712896d0132379c0a2803720ae012c6dc8ac1010e220a560c0371c4a25b404c8de7028a415c0238d1b009a388c2c98595093a107a4b6c427086e10ac4b68e268bdf08f48a8458581be4a2204cc5ef0fd2044c01b86cf0da2165c2ca8ac11b72012c5ba8b831b9e08bc2c28d7d02860ef470b8bb5051e346c0278ce916d600f404c8b0f00612dae6748585158236e45c18dcf045e012c5d6803716d533a65c18dcf158236e401b804b0bde1fa45ba822f0b0a35f40a183bd1c2e2ed414781bd1a352ed67128bb5175a0aa25dacbb51c55339623a80b08b0b17bc3f48ac11b722dd43df91810c66188c6728d07030a35b4542847f135e3fcc2c2919499cb02a40be80b09707339468d8b831a0e02342f787e9158236e45ba9196970709d41388d9b158236e42f787e917050dce07d837299cb17bc3f48ac11b72) (ReplayFast.packedGroup 6 0xf42ee80190082010c23680330b722772019c01908da245c4e1803313ca240c3218805229a23544479399095e2764152803d00ea01e415789110082010c3be9490807b00cc00c803d08da279201ec03d003220143cc828b052f11b44f5428ba8e6453201ec07500f200cc1578019007a0104481865f1f920a0200cc28b122e006448480331402199c3cc8a070c962014110914d054a23544478689096a27ec03289f4851700cc03a803d008601e41458297055e369a14bc917003200cc50082a512110a2e48b80190066280448482a500ea00cc03c91a8803300cc00c8927094e19943cc892b0c96113448888050036010403c841f051623542f1888f09261a1420285dd052e4fec11189230b863e8220fc0331222201401f8041008601e403d8fbb1e4e0b548078495083e1cb48aa8d7d0c15107e4888043100a01047dd803f1e4e0b54807849500121d2c48b801b003a01e403d9049083e4fec9d59155083a434418c872309fd107e00d801d008601e403d8223083e248c7ed85c320891256021877120950a2e32586dd078e11dc14542978082010c2ee859d27ad0a2603a803300f20abc6f34019803200cc3cc8aa30a96151453b855714bd006603a8033122e244400c80d10036010403c84a7051212546cf8da31d8a0a5c7da92b91f420abc1478fa6852f19141498297226e509445844958066125403a803f00f20abc1528f0e892b2014019807500f20b5424a82af054a3f9a24ac49500661e6403a8079055e0a946be9001151e1cb42ce8ffe892b00cc03a804300f20abc1528ff48513129c3228805007e010402187410dba0a241e3828b08ee3eec16b8f26851700fc01e80411cb60b5c73d4289894e1914339844d00ea245c488801901a2201400d807911aa23342f1888f0d121a142ee828b092a3474202942527f60a241118eca8517129c322803f0036010403c829305160a3ca128dbd1c3234ec6cf90d1063a0b546f5491f8c76120a48bc571122308840198aa7100a01d403c82af044224bc3cc8aad229a233484892bb1bce26fa402c79912ca20144aa854912892016110856112d500ce3cc822100662014556403380861e64110803d11ee28f42a689f10ca200cc3c18a830a7629ac47dc457090523de3cc88058ef6201242dc2571f7d1e6603a807907224e7c1f482ae8de30854a5743818f024202110c07500f2088415788fb07010e3637287810eb90e06378822100ea00f4020807907020abc7d487991ce50e061c0822115460a941c646f187020884551838d054a1bc41c0822115460e3403a803f0082010c03c82af073e3c4c42d896505ae0b541e48d7d10722a3c4478641292236ca42dc07500f20884157838d07022a8ca68876304b2216c1d846f18de21e661c0822115460e3403a8079055e0a9447b8a37008600fc786879909b63c4247bc38104422a8c1c682a500ea01e41578381146e1e6426f88f691ff42a40e948f78086138c7fb4799807a0104021872b0e4216ec2408a8f13d60fb423a8ff48de30e041108aa3071a01d401f803d008601e415782a51cae3a042718a3686bf0ad4849422186be0e041f4939f0ca60a8401982210d2e1bc412f89b88de30fa41c68671070200fc00d804100f20e94378896504b20be48688991066e031437b8c4b15311bc61c68257074a19c41c082b506ee4aec84988290de21bcc86b879915310fa632786e507d10d7e1c6867107020dd41c8839f06be095c870899104b2259498d879e86bf0e041af45bd85aa3c4a1c6c381125616f41c689390c9e1ba41f4c77f0eb50e362de8381125601d403c838d07d116f61c0892b11ee245c493864f0b7a0dd4110825f06ee23fa2dec917124e0e0449585bd123e010c49c89110efe40941f68d45120524e61c083911255245e03a80790d020abc1c0892b11f70e449cf45a386f61e321c0c38108db00f402184808703245c1cf85a310b6254449c83810d0223ec36e854d08da25ea4a8c93907021a044e489730db611b6236863e927349e42d1c5a3122f240c2a6891091f715344a245a38702190c2d1880186f21e361d289168b431e44a53446d86ea01d403c83e9855e4e7a1c0c8fb007e01043c686e907d21e340218ebb0ca60e04325846d1002168447f89ad0ce20e7c36c8e790dee09644b745a18702192c2d0838b00863aec1108dd104aa3e6c48f480186f2268a3c6c3810c9611b43c68801130e51e4329895106ea088412f837d12712546236898710020e0432583c7119a254453749878dba2512400c46d12211e361cc8653073e1e3447f438188da0e0447d89c910020e7c48848018086200432389b1144520064a2803d00821b744c3880111ba1e441e38375274650d24c3c7510de620143c18911143a28ac9a7853f0b2619d44d19105142d208e33a94b8900b194c01943818082010c47d8653100a261c48189dd073e1b64323882306ea0e04805899a9047208c6e883791335261e02080430ca600f41c593a30905245e12b8f9a91f711b45184801807a010c7d99101120619bc9cb890888db245c23686db136623ec1cf867100f2006c8688043136203144c389890c8e1bcc234948d06fa20044b749b392a209644d988cd2122416c2d08a6f11fe0de481b4a6fa0b616847c749b3808626c43a8865300661e0c4d9837d08d6152453749b38a92)))) (q (q (ReplayFast.packedGroup 6 0x143c47889e1007600d401c803708f2238446f8bc710d620342728a8d0dc6258c4a382051d761cac302905f017639fa23cc51d148a28d428789e10b56215423c85c9140911e64f0851d148a1be451a850f081a11e44f4889314b221a443690dc912728d447886df0dc62a3453e89628b57131c01d8037110e21ac879880d09ca2a3437185c912c62814a5889468b5327842d48a35007617244708bc70b562a844068a8d1126154c53148938a8227a432b80bf2729203636f91e88b5700e401d8783140219e454686df1e5216ac4f485dd227517262ae9141155516a64f08a051a6a16a42ad8a450b92263c4948a8d0bbe2a843c18a351126203447082dd12de258c55586e913a9224e37c8892925328d4373892912de2aac03289d58dfe1cca4b7c39d28c524a637c88e11127453c876821512510b7601c803706720acc37182dc8b9328144f085a90ab6291420686f91a6a162c01c870527e6258c44986e70e661ce43be833715561d0c50688df11ba17244058871041228d426386e309de22f44b78125056226dc1d4833491271be454685df15421e0c51a889313aa27a42a08a630aaa283455549d5a92e2aac9a18928912728d4546803911c22f1c794947513d111e601a803b089a191425384788b5334d450289e1007200ec4fa8aa113aa2a3432088930b5127564f08a051a6a1b9c4ea877d1a3927564fa8aa113aa1ccc52286ff0e0a2314555898f21e6237c90d49f58f06312c54686e7264e22fc4ea8aab0e0a29144c788c5073a27d2625cd3b1127223444988c5189534ee01c803b0b561b7c51a4d358bba28144f085611a3b2aac2ad8a4519ef23148868a0c9897156c5224c098cd2184254bc10326fd28062ff919a874f0e9c5004a59807600dc287851d09ca131c5224a29807200dc1bd942693c328a44f08a970cbb19744914a2993c20e4454b45ad8c8e11ac8d6803900761b642d649e194b227842a68a2894b328a42a18ea714b12c961be837916492eb607e81648b0b0a4c4c4411581be08bc08a858496bf4a3c16b87ed10b31f0c005436b8df21034335845109962164249401980320daa0fac01903e92ab600c9320954f0064604487d803221f2551c019298d2a6600c93f4952700649a348958032225215dc01905752a3e00c8f0a8ddf006437742c580320b12543c01927a12a0e00c93ca8d5f00643574a7d803248923bcc0190ef129de00c915c94df0064754417b803205ea535c019247914ce00c853294bf00648f5494b8032252a44cc019113128f600c910e906f006441b473d80321cf2416c019105928de00c9176916f006445b426580320992464c019119128c600c90ce9457006488f4a238032444250ec0192215285e00c90ac940f00648574031803200c2044c0190111280610a89fa8e131d2c38442c780321b3416482c704be3c2a4fdd4af13eb4434a3149f1844e3b0c123873a93d7162437082b31179200e40194a693cb19ec11149dd827e04a24ecc3971dbd2546026895093930e2c5af47418e82445a1b3c6f506cd270e01c9498937f1d14a4044cfa41a133a144c4a7051126e60238cf69367191c84549ad8dba492a161c5970585268e1d0942a801704ec005499b81f64a4a4cac4291a85264611693049313035c95243478dd20d1a4c3c6e923d91ae637491fa85f71ba417d46b78d721aec35e86b705e9166e330859a92f71ba484f49738cca47da4b7c2b528a125ae3a093de8f27189ca0c45f38e8a4f7208cc64d0be5000e0a0800280371bdc3c940118032111c1289176801703e408c400788e6002c3d580ad000e004400d496587ba4ba24aac5cd12b116c637485b092a3039469a494588e60a5a49ccf8307764022497c79120da0ad48f2861306c124ae37a9344924f05dc46049238dca1d8248bc9170a7e45b248bca190a92299a488c5ff15291bb635b86bd0a19195632a86ec92131c0c286490383c2356217fc6e905fd23de0a5857903a521462879124900b194490a479981ae2eb2207c7b910a20324008840e8d0b0f5421483f28b7309140ac82e506a5156601a80e10f3913fe12582f1242e46e226cc15b02461ba48dc84430e621c7400283dd05e9133e0ad84430a4e1ca438e873125f20bd48dc84cf000912560af85810a4e1c7497c84f105e911b63828738883f1c4409a850c865f0cac7ac832e86031c5c391810c852f0374941428b886210e48234289889a1994249425984b23e1c1dc8f7a84b30f14a36422180723eb203dc6e9057e0c0203cc141025501de25a84a717a501d613e828303ce081a021c7830d41010600c808922ba094439a403f8322062c0e5403d8c9a17fc1914033a4620cc200ec01900a246ba00dc03b08e610c472a4019803623dc03a8079055e007400c401b8442006403b8075008601e403d8ebb22d2006c150801d87164e7a00dc221125e0a244df839700360de400c82cd003a1364549401d80360a2411089bf125e4d644ca401b8f320884556801900863aec00d88f71545006e3cc892b054a1a0403a8079055e1e6400c825904422ab437f8a8f0d02006c03c807b0066182c33d8e610f32088455685710f320884556803f003a010c03d8a07083a28dc2ac8a7d095e3fd4787900109c21cac7fe40338f32264403c801b21a224ac1108aad27562a642ef82151f8900663cc8019052e) (ReplayFast.packedGroup 6 0x37b48d387210e2a1d2c24185d1055e3aba2e8cecb0ba200ac1f1426984ee09a276fc7771da315ac8ca4ecb85ce39ea762cde71d7b23ac0cc4c6b84a229a2589d25316250896121822484d709ac13c863c9827304c6358c13094e310271ac6212845051671a8144884710fc2114af980120f4468a8d831b022be467d4eb9967a2cdc29f8b389d6f288c7444eaf8c4e4f62754c435085e411274fc1991d3b09d40cd4e878dba529a73dc5d1226a39ea736c16b03fa00c2720ce411cd93a0e827842920913a067bb82371eb505160a28eef027e3bd2720c0e31c8139b672080e701be39b250ec111143939fe0728049027a4c0c977428b81ca074c3f087e312fa2544145468d81c61a3270fce1f0d1938d60a18e349c3f039c70f4e7b8b2e1b52739c1750061294e5298c409cd311bc6204e618fd207da72dc237047e3d7a1fac0491cb5001e23992c1000e1eac2f5884507e9396e0238eae9caf038406a8ee89c5303947144929886224a20a2c145028604ec7984e559d464b9c7744e53a52a02ac0468ee494d3013c53449459e963a144a28ff89c9f3dbc724cfef07823fa2721c30d0685390672080dd01ca3a0a720ce6901c23db271cce391c82038406d8e489c8339b406a8ebc9c73037407280d71c9d28463828a109c6b052409e8ef09c57013c07480889c53035c7744e278af640fa346d0171d723b42345c1db03ba0222306c68d0c1a1a2a712c57b2001388e7f48f6f07763fc231bc3c31f25189631286370909246e150891b07860efc7bd4e018286380270fc0d91d79386602a843d0111385e0a98321026d381607c812c9c03051c09d8f349bf704f40a58ef29a4f01346934df7820e04da6f6c6591bd71b9c83f4de782be4b8a6f1c6230c66120a4cac48f25fa472c4ca4dd181c21e3c4be915f0f564b7c25280ac9b7b1ba417586d49b573f3c1178fe89b4f07948644da3863e5012342d1790d09032e023848f0856032a00ac1551129003620584e1001a00544944d9f8532031a6aecd5d08ea11bc74e4d7d8eee42026aed04b08ee3a8a6acc1b50ee93516769848f1ff5350e728848f1d3d34ee11b823b1f5134d67f891ab208134763a382570cce4dbc9cc48a584ae2292625c40709251846335861098871dec99342e78dd20b9a604c53d26112f2e77e9122813703f421b809a977b08fc01b814522a118b6316863709412c4e319862b09412c4624792fd2396104257cc42907aa123c961841110a61ec2573c1e50b96014c22285b32886288c96b4aab82be149a495c2b506ee1b744954381872e0ddc1c04aa1a12a1a0c67b422583d6089254ccf8908ee39b2546c4370a3529a6076808894c7298c72d80e51ca5298e07080dd1df1296602880530655294e2ef8c42948b1b7c2d3407780ee2f2c5fd407780ee2f142578bbc947706dc0cb45f18dee0c4a227c59d086a17c21c6c44f28910e261c4838c945f1b741bd947a945349440e54a21925e2372408c4c91021284637483490e69281615a837706c128062308a9893eb01f41a949d585720d2417f49d393a64342452c6671149274e12282470e69271e37182b52959269e15a8d86934319a43318b1093330f741ff498f849e092c13e497991da0bec15e90d092df03e4949494f806a037c82b4943828210b427485188137050404d493781c24a0a497c37b125d24a696084732365243e07e816691e3164437386d491df196419148ed85720bea475c15b25c5229e06a91611805224e1d28fb2901b238c3b488e3101a44ba436c7010bea21563738734901b238ca3e853f101a19bc33886f510a92036436907711c62032436c86d112641dc4718f9d15f5224e83b88e32236229c589886d91c63e3a434c701104617dc20287330a1e13aa42acae70ada2be2406d441225d0d961cb83648f3f1aa4a53436586f20d92377c241279d19fe327877f2429198696f808d2339033e13080b502da033a2d4c65324290e061e68dab0f3d02de05b86ee85c31c5454b4043870216a417080430cc215142a189c70f0651d2330c2e1101918069d6913a8087151437386610cfe215440686010bfe1e0c2c38043116e1cea42ac07100de23bc3c185ff117e1cec382894706a519fe406803d0bfe19fc2a188ea901b150c517467f8a4614943c18043227609248bf80bd011119862a189c685c30b844f045ad8dfe1cda170c5430c8619842a28039006e19fc36e837d229a16b446a88d3119a2884447880b20b61b9c1709073066e25e440685dd2712243a406c70508da1cd428e877d1422442451d467f8a86250c4e388eb0cfe0de453e85ad144119fe47589c712860aec4d045ab84960d4a2d4c3810b5200ec00480350aae2854476854d13a616b42d58a53134e195c3a788550ec60e1412f904d101a22bc3c181fd0d5e19fc31e4855806a0194406c385017e3a4a2d5c6db11da16b45298a7d129e16ac1cc856114d116ae514926914520ad4405836111a6184c8f245a986ea0de41be85a90a9a28544758a6f134116a62d489d311da253c15d89a68b5316a44738a6f126d16a69e98ea7133111e61cb91fc87030e042d4847915421e0c4f088f10b56172441682ab0d41172615686a08b5723c429285ab140a1e0c51a851d148a131c28785dd1546302492d8677155516ae329878311222a8c6ae4479946a147452284c70a4a)) (q (ReplayFast.packedGroup 6 0x27968d18ce092670d3c04448f1954602f411245b7826a4302191c6f3212509de191839104ed0c8e19185671a8205142db88f105d2324a478c5430a9232ea2dbccdd08b2329227bc5ff265a2a8a22cc53b19950ba629f8c88828b051484182e9028a09bc319862300120f9c23f84590aca465222cc6810f0a38f400483e70d8616442c986bb0d02147c29083db1a6e2c4c4998c12828b0e440a24225844a121222ad30921be300a1edc04f1dbd05162b6814485872c444f284af182d05160a282778ace46520a2c2e90d02051407680d1055e09dc101802908b24e2c23f414585d21a041618145032612042218d91152600441ed42c385d21cac28f826f1d1209d4477822588aa4ec20a2c2e90ace1a04741856f09ee3f240c6818b02de39940b58d9109e213e43128e3908ca0ba4273826f0eae09dc7448eb708aa4e2c37385b711e2533c1618731044a051477f8e5f236e389c0e94e839de61894240844309e213dc0e081991f363a0a779c27505d139960c68480962312d44f247fb8ff60a341498ecc8d9b10ac58842e78d9a0b9c77991349cbf1f743ef91752302397c9848f0b1d65397e72f88b91cc93ce61c590ca9dff3bfc7bd8f391ec23d9416a93c482230afc088440f9172103c3e74f0b8fba1f7c8ba9181222604aa784d181052d3b8607e92649c0b0a9442d4dfb90fa4652163c6d1058d200e331880289b3483426c4d538856354a638c14318e133960708ce484533b0c11440b181be02c26cfc13b1c0918160a18dfa8407181410148fb848223ea6bec6671dc135e604294709aa703846bc497f846e25fa638c0dd27992a0e3748a828d5f18ec35749e598e2129c62446838d0640fa3accd9f1fe11d26624854d192d16f67d48fbb0b7a3fa2174c75905d206542b382ef0e5e1c74398872902fa2a5c3a4862523291d664f281b30eb127964f287590ace3e640df819893cb1cbc174475985d21d640c981610a3e1cc42b381d713ca354a3acc75905d21cbc2b38f988eb3066407a82e902c2147c39881710eb2354e8ca891709020f6c04449e585d21d6639790808eaf3e845778af30a7e2bb2174c39105d2159c6a9432387221e12174c2e90ace465438187571afa1d6419147578eae35f438190830e931d2478443238e923c2a174cd7d0d021204312844324b21c0c17483230e4a0e2c54b42e988864964395872105c20bdc1748f8913ca1c227cdc72523ae0ba454b4d7d9f4e159c8ca87030a3e3e9c6be8f9b0ace0664240891715263f3c9c5802d005e3ada7e7c6e70c0a1cd27d3d0811afb3f3c39585671afa147c8ca8481122e2a4c1edce8904060f6a48bc917143e2a042a18a509afb35f47d34fcf9f3606621edc3db27153f3612e894a9f9313e40e54f9b831a05c47cd90811f3646548dd84810e063a2432f828107b621527e2c1c11c453efe7f88f3b06163fa2711c2591c453eee79d8fb91e253e6e39086810ade3e6a7dac36907613eb629d8cce9f4f1a043908f9a921f024c4874fa19f4214ec2a48b029f432bf42a18b089f3742143c24f99a102354a5dcc57b17713e261c787849edb10e42f64acf873e0e645674e6ba206441c6d94a999cd62a62114ca6504520af417d4203840623ba7b4d1e30d113c360ca891a86473c34191937f005a0ffa7afc4470a4d3d665eb837716813c9e06d80e71da50f7606f80e120010b9e17383dd10ab4e2c89388549de716cc3ff4ecb8eda3f62736c8eb090139ae23a846f1cd50bae175824d2269379e3bc90a0814715840514d3582c2149a3bac0d701ba39421f0c3e109ad028e76580bf1d96379c05181c10dfe1dd4736850f0d021224221852702c23e8c69a4ecb8dfe028c6f381c10eea18842b58ef29cdb06a46f3cef11bce15542c08f271eb21dcc7364e839d960c8c7b44e6d8e963b2c7368725152e02fc7af4e6d8e963b2c29180a3064602fc7b4428b85164bc47368e829ecb3dec79c830d1ec93da6240819d07fe3c34016937e9ebf040c240819d05d21b541ee84d686471b9c32b8323020646e439a4f599bce3bc49d693569e4f3bc405f8de70b0206626f3cde7017e3bc275ecf27200934d612c8d351ede0eec7f44de79de2028c6f38ebd0901379e37f8de709123562196c32d1a293cc632f82829e4f3f1c2e18ffa8d071a0c8214e1f817e0662346c68d1c3d3c461e28f649c9f1cd408182f48ebb0ce43af46e58dca1d7248dc91b1c9d010607880409e1f15ec9784f0d8dd20bbc39a4f0b8dca3c261c78a969dfb52448024ef9854a1aaa77ad08523293bce9a491949de315842b58d7d23293b7e07680408bfb1db4878447d8bfa0222136c6570b6e4f1c136847c923f18a448f4ecba41a2d8a755c481005211647554ec58af64fba754c3b91ed1028e05180bf1d51287636886cf1439053e07f814e9d5f0de45934ea98efa3b7a051c57f014623ac240857f1dbd028e05181a1113306a40cf40a3814622642bf9083017e063452548998efa469c0bf80a30d020e2c15788989cdb0a2c75492f08ba3110c9c140a38efa17440c680a293cb110c1ee8004814727942e887210e2a45fc240817f0cbe1d2c0518681234e0abc08684430a4e01bc75b8e89005e3abc73683fe9bef05546fb49e58ba21ddc0b891948ba317443bb856b1aa523ee0f289e48ba33b1476f868102fe197c47d838b0e56) (q (ReplayFast.packedGroup 6 0x42441cb86b1186d1aae1cc888f21ae095c1529399288e12343554f89840a533a5efc6db0db22f7a7c0c8b527113bde37e821507363bdca574f7f9c0a32427bdc67d27093de636387369eef1a6c39d4f7195de30748b18c5a8c6f131c31b45f98cea17e41f74f6b898e44f2173c6db05cd3d9e7388dec9ecb1c0437392008c6f1b8c31b4f6186720acc1cd90069ebb1bf415b918c86c70e641b1912e982f41bc60b4f5b8db652324e9c939204507ae0f589d28c4f189c31786989e6b1af436287349e6752eca2746838d063fc277fc0d50d593bee3028e011df53bce118823b1f8d38c63ba80d51d81116604980db1c62243c25292bc85d3116417445338a6614e2174c2e919493b7e5df854b17c905a63ea81689d7f023c0498e509d6f189c317869c9d53399451c8e650a8e27ba741c5f710493a063828a8c9ccb15242a589ca8e4f1c9c38d86d49c6b38d41f74e5f8c5218c434e4e5b81f64c3c91a43b387663df47548f709c7f4bfc7f783b71fe138c606a8db7921e484c808430b861627723b2c4cb08a21d9266bcdb71f19305e1d28c3898271c7c38986d495cb1b7436d8b4a865f1c141974a8d8dd247e213cc2791191269e66b945d195123c662f88f115e525fe17d91f10da6280429c48f198fe2e4c1d38ca081eb02ec07a474993aa4652019c03313aa00cc35d86230ec2465443e80328d6b198c847852e8c6f0ad41bb8ae4894f1d1c4d3428782e214e2019c65d182e29bc35a8033050e305a161c6db294d0a1e3c28569094e304c7c194532062052c816843701ca0a1c47f87e122e60b0c8168077206250bc1cc86f5220223743c88a8d0db61534a538c44894f32bc5fe8ce119ba31bc1cc8a0d11c2178c44784a72062408c0e394531e86311c2748288894f31bc66e9453188e44dc253863685870b0c66f46b580661e1471c4033982e29bc019461583fa00f21acd0b3151100ce0198c1706b22ff4a29897e86b323c41ac8033182e514c3a4435986b223c41cc8c170ad200cca2986150d6a44bc47088dd0f2224bc2358e310a9a2ce499d8c409c6330745778c5b04ae25aa478cc170ad200cc6578ce1073231bca3188dd20da23841ac8c1728a6311c2268b0911e2512499d8cd486b300cc60b83591827514c6094359982e15a40199411195e2ff46708c6f0dea1d1c1cc866f28c64cec47088df28a633546238c950b121b7c2268649098e0d644514c1386f225fe5ee854d178924ce1a889328d1f1af43628732889f2a8c39943f5a426243a18dc3b1039500ce60b8a6f0065047612e8030806700cc08e8c1285d708f482b411d8af215ec81540a5a08215e47c340339c72305c0b8819d016a066c71885690ca61a043a680a50d261a5c138809f119200f42308531271a0bac0e583b1060a1c149f982c50daa1c8c18d8033010a048c07b83f50aee3a047998f77023a3d6a1fac3f51e6a3e4475f8f791eba3e2c7ca813f01b6396c01c844e80671c14182841d0556208c09c803303be25fc2bb8f770d1e3d6a4bfcf791eba1a3e168897e863715e42bd83c120250bae52386e906350296175862f0d1e029429c84d52372479a175c6530e9a23241f7853122961c4c38f85ff05d61b5218dc14f063611b21d9ce3f076a0ecc7b34e3f9ee60efc7b54e39a99a3e5c2bb8f929c63514c60b4d378e9a4482669cfa31be5220622888812889319e38288be982f15cc826919498273e042bb8f7e955324ac5a14a5197da150c5ee4a1d943a15242a58c22943b314c2a38ca493cb002423b846f1a15275600483e716c523c6a038b5c90d72fec1cc8cde8fff110c240461b801210d42148e3089ef287c53883ed13b502f627b9083017916de66983ed188913de2b3851f017a496427c8917003246546f18aa9032a287205ec567072202f20a2c21f006102f605e81450a42147c2db4145828a13dc64983911976150c66e44f7872213da2dec679297d13de28f8521017a13dc2b385b7922e0aae15582ad011113de1c8814509ee329429f8567191113de2b3814508b102f62b780bc89cb0e2c5a344a9875e16da22cc54908b10b9e36e8b44859f17fc3ff40bd870a02f213bc7430de638fc8a040bd872209dc05e8567059e0dd41738bdd192a16d4191c78d15dd0b9e8ca825905ce316429f8c5e85cf0b9c29f8bdb0732342446e892f07162d0a173c66f17ca322c3b588dd20da0e2c5f28b4925762bca167cc97191a14fc65440bd8ace09dc05e82cf232a0964637854318cd0b3e8ca82590a761524634425989521cac60940bd93ca09dc12c91950a42147c1ba865105ce29445f682cf064602f465c4323997a191c3c68afc85cf1944290851f122e150c5fe8399059e0b9c05ec20301790b9e5fe84c919aa1b7c173931119b10b9e1ba86f30c360ad41c58b5c859f19442ff88f084b3465413b85210a3e194412c85ff0406245c05ec089017a45fc34e425984ee19444f2850f04b21cac397853b0a922fd41cc8d0911be2374435906d0d3a45ac33a83e7198a1b7c5fa870306ea3e8416792bb0f661acc1588b55174213948bd81131e722752167cbf519920c8c58142598d4218243988651059e1b0429087030a3e139c34f862f08fe259427b8f9b23ae075c05e80f509f20724197825905ce16f2609c651282527964f285491f59300e1cb94549623194405e84890d3d) (ReplayFast.packedGroup 6 0x1a7400483e716c606c49a4817d065b28741968c92850706c400680bd0c56188c223872b0d3e473429341b1801a15fc311862b05061a7400483e716c606c40c589af269205f40ca89e5184630ec6294283801a1cc414141b1801a15fc2b083830d861aec39a8371036206346f841b181663624004862b0c461a7c006838302fa0f9c5b1819907a21b0c35d873506e206c429185750012165c2ca8385016a2a9c05d8031038e1cf407b8179265e34c21e8c0090b2228cc4f383ed15150e0e31586230d3e00342919256817b147405e432d801216442db42838e5648ca0dcccc703710036196800d00120f9c2c886230506062c5b19249124613dc6fd437180120f9c36186cf0d92164435d824b05da39ea1b4cdd907863842196c00d00120f9c5b1924905060cb44f289f718390cb6004859109ee21f4311818d12464652141c9af00120f9c5b1800d0d763bd20d8cb831aa104ce004859113a2284c1f68a40825f0bbca19400f80120f9c6c18cfb153236046a98d14801b003435d86c3001e1cdc3c18ac124860062006c6bb0d86003c39b8ac10f06490c00686350da2188c09782fb049a27246c68282825f003c560925f036218d400686bb0d861cdc3c191cd02660da42ba86230b26165c5238123150a03dc58b85a5254611040dc83d1025e0cb45da81d30fba45d41b8912d045a36920d8c00d0335003e006800f24e606c458543719b7644b46e0432d9a9208b46a541b1801a003c1b485750b26165c2c3872d03620d2408f922d1106346c68b832d0ab6053a196ca85090e0f420d8d273148e18d431181b1198e09fa0d8c487150a0cb2097cd6f045a35c204ecda9045a3712007c00d034233f41b485750b26165c097800f013a2a140d8929d245a0cb668d868c836304bc46c8783001a2ffc065c24f21d1003e09788d90efa1e0c004800d06d215d431a86d106e2003c0d88bff0196361469292711abd032e67e8b83049e164c2cb923124ea346c68b80ca83634a74196412f8e5a161a065c00900761e6c97887e91a4a35c49478d6e801f00247048d2f24e2359a006c00d031600343b38ac102660e0c2c383690aea032c2d284410716291c5428dcd24c62a744f2812f001e35c41188d74801f00240e987df0fc246048b98f2b001d04be004803b20ae0fac43d800f801e3432065c767158253b42c3800d07061d9c5608b0f0f0647342ba80cb025e03fc2ad8136825f06c4720813300120da401d8ef313ca1e6c82b812f230221ec0078d85052e34323b3c00d0b0e0da42ba85930b2e1cb493982ef148e4df42438a85022e1a3677983d0890f33a46a343d1801200ec97890571b0a21ec0074383832a0032099cdc918aa3612006c133001a161c3c18ac11ba62abc5608df10716497a099c5870f06003456092430efa15d413a818d02660f421b4c009086210cc71b432d865a02ca099c5910b2e16540658f39016a2a9c099803081971b0c36885c0801f136c8d0400d99fa00241f385870efa02cc2ba872d24fe032c0cc8a63001e0da405980091f6a05e4006436987062ab4038806f06a5003e00483e713ca058c319862308fe0dd4182929d06d2003c0298018801b38746988e1b001a3412007c00907ce49fc08b8d01001e012c84683eb19f22efa1b4c6c30da22ab41b4876687a302cc1c2832d876205e46b440cb84f609d40658053090e2a9a065c58704ea1cb46d6800907ce15d493f8cfd0b2616542ad855f084a4944683832d0d1a002401d83e7051636046c183d101963452007c00907ce49fc08b800f1a0133f6946929894c700245c18a631b0a360c0068cfa801f012c004803b0f361e748c087f7042e26440078da1258233f2680c0091a0237046df800d1a510cb6004803b0d1a0cb468b928d25e135a60048e1d1a6249c46b44d4d849a53620d8cd4d036137260a6814b1ae906c60d88dc89a8f36140a08d469de7012c0248d4a9b1b374c1574d4d846a08bc6c64a8f83f6099c5474bcf81b6180a18dd25106352b865708d75027e351a570c13d02923532567cacf15c20e5c5e74603891e180a284c509029d36ae7798daa8e9f1d3c12f86950c793bbe34982689daf40c42bb902c9d9f19449f0428d851a3b3a700c2331a4d35ce0e38e22904b2094800432d865a35ca3fdc7fb1fe23f1c14c8ed2904b3fec7698ff9132a3d2a149c5cd10490a361468292851f3f447f5828f1dad18163028e011df605047774f03806e00e47814ec98bea37aa244c3f709113ac602480471d6117ee1ce86f72322482223ec5fb08f90a4e1498ec882f30e640bc4fc98afa026a7e1c3ad01213b3e7e18ece93eb01fc4fa40758cbe01d27ddcc631f253ebe15293929def0acc19c8ef69af71be46bd4fada0da2812631cfad181e12d46314fad895e3eba7d3c3a52636515239fc4a52979180e215873e87f31b9c30183f88d6b132c35a470fa20e2832210c0651919105e0178420828b1c3c9fc92cf082e05127d0c65109093e6e37a839928c618dc46e42778b1609da7c5c4511f153e66a33939884a3523c12893aa9f2f426c8c949338dd224ca20ac67d082a17ec99c4ef984ae0e5c77c493392661cda7cac153239d05e61cf81789f2320b43994f8d898e17827c5d487292a0d8a78bc2991e2d17863a382b50dc617827b3c829180525ae4b58828986f17d47b38e7c8d63)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c5e0837915ba1c14373892310660a94618894718862cd461a835f0de60464617483392460de41cb8833066e0d243af8b3492470de42ee85ff18624c74459879fa0da1e443cf8c0290671b9c12b846d106630d43c68643128e30c4491893b1669248e338882922a6435c472911b0536367461748339886028c618410f97820de456e8257139e27345bc82b7228a20a48a9909121ae223c4728833124630b48918c35188630c415286670c8611e47028faf1df24c74344833d0292035c087492396f22b749ac8bc091ff15c46078add0ad630a447f809119fe310c1d68b79185a2f049ac8c3307d2095c2c48375228a20a42f98647072230ca47fc5710ac230ac56e8c3118c6028c15290532002462c07985791f7523663bb8f9e91331ddc4154883a10e30cc2a48c1882630ae44638a1102623d7a307c40d0b161d1c2658451117a4b5490288571e2e183a43ec58b0df23dac462487b86521422375c2bd0dd505e68db81788ecf29944bc47098dea4424265898a82f305e4384411d84c204723b0d0eb1af516a63c185a88eb741a43778f2c8e9f1bbc198474986fa3aba393c6530d311c26566839515b106c60d894148dd707ec17d46d5937e238232cc6e70bea196473b46d1867a08cc2f846cf87320ddc4e346c996060a9466546c398ee0a94574400980122a3a35dc0091ddd1ae6004874e8d3f00247ca469d80121c9a346c0091b7919860048e808c7b0024609426b801209aa31ac0091a6d18ce0048a8c8c57002490f426d801209b2134c00904d1188e0048e4e8c3700248e745b980122b9a2dbc009152d0b8600482e08603002418045a58012510a2cbc0090e11125600484948b2b00243754593801242fa2c8c009276d14760048d788a17002485544f7801244a204fc009013d121e0049324821b002408642f380120bca17ac00905e9100600492f887a30024285438380121ae21b8c00923b1040e004810286d3002431e432d80121b5218cc70312650bfe1ea841285fb18a43188698855300dc15442c7a6ba334a148c6bf1ef1094603f8250851719c47d3409d86320272141c0a91c6109e606a866083eb0de483341b9855a2c4201fc13f007d006633380188363194c163417d863216e208bc0471ba1001e2188006822b00d408a40cb829623fa04ec2431cb100fe1188e4280330e5c86d400d88de130a004c6230012248c004800d003202740658183007d032e44c800c813b00340c2803f935e1d22004c009017a00fc039800d001f076455540098d7600241f3800f007e188c5b181b1013a1d82007c00f0b060032007c03f0c464d2400789d50361003e0068575007e0154027800f031e045a007c00907ce2d8c01f800f139611bc71e409d801a00fc0c88193001e27944e5403fa10600241f38b6310fa465400cc1d90019003e4fb8008801b006401f86d1001e06e417d8271001a027439580cb00a605f402a861b001200ec0228051150a2b843cd897d0fc24604027840115f20a444f28f2b13b615ec68541b9801e006401f800d013a1cac065805302fa015430d8009007601140288a8515c21e6c3df9433250a015402980510da216442c982fd05fe34ac49a895d12be34f45b38def1c1a25bc69f40cb801e188c491887d01961d220bec17d047e08cc6d7417d9bde08c46e140cb801a15fc04ec03f0032003c36886230d761d6c04e80cb05f609c4200817d036300242c88ea909ed05f60078019007e1b4406582fb04e2027402a804f0aea045e00483e71c7a38cc6888d5d1aa63482065c09d001a007c9bf8019250e00fc006809d009e2c4c007800907ce34ac4a080cb12ae045c5b1893c822f129471e40cb813a00340278b131282164c4af80550a3a450c4a6409d801e027400483e716c6188c35d875b1bf5027600c86c30d7600fc39a800d088e336c29282aa807f00343978731007e032c006872f001e188c35d875b0c5600fc00483e716c6027493980190c662c2c0c482792329032e6c4862b0c461a647238e3d0af629d201fc00d0e621cbc00483e7013a49cc01d85930b2e16542ba851d22ca341c0658349245a053c08b8d89150a00fc14540cb801a148c04e81610e5e006400786c30d764dfca1981010082067204ec00f00321b4404e90a1016709c40d0409d8032003c9438b0b001a1cc4397862b0c461a640658019801a0064007872f162d006600783691b11003e00483e700320a0c00c800f210606c2007c00d0afe003a01fc13d1ab5003e0078623269206c400c400f803200340c5815b0d861aec0be852307b618d413a8633014e07d431182a10b260dd4315800f0e6a1a6419b8561007e02cc1c989a11b69003e2c98595001a02f48b2832d0032056c36186bb02fa148c1ed82750aea003c0c586350c66029c0fa8a85037209bc3988ae11b9a32cc04e432d801210a42188e2e813b002401d809d25e100660be800907ce006413a8de28033003405e80192986420c6fd4019803215fc00641339396150c4eb4019801a02f400c94c30c464d246fd4019803200340be82750a4a1b0c35d852307b6164c2ca80bd22ca2c4c0048593055604cc4f289cb138a278c271840d1a7100660be82750332364400c4283832a378a0d8c18b149505f6141800d02fa188c315869d00120f9c5b181b1017a420c3c280a3065905f6311862b0506) (ReplayFast.packedGroup 6 0x51bc45e8ffa800f1224789800707ba1a2a003c5750b3e160480184891e2640047a580071ff621bc0c78e85011e02b43d59173128521be23a868a800f15d42cf858120061224789800710de3fe4800843d07b2400c21b8f4b0aea156c97292ad083a1194769848b22b121be800843710ea3d2a003d001086e05047a584e709d23fec0c78e8507ba023c23a80ad0f4e1ec48af8867117a12f42618ff90916136c494800707a64d4c802468b831e3a12244c86f0911145e0c98fee8913167c7a5813b01fa40042ba811b0f7a1f0c8af87ad0b02400c21b851709ce13a47fd88bd1ff211bc49b8e8501de06cc793868b091122f69548e711da63c9c98048a3a5ca3fe22cfc59f10e7060c789459fa00206947698873027603e42cf487383063c4c437c4df0b02400a2cfc59f106f3eac985459f830a3a12074c0e90b0d14b60ca8e3e81d33dbc09e900117721f743ef917523021efc0748f4b037e3b4c9858e85031206347898fef01f2002c9489293059a0b5c1828fe91f5205842d540e99ede04f480080e50aea058c2f991a5126a3a14296852b0b3e03a4769459f81ca313c8d286fd09ce03f409e8bb90fbe210c3ee87d522be143c6ed8dd725fa024c3cc90111ff613ac0b2867304ae122c21f8e71083a21cc43782b71ff20f4c45188bd08de10c42cf83f081d3049402780e903923fc47df83111f8e091441b49359ede04f48008bb90fba1f542ba8f4b01ca17cc74287e30092243c9998ed3009e03a43579057045620da43ac4db10e922660dd8f3a905b06fc76947c9a3ea3ea2357c437085610c48018ffb1ff2127427a8e708d1701bc04180850d15122609d80f912da046c11587c71c3221fc8d08ff88593395c72a8e571ca505d61c2817502de471a0fec2d3278907760ba825f070a22bc0fe80bf03ba4e3c958848083bb18040ee838504be22bc78e8b2c82eb05d40b9c2c902e638b20bac0bf070a097c83e86af21fe22bc59682490cbe05d471686c705821f2434982ce82eb02fc1c2825f20fa1abc87f817302ea122401847c98d5e3e8c157812301e648840cb83f71ce5060612f81808ecf01cc99545c98c9a17fc4d886e70c021e0c45f82cf274e1f2401185c910591a9652b8a5d1432522c88d46a39472299c2a089ee8cb724b448c85451209180605f86010bfe1e0ca2f46018f06180230cc0e527dd183e05e8c048be711d497b406180c2074a2eac09301f21f743ef915f22ea1f543df92a51172059400591390dfa3e321abc3571759045e046804701ba00d408b92f08b8f0c4468792c88b6b19b410a85c68b4f3b341868eb2889b090c3b34323918e28446a68f2c85f70e5c7658c0285cf0bec5ee82e727c6325a173c44d192a0c8c17382fb17ba2d1457786710b6a097c9b98b8d06fa1bdc351444d85f62f740b7861886470bec9af8bdc85f70bec5c685a7192e1bdc15b8323192611345a285b52436238486b888f15de424c00c938906f2082410a85dd192a324432d8f7b1ee1169e2268b45113232541bc82fb0646324c50d8aef0baa276464742fb8646324c2268b4505720bec2ee85a7075e0d249f990fd0145169e17d85dd089a2d141918a1122921e1217dc44d168a0ae41a482fb075e15c49fe81310eee32542b585f319050bee17d844d07162d1217dcc97089a2d141a4832319260bec1528aee85f711345a282b905f607bc1918c93073216d46d98e6b116a1a9444385a71b2e323a191c323192e1dec307492394223cbc463860723c1183e30783790646325c33b85b50e1615ac5c68c83188615c46478c5b15de1624228867312690c8e30785b506f20c8a307c44d168a373c64a45a38df2183a226c44d0b46420464a45a38b6a479446682b506ee2572226c5b5089a325c4918c950b462bba491c77f089a325c1cc8c93124628148a988e528f9113622682b50b6a32541bd91e5119a25768488c0315dd11361bb82b50e8e16d43bb85711a822bbc62d8c1d180619cc12b844d10524ee44518c910b1219fc33d8c8f19261c2c2ea46a78e0616422f9cc5b0b6a2bbc1b2c37904ae0d9435386a90be63d9a2eacaef171a17547bf46558ada156c4ae85670ade19544b789791926150c4d0d08719b925e64bc8c8f0a86262e8438cd492f3421c4bc435d86ba14ba4bcc39928fa23743c8897913160de4a53498b873251f4320858911c231bc4df8b0892f31b6436f8c9492df15bc2ad85670ada257432a8cbb19720e64a3e88dd0f22421c65e83790db2529a32ac6e712de32ec1cc947d11ba1e4432a8b4f125e421465e46559976320c161865519790b0e1bc82c292df25bc32a8979150229f48ca49798a86151450f8a7d183925be373835512de31b44358b5b210a33745108d0892df25bc9ed835528220e6415a828b28fa23744978b0892df25bc5ae8543168925be7808b450a822ce230fd1530c3d2576843856f0ab6159c0f98ce092af421c67049358e8e439a499c645275d248e12b8aee9067035c0728496828b4fe402a8144821f043c61988330f02043c8408c3291071584419410f91061d4408748839066158461a935f11062cd247fc1bb2181220e1c286dd06fa29cc1b68add07262de48728671224630c495b88df0ca60a8440593e7269920ce4418c2a821f2f0456e89cd18660de40878c2d0c8e1e3461a89d911fe1dec618410f9866)) (q (ReplayFast.packedGroup 6 0x3ea4865886d2139053618680d48027004c7e382171fd20c24186814c842f020c7b780931312004c7e382171f521edc3fa822d03c2086437d8223060a1fac12382cd1fa9091e0ac807f06a5088e3da87d70f6e1f040418f6f1bb6375c789814301f64b3491a92b502ca059c264837728ee0e549ce421781063dbc4c487b50fae1edc3e0809303de085c789814301f64b3491a816506ee0ad43718339072a0f2440482d8842f020c7b7821705e20bdc7244217860a291c79d830d1fd2061e0ac85aa80273f1c0418f6f13121edc3fa87cd13223ea406a8f3b048e061c00980fb042e3c4c1118daa848f020c7b789890f6e1f3406a8f3b0fea26447d4814302923c4c7f4822385e2291a0c3c0831ede26243da87d701261edc3fa8fc713223ea40b387cd01aa3cec3e0818707261e647118e3f05da291c78981fd8a764b320efc8f72005061e0418f6f13121edc3e680d5029b3cec0e38ff081ab04f481a4083835e3cec0d481b3036a3d2c7698ff10126020c7e3831101aa1edc3da87cd0fae4a44789835703223fba06ac1b303523d2c0da8ff101063f1c7698299030e4a92041c05303663b4c0d48f4b00fe05348018083044616fc06a8443087e091a041c14d2006014c04184e7035e3cec0d48f4b01fa06cc76981b5009201fc01781df04c607947d4803903fa087c8b28ffb1526024c22190011ff24bf41ea8d8a83fb06d47f8807f03fa089a123cffb20023fe41ea86cc829b06a47a581af1e7603f40da8ff100fe05040a687cf061604a47f4830521a23b0c13181fda2aa05e20a6c08309ce06bc79d84e91ff60534802814103523d2c07e81b503663b4c03f80070f7207f48008f27255e3ea40f28a65060a52a409487cb04831f5c2b98529121d07f6769848b2022061e7939000829b110414985cd082d020e0d48f4b035e3cec07e8083200601e43e59001013606cc76987cf0f72024c79380c9094a128a06ac07f1525020e0d481b3029a01fc04180551525020e0d990011e4e06bc79d81a91e9603f40da8ff11da6001c6ee8ffb104a020c21580d5081e1f3c789830b099e3fa20a6c443087e209206ac7b90d6d01fe06a81af00fd035628b80d503823d2a03fcf3b01aa3d2c03f8337034e060c0c38fbf1e2607f47f740d5849601fc0038253029a03547b781af1e7609040c784f51cd903560a6807f066e001c0e680d48483001c78991a709ce02f42618fb8829b01fc19b814d1e7606bc6b9414d80fe400c1298465066e13cc7b7814d23021efc14b8e851fe63c34789414d80fe094c23284f31ede03f4024814d04561f2c18589dd1fe20c340e48fc71da6091c12080d7200a3ea421d80390f3513ce07e84a30f96175a251d1810f7e13cc7429309094513ce0c78ff31e25094e03f82531ede05241258337045640040728bb90fc616ec08493031145094e12984a383663b4a129c07f035e3cec09f84f3066e08ac1298e85036a3fc47df830b1dfe1f2c3e791811ac64c24251900084a706bc79d83370326063c7f78f1305a64f140da8fbe849701fc7fd824b1ede094c7a581af1e7603f434587cf0f7206cc76986b7a5fa4002345c1af1e76175e18581b51fe1092e125868b2102175a345c07f0292094c7a58ffb009a08ac29490011c4a10ac0728bb925e21f743ea93328baf001c8ca42538352094a28bc07f066e388a125c24b035e01fc19b8d7284973fec125807f066e3dbc1298f4b0a2e173e76985bb8392388a28bcf3b01ae145c7128c4e8a2f3cec00384e709d2469c801425380fe0cdc7e2424b849606a47a5424b83663b4c79d846500fe03f404981b51fe20c2c3e591810fae4c241ab85171d0903568d38087817a246a041c1b31a8901fe115808300fe021c7f48a170496094c06a8f6f0b3e173c3458ebd200203947d480391f8e012c0038ddd1c4a4bc409e814b02863cec8018f1301fe133c35b8efd22d616ec2eb8cd08d17400407282530b3e092c7d4803900fe021c0418a171f8e012c11580071bba3894978813d0296050c79d90031e2603fc26786b71ff23bf42dd8e688b9f3fa4129859f04963ea401c807f010e020c50b8fc7009603547b7900101ca08ac2e7800725e215f480184f51a69173e03f8071010e04f40a581431e76400c78980ff0e7a173a2e3c1891e95167e8028439200113f69458e8481ab01fc0438083142e3f1c06a81a5030a069c76987591d09035603f80870106285c7e38f4b09fa06440c98f131d0a023c0d78f3b036606d47698ff101aa171a27ec1af1e76092c7d4807f010e020c50b8fc71fde13f45af8f1289fb063c4c744f3835e3cec07e80f910e63d2a261c2d31fdd03a605e8aaa800f001c79d80e90986400c0a38f1301fe05347f4814b1ede46e40c7819104f9130e07480071e7637740ec8f6f0292050c7f48f1301fe130c07481d91ede05247f480071e76050c78980ff1b46291c1778e3e898713f4244c4f305e903a60038f3b01d206ec7a540e983b23dbc0749003000e3cec2ba900101ca2ee427c87dd0fbe1f8c8af884310ca122424581c7038a3fc47698d45254a4b6c7388299005e0f4c7fc8fc708de26e421883f10526130c2f59004891307647b7900117721f748af80e5000e3cec80883dd838a3b4a074c1d90a1e161a003c00701d102b62878f1301f203948ff87dd189e431c8af84e709d2) (ReplayFast.packedGroup 6 0x3bac7668231027e04244a890571d8216044c284b1097612dc4bb898d0b7a25d20b3cee900aa3b9c0288053066e0cac7598ecd046204fc382803f0662207415c88e712a206d476040b180a63b340288eb300da01c42d381671d5a50cc16692ab0fd61eac058817d855e001a0b3c2d502cb3ef46cf414d84620c346bf410589c202b63988eea810f126c73840838096371a03fd155084501862559056802f1f4c8ba887f0fba018428c4007a00202b403f9181010e400c00b8f3b000e3b4c0418f6f020a3d2c4a28fc909ce13a49548ffa820b001c41640ad810e400c0418f6f200215f40038ed3010e400c00b8f3b039206fc7a580831ede14b405640c98916494203fc0171e76020c7b787cb00fe032445c8ee10b8e3c4a064c0171e7601fc0439003000e3b4c2748ffb093a494203fc07f0106001c2e7407f81063dbc74280dd0f961f7c00b8f3b027a001c769807f03a606fc0e48f4b1fe238fc06a808f060a0e546b080c8810f020c7b78e25010d03265d682230fb1021e80080171e76020c7b780e5027a01240038ed300fe06fc0e486af1e963fc48ff83bb234a1f8c7f4830506221cc47e3900504421f2200bc3dd000f001c7a581c1000e3d2c44c80071e96020c7b7813d1c7e0634742900100274c2c8628bb8800f021c37481cb1e7603f40418f6f027a058c0be81670026024c06b804700fe001c08287d90fb61f5c3e687b90fbe3b8406a80c903a6139c182814d1fd2056417882ef1f5200e400b8fc720b2089c10c83b11cce149a0a6c48b060a139c041807f066e0c3448d8fc705ee43447d4802f0666109c2038252820b021c166808303963cec07e8f6f027a05f41c981670126035c023890f02ca14a41aa810503a6053483290110d5a139c37e84cb0f6e0c1415b87eb07621dcc0ef8fe912360f0419e82f704963ea20efc6e91bba040c166807f05e20b947d481fd065905360418f6f03963cec09e80d7020a074c00980fd0126059412b8355121e14a404386e9059a05f41c981671bba122c339814d1fd20bc417282ef1f523fbc1ad81df060a0ec43b9856f02060cb41058ee10dfa20544e1859f0a2a1cc4801420b80fe1f443f781fd9faa3f1c1f0822683bf0bc47d482e50dd20b3479d816301063dbc03f80d50fa21f2c3f791811faa4a247e38e85063a0c6c86882270ade00ac1f090a4829b004c3398087059a072c79d80fd010605f41c981671ede0cdc1e0891b05ee34ec40c8257061a17f48a241058026072c79d80fd0126059412b808701063dbc09e817d0726059c06b80470fba1f8c8af917501923b8406a8673056e07f437e86731fd22054178801700723ea2043c01303be19cc00380831ede05f40e58f3b010e041407e813d0726059c04980d700fe39747f4814d121e059448d81fd0f9645d48c087dd03a606546048e84829b020c7b7813d00fe1f643ed87d70f9a1f7c770814d03a63f1c8688a6500563ea49bf83330a2a400a0fec0d5056e05341e090f10eda51520efc00701063dbc0be81cb1e76021c08280fd027a0e4c0b380130126035c023906520221ab46db84cb0f6e1ed48af86fd0f9a1f5c3ee816503a6091c3ae82b71fd205341e0833d1f8e092c5328fa8820b04f406b8305075e035435687cb09160902043c08303963cec07e8f6f027a05f41c981670026024c06b84e70ade3b84627906528b21f2c3eb816506aa0ec40ef810508a219cc0418f6f1bba082c0fe8401010d082e42b885d20da203429d92bb1695077e04181cb1e763dbc2738ee101ae45d43ee816726fe077a0fed003083e15f4a1d41cb838e05f60b3801302c603040418ddd1fe2072c14c8fc71c4621ec07f817c82cf004c0498f1301f6059c79d81fd0f7a1f540b281c7295507f60418f6f1e26050c91a82cd02ce3cec00981c7010601fc7f88e230532054c7e3832106a5059e78980fb01063dbc0a1803702c6004c04980d7008e03046eb812503960e4c0b387dd0fbe1f8c8af91750faa1efc0648ee101aa059433986fd0baa0adc00b8257133620520b3cf1301f6020c7b781430126035c0e982230f6e1f64064816502ce082c3e587bf03f9082e00982570ce6058c0608083024a072c1c980fb1ede050c01b809301ae011c77080d50dfa0adc3ae83730f86005c87888150ffa0f04927401789ce122c105821120ae005c213840707a6094e20e8ffa8447020c7b78f130286001c3e087cd259a48d477080d50a220b3419c84e7060a400c7f4821782c21a6c293401382c6020c7b780c11bb6375c4c487b70f6a1f043e687d70026082410b8f3b039604f477080d507261bf41118f13259a48d4408890e8447088c7f480831ede26243da918107823fbc1298d3b1f52085c79d87b70f9a03541838ee10dfa058c06081cb072603f409e87d70126035c0238799121e059419c84cb0495094e13d84fc8497139c3f580070072096c4be83610a2a209c801887111d613ac2148ff88447020c7b789890f6e1f3410b8f3b01aa0c1409e915f01ae011c123879905e23ea401c82190e6240142cf82390f1d08660418f6f200615f48004217838e085c00980831c4621ec07f8ddd02fb05f470b8501144a0cb210bc01301063dbc4c487b70f823c4c0a19235059a085c711815325c1085e0418f6f13123c4c0a187b70f8248d4166801300fe0c9c1818fe9256a))) (q (q (ReplayFast.packedGroup 6 0xa268a088dd0f224534037806d00e201cc2ee85df05120c5c2a98303128e0c6a181c9530a8a413449e42898bbe17748a088dd0f22453414483090aa20c744a383030a8a254a18ec06f00da01c4039831b944e150c52a4317a29a25044a389fc861345344a6894714810a262ef85dd228223743c8914d11c2178c0118073081a0a24181894707fe3a844ef4303927a25242a18ea712a501963be806485831e0c160877d0f020c0c18489ff1536154c52e854314590c2602a80530e02176c2ec867d0bba280c505890d073e4c74883947c860701540298a0f153e19f478342c185821e0454d830314590b062bf870700aa014c3c087830e02176c2ec86210c6218bc2ee85f50e5a01940368071055e0b04184831711fa24844d989011d120e14493865a862f0e7c68488e111ba2f1c4478791263a263454589b326ce11ac4da81ef06ea4d32184caa51522264c1ce892d0c821bdc1528e6a85830154029805114b20cc41c986d305720b04684850d11c22374447906d0f220c244de892d257625a2184c307148626d44958960860f4c748a688f88607150c2ab8a5c85df0b9c2a689da85a3150c51942cf90462a6a032c065147d0b2602a80530cea4cf20bec68100da01c4152817c852f1994a2642938dfe1ddc7b142838cae37aa13ac19d287a0682131c69506d1096e26b832c84a74e8475d425186f211e41e486a90b4220d2125c251055d091e37487790659090632f836904c23f32111c6fb054a1b5c2da90f30c263e02108cf99257507f60c585572821062e0ef81fd1d4e0ddc0c58b3c8417072c5b641fd83be155ca088ea7179a151c5f241df8aae50442a4874883972cc4858419596622db20c5c5471691059e5928b3c82cb16c4196414d965e2af45908b4d16821e5c5b2412f84ae168a096c64d059d041641488e1206d03a611d823f0d0d038ea4d83c68163150c17340af8b66259434640ad81fe04dc98384888043008476d80ad01623b540378071015e0c1468f40af80423b6c0288eb303223ab4039911909be3bac2c080e8815b008476d80b11daa3b0405780ad025e3ab2057c77501c609d400340ad80a23acc07c8037027a02bc1829119278a04a416680ad0f9d02be01b80b11daa015477380531d9a0144759806f00e20d4c166800b1f721f0c2748e011dd61cc47764021820a0de408280af025a3b04010818526ba02fc4ce854d134904160968ec10042063c75680511d6602bc41580531d9a008c0398b5f1d8e081405f8a9107fa27bc77283ed147102be0968ec1004206140c78ead06ea02c476a80531d9a0144759806f16be3b1c3d49081015e041446189bc820b3f0471683170b5502be0109081017e0df44b4893d0a9a2522010c021286639440968ec100420414772847703063ad475f80b11daa014c76682cd05e202bc7634105825a3b0401081831d6a3afc72880b11daa014c766802300e6041416682f11d8e0fec23280ae820b50cc010c37501623b5402a8ee700a63b340288eb300de00847568b5f1d8e04140a687a9266e426477685c30b564ecc4af837d15350536011807307fe3ab40288eb300a63b345af8ec701623b5417183751e45041608282cd029904160288eb300a63b345af8ec7020a1ea20a6c0511d66394400587c30f5a0b22082cee500a23acc09d80f901623b5402a8ee70b320414342811a825b015477380511d6604f4096814d1d8e1ea42cc81651ca21dd4a198ead02ce3b941ea818b236211cc774418b80aa3b9c772842900a23acc0588ed5237a04160828dec82cf015477380531d9a04242d98eed046610bc1f584650ecd05960a68ec704e20f0c003414d829a3ab40969432829b014c766805116be3aca096c0531d9a0144759812d1d5a05343ba80e3000e09c45af8ec6829b0b340288eb3025a3ab400587c30f5a1efc01b813d00aa3b9c0298ecd004604247008eed029a3b1c0b2879b224e014c766822f000e09c41648e5082cb015477380230852072a0a6c2cd00a23acc0968ead00161f0c3f680531faa3b32096ce2900a63b340588ed505e23b1c116803900a23acc09e80551dce0424774842b1e1d02b60288eb3027602c476a80551dce014c76680211c023bb40568731045a3bac76384e1042102b60298ecd00aa3b9c0288eb30276380477680b11daa042482b842d015902c602980511d66169c0b381df0162059475640b1832a394401a816700aa3b9c0118073025a3b04141814d085e10a47768ee507f6449c97484651d8e166401e80b0829b059c02980511d9a3acc09f814d01fa0f0475a818b1db504b60b3805300a2169c759813f0322060c76d8eb51d7e03f409687cb0fae0d5c0da8edc832b063c0ca81fd1d81077e0ef8ec7041609ec1388edb04330efc003420b859a00840ef8ec702ce014c02885a71d9a08c4759813f00aa3b9c0848e51006a082c7568d9f05a61f3c76d826f000e037c4a78d2708523bb4108d3371dc9082e166943283fb0f0476d41df82ce0144759813f05aa0b447568edb032206540c58ec11ca21dd475a8ebf189e3b8486c87cb0a7a3c220b3c167059a014475980551dce13a477584e7066e01bc0398527286616047568ec105aa0b4c91b8ec704de3b6a0e5d1271dc9059e0b380511d66014c76681cb103a00fa0e5c0551dce3ba4215805300a2169c4748eb309d2) (ReplayFast.packedGroup 6 0x4dc2001c003048d0906001824083bb000c0ee4175800605d208ec003023906c600181b08633000c18c4009800600221abc00308f90cf60018f908657000c299431d800650c218dc003089d00ce0018032862f000c4bf42ab80060aaa186c00326ed010600180408613000c6f340b7800602da177c00319e90b4600192be8023000c00842cf80062daa164c003167d0b160018aa28583000c50042bb80062a4a14dc003057507fe00181fe852b000c162428980061e4a141c003150d09960018a82841b000c53e41f180061de20f1c00314ed07860018a6e82f7000c0bd417d800629aa04ac00314bd0226001905e8107000c4a54073800628f2038c0030e7901be0018a3680db000c45b406580060992030c00311910156001916e80a7000c5184051800628aa027c003144500c60018030808b000c04440239c4e3e1a010c6631ed1007e338829b077e17c2002cfd3061a4022001c0050006008400f802302fa24142a689128047007c0be9081125900860028003003e008c232817d009e0084840904d017e282c22a8055009e350c7514023800a000c00f8ea702fa244c2a180050006007c0be8918803f007c8408aa4803f0a0c53c853f14c2007c75389e6803f151c519400380c20194001801f00460244539804f00aa0144a27845d0a8a0b42011c01f00ca008c0228051941e0e7c4864045a98227cc1cf890480470184048401f80ca0184340800500aa008c0278073004240fc81e842b003e3c94036846508de0fec81d401f803e0b340308005207e015481e842b009e008406d80511e8a000c032868100161f0c43284c10a9612fa00fc061000a40fc02a903d0856013c01080db00a63f5c0288f4500060194340804528663c9401b813b003e12fc3018861045e08b48c080071f6e4c241388e98803f015481e842b009e008406d8681003e01bc431854b098101be0288f45027600dc0298fd7010617fc821406d81b612fc42f886122be460480893091ea6062474c401f8f523edc0298fd7045a00e402a903d009e00840288f45008a007ca198f24803f036c09d88790a96180a001c06500c21a04002806f00aa014c022801f0046013c02880730042000c3278f750122392c09187a907fe3c140368f45207e3f5c81e8f251f6e40ec06d842b01f204ec0f0822d07aa1e84034879b0c061e2c429846707da11c404a841120c62a52036c003012201c41cf890d03c6157c2b682c0800701b4505804f00aa3ccc010903f01b6015481e80531fae01447a2892d03e2264c1648a59153608340018731208107c60298fd700aa0854167407192620e6c1cb8997240e2702036c92d07360e7c0388ab080cb01540028061009e008403282ef03e20c4414c806d125a23f49a08cff03c507c6027802100aa01440f8406d80c2001403641f197c23d1a036c09105de013c010805500ca0a6403681d9285a05bc0f1c93107322402036c91d0a92244a032d03f091e40f2030c28900c2019483b8a0a80cb0014177806500c201b43839077153624b410a807199fe264a036d0771561018602a882305120e4c00280610cee15bc2b5856119fe0eb45fc806d12ee267c486935913f901b6177806d179253144b8406d86f201b42c4864708d6078c46a8981137e23f2036c06f00da01c40398a710a7e29520f1c2b706f2191c23586d926b239bc46988cd122a246487a892480c30a240328a0f000a0bbc0278055036a398c71481c110462a7c47a8021008a014449881f1041a0a5410a83a913820de40f18f4720a23d5409e80d5234a01843e741e380aa208c54f866b009e0084029848f0922078c3a0891120a90bbe027802100aa014c7ef848f1fc10a26032804f00aa513c22e94c10ae2363a0f1c48f0b863f82099d2ab0fce2642032c763000a04cc6a0860100ca1804177413380aa208c1c98005009e078c799944f0bba17fc22e90770d4604cc2a286a483c71d8c14481e320ee01920f1c28920ee27bc2ab81e314cd0a2602a882307260c2446f8871000a0bbc2ab81d90ab6015441185870a1e0c5c14489f90a8a2712144c28914261534087431794ba15144f142898cde35ec20687091431001600282ef05110c268a08d0913fd0bbe3a889171d4e399417743078a9a0b9a181c53f01610b4653689ab074a2462160ce9b00aa013c2b9836f0c76513a144d087051200145528a8105821c1c3b78a9b0ad6299c16885710ade282c524836b0a2228e2168c055009e12bc25a8a0b297e27ba160c0050f090a26002877f0ef6019651c8ab100aa208c54d8a8100ca292429d856714cd01968a088df10e214446bd8a0b29823aa2002c2c100ca160c2bf87810f060014552828385a2155c5304005a28223848a78289000a0a0c2af8a0a850723142ad8a48800b155c533800513de078e2a08a38800b16fc0218005209a282a002c5df1522177451c84c9004601cc3738283000a0f9c8a088dd222a011400f84510a5e058c0f18a49180a46e40cd827b0331078e2f285e72282237c43888e1229e178c33486f3081a35eca5784ef093225cc1eb851309ba03f4049879b04ee078c3c542898c86450446e879111c2223c8a78bc70cd20a242e288bb28961a1c215864327120c0c18382a100464efc9cd4303854e45342df805500a6014403880730c16248423593670786270c79b814119ad)) (q (ReplayFast.packedGroup 6 0x7942e586bd06520c940d5873706d637fc13985a508fa01cc02884e71aca027c70189951a3111f62d2828907c506ae6798063035611f46d883211bbe3e140b2823f046e08ec35e810b1c16364c6e590cb03ca16e42d78ec914b511f60d58231046610766ef87311c1506ae0318d2d006e055418280570b1e162c0d58db10096086c3f887dd083a35dc27c847d1a32035c3c784270a4e15d402b941a88fb107403181b703351076182858f0b1606ac6d8821b0fe6012c0318d2d006e16340d18d6501f610743c541ab86420c9c6ef8df508fa35dc0d18d6502aa16342c583b91b9603cc1218895035637fc70186cd1a3112261dc8dca85a313ec6ff804d00ae0b4421792f288fb0c9c6fa83210776377a239c0e51c0505966798231047e08dc6d88e0b1b260c94194816488e344746b242d18b1a162c27384fb1bfe10bc20941e78886004499b824d005e079c1688f312595018e03181af1aed02b61dd8df480c701646ef83bb038e37d202cc31f064241a452340578b1e162c03180571aee050c0a4813d1a5a377c6a780ad060a0c845238db121de0162056c0571aee04f46a781431a5a05246ef814b1c0e04e467980ac883b024c02ec1ab1a3101662c78589059a0bc420e4057835e353c09d8d2d00ba016402b858f0b1a060c0c78d651a0603f404787870f4e4a22233c08f08ab063c681444f8126108e0c18d64883b07dc6c943cb8a920dba071c0e31939073e1a081cf0795105e978814b027a13b21fdc70329c5082e0728ec4839713540184097812e082c30080e30416150c29d907719c106560e581948417082c04b908702ea302c2a180e28417038c2a1908719e219045b683550416025c0718589056a421c264904d18f211443328b19230a095c601861f0bc1038e20383fb17ce2d2c370864706f60ad457a839701c5103e4ad933887f705d404bc3fb0a82421c6138529012e315a206c541080f421c654409981321e6a1fdc36f210e151465443eb870a4d6a1f4d08718ad0f868438ad707c22b542a48ad087c30f8456885430aae2b4a1f0d08715ad0f7626582768173137c88c4095817202521b0cc1706c10f5e12e9390805300a401280b501290e46081810d032d020e041839087a742dca064345868a080447643918e2218ca1c7c10302450e1e380865886df0a4c8438c2485272b6c08c836f16664534466905b05265214613436f85260e3c6134293823215bc051836f184a0a4c19b877711b22efc08c8adb22ae20ac599436f8ea2158476841199846046433b836f0ef61c2a1b7c36f18422ddc56d8119072230341c3856f11050e1e37d839b042a1bc43cb889b177e205c2048386872315c408c438796660eb474a411986de308456d866d184e1bcc1cf8387184a04648808bbf11be204c1c88b331bc249e45bb4391984e0e1c612838f82324d7c5df438798462b6c613836f18421bcc1f48387071e2cca1c3c3e906ea0d7c1c38bbe86df308c1b78c270ac20dbc613809107261dec33f8c2510464b944d88c1f07222efc1e98b330c8e4d3c56d43d390461c042fb86e91b2a1cd427a91a702fe0d4444a439186de3f0c613436f86de2efc93c83910b520b9a1c8c67f184a208c1b78bbf16ee0e7437b92e51362307c32386d90a7e0a6c27b93d3181a2ccc33789a886df19fc1e9411986de308c08c8391183d0dbe321836e87a72b6c61288010c86191c60f811918450e46323836f90022b6a08cc6e706de3084380811886df0e6488d88dd07223094497836e872323748368dcf16664aec56d436fa6762cca14dc29b06ea0dbc1c883d7191a0f4c1f58c8a87af0f74644836f07c20f5c5a18c8b17b602446218393190a191c9a78aec87bb0dbc1f0839105ce322c2038bda87af0e2c14d4391872232341eb8c8906de0fec64543d785360e4464686010aba306c62c838b188632142c4836f19160f845ed8b4315da095c95d867312d50e461b78c8b05360f845ed855b18f60e2c554436f87220a6e14d865d19150a6e1eb83e117b60a6c5c5840d191a26cc5178c8526762d0a14dc36f081a32341ee8b4307d6192c14d8c1a881b15841b743eb87c20fac5ed43d79912190c1f08bdb06f20f5c64483fb95da199c32183e117b60e5c15283fd269e1ff44598b4300321a1c10485dd128e4eac6429351190d0dbe1f08bdb06f21d442068c8906de103464483e117b60de4466909107f632343bd8aed0f6633fc5c543fb87c22f6c1bc875107f50f5e1eb8c8c86df11ac6428c4306de3232206c3e117b60b9c203caed0c860de41cb82a507fa20d445983cd0af64e621fec3790f3d0fee1e983ea87c349e41f043eb90022bb214dc1dd17b61d1c8268c59017e45241c5820d191632141f585890c8e0a6c6448fa111a22bb4225888d04ae3b8a14dd14903ba2f6c6458aed0c8628541cb89d9269e0a6a1f5c6d90dba0a6e642820d1685077614d81dc87c3097c5c593e3270205bc5398175191a2d0c716839315da306c37b86bf0ce20f848428c8a87c31b7432589a887bb49e45ed892b0ab631ea1ebc78d15d90f4e6458647190a0dbc466905b2122322c1e9820d23290f4e5a183d317b624ec57643d3870a2bb41b6912317150dbe645919508d632141068b4302ea2f6c15a828b15d90dae31e84410e3e1734281895886c319c4a41435b856a0ddc14542478206) (q (ReplayFast.packedGroup 6 0x2243e5848b091e04ac6ff84e71ce1027e02e844f1a5901760268df9008e353c024803701f2017427384e9010e37fc68c8e7101b6122c044808d0126340c0c28d648113163c2c694a280bb011c6a7843711721f4c43f857700b9017e70180e50afa017c69684df008e1eec6a74087809a37e40238d4f09ce13a4031d2a91bfd017e701857d01ca10dc0268df9008e353c02b81d30fba212c02f8dff25ca11943f2848b1ce2139c6278f0b0112359202fc58d0b1613a4209404d8b1a1624026805f1c0e10cc03140739bbe0b546c9405f8b1a1624026805f1c1610d4031c06307e101a6381852680c711bc701405f8e56383a026c063009a35dc239803b1092021c70380471a9e012402b806900be027c6e5405f808e353c0248057109200ec034822b010e381c0548d2d02b601346bb884122ea210c701805f1a3229a42238e0b164608e46d88d93037e29946b2830501a9017e0438e07015234b40ad88450f562104425803b015a37fc02f80f100e502b62c6858b01ad02a601d8849009a35dc0438e0710861f7c42091751096011c6a7804900ae163c2c6858b01f21e1c05680690152027c68c8dcb011a340c07880d31bbe078c701843f1bfe035e247841081a7011c6a79291060a08dc1188d931b4e36c2056c04d08e635da054c0471a9e22e42739291060a1f1c024805700d2027c6e580a91bea06f46b2837323fe0b3419d8575042e377a054c0ed008e353c948830501f20c2c1888ddf1b62281c5328e0b0472364a04fc23b047a1072044c1891a05021e0268d77108621dc02b84db0af24682039d2c31a050136420803b0099017e4248847008e353c02480570b16162421f8895045601a406d80e71a32372c635805f1c15018e2188e02809b011c6a780490b1e16340d481b31aca346407e8072808f06bc0268df90076163c2c68d7700c634b40e281c7037634646fa8d65008e035c04980fb28d61e2c3da83972549018e6bb804d1bf2018c679858b01fe053c27384f9038a071c0dd85090a02141c7038d191bea35946ff843301ae024c17f883d0f6e16149648dcb1b62291c17a844c809b01346e581af038e35dc1de8df480e7024c3c3405d80ae1462026c1af00ba01342738d771c06381c2be843701ca381c0658d76809b06bc6bb8e0300ba381c2be80e500c6015c2c7858d029e34b401b80871a32011c02680f7020e35940498072809b021c68c804700c6053c6968037035e35dc701805d1c0e15f421b80e5009a377c02b91c300ae33cc99a897d1c1608dc1188d930b7236c2043c1af1aee01346ef81c3015901ce3c393c880bb06bc6bb804d1bbe380c0318cf302aa110c02e8e0b09f20dc409b405d82aa039403180570b1e163411f843900ba364c124804514d203c468c8d03008e00d48df808d05a21e1c07b813680bb08fc031803905a237dc0a78d651a5a1f1416a404d9c0616342c58153049e01cc177801d1c32382c2218dff009a35dc0d18d650d9a0172026c24f003a109c031858f0b1a162c2c4804d1a5a053c2738a4708260b34178884d1b261fa411c81f6809b380c072804d049e007421380570b1a162c01b80871a06071468c848f0822212c3c7823904e2364a043c1131c0e380c2be81cd0152021c51d8d18810f123c63840739c06015c07980ed01e235dc68c8d03010e381c21b8073022d021e0a9806319e616342c581bb09f2359409b86cd005a37fc8b2808723a101ce03380f11a0603b468c808d01e635dc06981531c06018c2be80731a5a37cc16681bb1fca3592039c06319e616342c5814f09ce291c37482e507a237fc20991cb258d018e02b81ab1c0e01cc6d8815102a60c7c6fa809f1bf2018c1158233045e382c6e5808901e603b40788e031aee3464681857d0532229a031c0631a5a00dc0398db1009606ac703830500ae163c2c5821b0fee380c21b81650f39027e0a880731b62027c69680ff048608b48dc8d92813f06ac703843302a20c7c6fa80731b620c1402b858f0b16138404f884710921fdc3e3821d053234640db847082a301cc6d881ab1c0e0c142c7858b1bbe08c410d87f310860c9469681511bf210cc04f41519bbe01cc6d88231060a163c2c5821b0fe61fa41928d2d05aa364c7c281ab1c0e1fe445081511c1611142d99337005e0ffa16ac58f0b120b540fb43258356381c6ef83050b1e162c0398db10462086c3fc88a102a2382c67982431bf2291c4768705015d090e182858f0b1601cc6d8821b0fe6210c0d58e070b1a162421984db07e505462c58589047e10ec2f64073864e37d41908ddf0356381c18280570b1616240398e0b047e10ec2f6889d11422224421882106860eec1dc82cd1aee372c523815101e6090c696804505aa364c1388d03013e37e421e8dff1c0601342ac409f8b1a162427083f280e70c9c6fa83211bbe122409a80730642377c1948325060a015c679858f0b12027c19686330b62291c6c98d2d05aa07dc3f4881b0685027e194832519e61af4085836b013e37fc220895486d7380c0b2c0e501b601746bb409f8356381c216804d00e60c846ef805719e6163c2c4809f1bf216e44768d93148e00e4696879b05aa398204fc1ab1c0e10b4026830500ae16342c4803b254e01a440e884907e613841a18b751a5901ce1908ddf046e364c0b2810b19e608ec6e585b91bf2) (ReplayFast.packedGroup 6 0x409401d80591e86012470a818f1d2611dc24a800f00ba402401c9283027e3ec43d5897d009a08ec003403f801a00fc2c08e15001a00fc221815700d2063c2788047005a4dfc374868d0c46004413e4047831e110c9c593a70dce16dc75580028087060c006403f9dae01647a1800d03063d4481884e7013640b200bc18f0019003e2198429206213d4814400d801a161c7c1800d001e3d4402c8f43206204f42bc82e709b6409401f80171dc100fe81880591e86139c27480872051003e00690311f06003c2bc81890dca3a4c06e80591e8604f40e98171037e1f7c8ca806f1db5003e2c3800d801a40942218057205a3e0c0ad803f1ea20674021800f0e621c94020891a801f3e0c0ad8057205a0034812804300b615d402c8f43189e139c09e81d30fc6012470a9033087208847d8809f10aa3cd4016800f0245010e02c8f43027a012438c87010e3a40cc0218047041500fe006902500ae40b47c1805b00b23d0c09e80491c2a0624080889f1d2609d401a82cd0112136480480470cc2003c38c870123e240cc84e84391fa61e7440f803e801f1ba402c8f431c2a188c34690e31f6240a4215800e811340b40c48e9308ea3e0c02d857509ce02b2006cf8300ae016c2ba80591e8600342738c4f1ea20624057400d80ae40b423784311f06016c2ba815b00b23d0c09e80af03123d448d281d30fca39fc3ef87e30456210c43280a9001a40a41ea848f07e23b6c2f58088815f015c8168f8300b615d474980591e8604f40e987df23024a5202bc15b00b23d0c7c1813d0092385481680e500ae1af436284f10a4e23ac213843f088e409481490330e6a00ec1ea846f013e3ec411c8e4d27e1015e70a80572012100438e82f480af40b4057815b00b23d0c7c1813d0092032429388eb087e111c8129029206600ec11f805681933e0c81680e5015e01647a184e7189e3d440c48e9308ea02b2057cf830af640b2056c0591e8604f40e98c4f1e163d440c48e92815301647a180491c2a0014819823f044240247d8809f880246e2002c30500b23d0c39885050009026602d8f82811338ac2239032810f39c4479898321c648ac7bd4073831e3a4a02cc1af00b101be232933080c7036c816405980b224fc03981bb033501660318f8300b6021c81480890376071c7a8902300de071476d809902863c7c02c814e8133074c3cc87dd0532457c7e990110642122ca5b4089838e274a043c087201201bc0dd8f5100e63c7c7c1814302aa016c7f281d300d61f743f0915f177a40cc8168447049a4bf402283c51db603b47f7408780de06ec7a880731e3e3e0c0a1803702aa018c02d81d30fba1f8c8af8731205a40cc97e89511c0208f476d822b1fa63fbc5348321247101ce0318e1501fe071c0a781c520460c1476d89391c2e291c26c8fd3059a0bc481282990e623ec4819859d026501be0318f832062052c03781c7029e06ec0e290231ea23b6c3cc82991fa60c8449c406fa0623e0c0a5805b1e3e06ec7a881d30fbe1efc7f94047a01208dc0238fb080c713e48188507205210b47c184e700b624fc065405f9e863e0c8048149067204a2023d0091c2a08c411d823f1fa63fbc0239032807304fc02482370072060c0c78f511d26026402ec0e12059003e01c8443001e3e0c02d8e15009204f402e902d11d6056c2ba805f1ea2040426c9009046e4bc202fc13d009200e42f992f11d2608ac11a804501e23fba02ed02d0886003c7c1813d009200e402d805d0e6240cc11c820a80bb3c7c0f7900900d60ccc42c405b81ca40b202bc0e508564712026c24900dd011e893802d0b71004e0268df900ae33cc2c585891c060174703805f1aee004c01b803900b627846968d930e022ee43f0884f1eda382c39280af0b6d004e0098d031c06017c6bb805717721f7c8c08ce48027380c02f8d7700c601346fc80130af6017470381891a5a011c6a780f901ca015c5dc87dd0fbe1f8c8ba87e910ca4994273809f1bfe0f6473892e5091611943f293e900ce382c893873100e5004e0318e03008e353c68c80131a5a03e4044808d1a06011c6a780f900be35dc68c8e03009a37e402b8cf317721f74425917524ca139c05480871bfd02a621580ac810f39c4972895b1306438c24d826c8027017c6bb8e0300ae06240098d0280c7380c0238d4f1aca03f40318d1901260222031c05f1aee011c6a78d651c0603940268df9010e023c681857b189e139c031809f9c06017c6bb805717721f74425858d0b1610ac0648410810f011c6a780fd0092163c2c6878b0fbe017c6bb8e0300ae2ee202fc04d1bf2017470384431c06011c6a7804900ae163c2c6815f00be359407e80871a0600d4070808f0f161e1c3d3809f1a3203ac022822b0f3610ac94193291bfd027e0238d4f01fa0222043c04d1bf20174703844300be021c2e893eb1d1e348c29c85812329021e0268df908f63a2202fc04d1bf20174703844300be139c007405f808e353c0c18d2d01f200dc024858f0b1a22e43e5878b030a340c04681a51a31017602f8d771c06017469680471a9e021c07e8422810f380c02f8d7700ba34b404f8d19010e02a40c184671ac902a60238d4f0092163c2c680790f9602a43c5409f9c06017c6bb805d1a5a027c04480a9806a1152044c0db009a37e40238d4f0092015c2c7858d0f16))))) (q (q (q (ReplayFast.packedGroup 6 0x741a582bb0bf2421c39187170e9a00741a68171071e1cb472f804b036a06cc0d7922303fa15a41a582bb0ace3adc02984d30a71014e212872d1cbe1cbc3bd878324463adc18286810e2e14e436983350dde00f4781809908ca014c0498eb1205e3c6c7f6902b1e823b64813813b047a2f3a049c5771e7e02e478c405385ce502c049404b8e5e159c3bd878300650076396801d00a605dc75b804a80a71a4c35c853500a500763a687170e461cb400e8103021a1a6c068806d0335034626a8eb70a710076843813903fa1a6c3bd874d0e2e1c8c397872d076205e480e9021203e10dc0a98feb01ce08f400e82cb0c56164434f8f3d009205041f786810cf219d4a5a8a891fa2406c2e189e124a9007601390211fd608f480e80e7203e10dc34d89f50d02194c1f7863504fe07e433a80d10152061c84e801d1d62181478a80fb0551054e843877b076207f43978179203e407409c869b13ea1d346f986930d2a0c74036815306d23c547be8f3d051203e42be861523e6102c80c4139827209740d24139a10e1cb472f8df302721a6c036863b0c6207f43bd874d0e2e1c8c397810d076205e480e901f1e9e3df4135857d24da3a320d2c74d059618ac269811c8347135408e4029869200a41c58f8480530d240b282f7130e0d1c49182010e0a194c15c81a311d605fc395889510460694014827107a61d6c30b81ad033900a6843816503f6004c3298eb7005200c40379194834b1c143a741a38692059417b834712461dec38286e90e7200cc0eb82c482cb0d241c588ec82b30ddc19c93232289055683a876881db12bc24b849301da470207bc61d06b903d61d980f501ee0eec1e28fea82a31d84a57414b82aa186a034c4c70dbe01a209fc2b7042a19b487c41338a96152408c407f8de601fa095c399073e0f82094c689029203a430c40218dea008208dd05d0ed1045e1c58004822b19bc7c541078efa4bea080c16d274903fe1c580fd8cbe02fc1eb830c81f70a3414740f7866e0dd41e083b281eb0ecc7b983b7077a3f8a069c04506a6109c16680d281db0a5c2f7945a81d74d7c0ba40e181d62ec407080ec81d703ac83b8bae81db2e94075808f175d03ae07b80eb176615840708ba481d7421c07680eb16e22c7c5d880f5263103b65c79087176203b446682c326be2dc2075c0eb174a038407bd087176103ae07588dd0f222c7c8a68389176103ae9f680ea81eb2334076d05b01d60e7c56440eb8cc6440437a8b991a1215b45c340e18a922e3a06bc77b0b5903564a382ef1d75034e02480371195032e79282d71f6d0326155936c815f07a419a40ad8a8615141b740a982ba16aa04fc54d0a8a0a6a04dc159275102662128448812f194c142408f811e149429182ab0f06023c0ec80970a4a0b143988e23039203d204bc7830d42023c29185250555024e80f84df1e29023e3c181d90b0d02261559436810f153414d407f8bbe39aa03cc1830a7101ce2a1829280df134c1f2406b8d7e07aa034c7471eb9019e3a388a480c70e6c111405f854a094202ec39d0da1016e1aa8f9680530e2c01440598ea2077a02bc6cb0481012e03288c0808f012c08a40438e420b8201fc5a71da900ee6758097199d00e6328847e802f095c1d290bc8027013c744401185221afc36380110e69003638180bd0e6d00160028099001a06cc76d400d80c6001600680051dad00360029031001a3c7c00984df00b23d0c00690f71e3d004e002903100b23d0c0068f1f01f201240098017258a40b200bc0591e86003478f80f90276004c08d87c710fe001481880670a35004e002903100b23d0c274902909ce0034043940e800b01647a1800d1e3e03e409d8e130026003c2ba80171f06016c00290c703a61f743ef91750f7e22e4948800b098e1b8c159833b24224024403873105b208e48194005801e005c7c1805b0aea01647a1800d1e3e04ec01b804925e240b400780171f06016c2ba80591e86003478f813b085610e4814903303a61f748ba88b92522139c002401783b2003e007902d00b23d0c0068f1f01f204ec00b8039034a061476d88371d2500e68168f8301ca003c02c8f43001a3c7c07c8038802f003c81680591e86003478f80f9002e3e0c07280398af6431a00bc00f205a3d4402c8f43001a3c7c07c813b023644643de915f0faa06cc0da8edb2046024c00b83a11759005e06d92a4801f003478f800f0886138c812400fa05a01647a1800d1e3e03e409d800f1556139c09587cf0072005c7dc403980b23d0c0068f1f027600dc024806d0e62001c81980e708720baa00bc2cd00b23d0c0068f1f027600dc024900900d6013400380e70476415c9818439204a079c819400fa05a01647a1800d1e3e03e409d8f8317721f743ef91750f7e22e400584e71a6a017a006d02d00763b6c06d80431ea2024c01c800f001a01647a1858111d6409401f80171d264b64869890e807f003401d8edb0a5200fc86a8072807f003401c858100763b6c007848b091e15cc81481b500fd00ee0d9800c8073005c81884371d26038423a8ed700863d4494187b110ce12f424580591e861eac3e680fd001e44b48148e71204a120426d836e801f00340c180591e863d4407e800f007e4094273800d031e3a4c047903100b23d0c03c87cb2302017496c400f8a3e00340c18f51007e) (ReplayFast.packedGroup 6 0x135408e825309a61b14369852921423c940fd800b01f205ec04c87bd1ea6022c0b4425380b20de41ba82f1115e077c1299199062f40ec237903e84cb1ba41ba898704ca0c5c80683c1077e3e1c00380110d4e42e403c804325d90c5e0da891b02e20674138831688630ed4216c55706e11086268804f00ad0fae2a4853f05350ed61bc83b503be3a9c1f5829b0ac214fc17343eb8ac20de41da81df0a923a9c52843b58a9a151414d854b0aaa0b9a02cc37906fa01642a1874880d3162403443199d9239c473e40958cbe3a4404a803080fb021403e852106310eae37386010d8226c401e85ff117e110c39a85c91d1e0bca1bdc92f11ba0dec81b914720d50e9612b83a50ce2433217ecef7179103b630e80ec825f19b41bd86dd056a04ba167c3ab17a9076e35f82910e6627d434d922f059e076c0cd42ed8a9614fc5bd405980b22ca216dc2db03be0bb4047828c85db151c04942db83be15342a5808f05cd099e2ca85570051077e0ef836f0a92150c5e285571785060e36d836e82af14ec1b741178e7200743994103853608ac08181830f06152465f41038456055c5fb83790206045c5ab41838456055c5fb837902062d5c14d8423022d055e93c810327ca2d5a081c22b06fa040c1c2818302ae00120c1c18304560b340818175187e192c1be86dd078e234c46b880b1076064493c8ba283230ce483983c903de0a841f54183a7da040a0abc42106e1040e5fb822b020633348a688cd21222c12081c22b011e32fc2a4829a81930acc16d40a180520dc2021c1d90085025e33b80c8808706d455582ed00860244895404385da2aac0d98097087e111c2b480a10c5a128422f845b0086189c89540438e2a1c84021800302060f8a04bc2fd05da2aac8d388eb0ae606440c7818322561d34223815704ce025c21883b50e2a1a4c34a80a706d10ed679a86272625099e223842d04ce0c5a17ec2ed1556111c475818f03221cbc89589b105fa13fc04b42ed9556111c475818f032206d417684350d020dc400283b5000d10d6240843506e235741ff8c44886b111c71a43b5876a1a0a176c56b05d910ce1838956886326c46b6442d8c72010c17e42ed831e23ac24083ba84c708bc15b823c80c32684111853d03ed00762ab872f003a01842b5838b0ace00ca0e5c2ed287d02663a681cb0005009e013809883ff0ef4344409983f60c22030c0990c5218c431d81a900c1026600e87170132029e29882c08133155c00e856b06e206cc2b4856703520d3c3a6872f0e5a4c4c15d826309a61b4c1a480a7032625ec53280c5267644c404c40a789a6135476780a703fe4ef404c42638d26098a215c34f0575059e84381668853421c6ab43fba10e0fea01dd0870075108e84394d2832b421c0ca41fda10e07f20a6d0870299062e843818a883b421c3644413a10e1b0a208d0872309016e843805a8803421c76f42e9a10e0ba21ffd08714390fce84388f087e3421c4d343efa10e50721f2d08728210f66843875687ab421c7ac43d3a10e3ae2164d08705910f468439460878b421ca2043bda10e4d921ddd08723290ee68439038876f421c44b43b3a10e233a1d0d08711510e6e843909a871f421c5044389a10e258a1b9d08712cd0dc6843878486d7421c675435da10e27b21a6d08716e50d0e8438ba08677421c5cd4333a10e2c0a194d08715790c9e8438afa864b421c5eb4321a10e319218fd08716810c768438cbc8623421c53f430ba10e29ea17fd08717d50bde8438b2e85df421c4dd42eba10e26da170d08717e90b668438caa85af421c66442d5a10e2da2168d08715e50b2e8438baa8553421c5ae4299a10e336214ad08715950a4e8438b88851f421c5dd428da10e2ff2142d087195d09fe8438c4684eb421c637426da10e2c22135d08718e909468438ae8849b421c58c4247a10e32da121d087181509068438cee847f421c65a423da10e2eda11dd08719cd08e68438c76846f421c58a4235a10e31e2119d08719e108be8438c06845b421c634422ba10e333a111d087199508868438cec843b421c590421ba10e2db210bd087169908068438b5483f3421c60a41f7a10e314a0f6d08715bd07ae8438c3c83d3421c5c041e7a10e2cf20efd0871799070e8438c50837b421c4f441b7a10e33120d6d087161906ae8438c72834b421c62641a3a10e2d820c3d0871961054e8438c008273421c671410da10e2e4a07dd0871935039e8438ca481bf421c65040d1a10e31fa05cd0871691024e8438be480e3421c62f4053a10e28d200ec1710e9a1c5c391872d048e007431580530a72118423182950d363adc0368e9e80a7421c2ab856b0f0900968438bc5188e2ce44958c48803b421c269801d09aa047426686d30e461c5c3a6872f048e05c4396856b0aae15a429887850d760fbc753867500a6066401281af036a02a4377833480a7047413d80bb016a23bc018809903da01c4761404b81be467a012c6bb284100762b590870e461c5c3a68247003a1e140b8858303350076397877b0f06159c00e846109a64c4c019401d803a1cbc2b3804b0d2a1a4c1a687830ef61d3438b87230e5a009414a862b071e135401880530a160da422e8537006601b40cf82710c2a4b4c04c4053803a012c012874d052a068c31540258d2a1a4c3a6802508c604741b4404b8096)) (q (ReplayFast.packedGroup 6 0x8bc055822308a24874442879522a6238c057823301660b5495d82368167026c11e83af11fe0262057c6f50cde0e6488040ab82e2026604c8233015615844d040ab8152088c04c856b046502a629d80e6813302640548569044502a604d823d015249e4117853d03ee1d8c2ba8371013608f411b835b05aa0e2c1068347118e2844191817f06ad02a64d080990aa60264111904d0155026611b8763047202cc04d823d015e02a4117866f047e1bd488088dd20da4aec16a80a107160d14002809903ae0abc0da8024813308e4054822f0cde08fc37a80af2202237483692bb05aa0e2c05989a128120262059c0a9045e19bc11f86f5015e440446e906d25760b541c5855726d202ac11140a98136532c11e409b813602a411180b3134214f407581f6816702a4111809b03ba02ae05981f681530a0c04dc23f013608cc11780ab134202a4119888b045d02ae05581f70aae088c059c54101cd02ae182809b045e08cc1d18263047e1bf405589a10aae088c1b38163016623749ff82d50c6e039a059c893046d02ae04d8233047e1bf411783a30ed202a646f887101ce02a4367806904420b547c4823a8153039c17485111af615a411c409b8ac215ac17489a08133039c2a381f6805700ac4f8408d878a4402042c6f50675020605c820100db15040f3403592b60f7c241402f8a520ba2015d1a7044d008e2ef898a80270a341cc8956801700940d48f870782403400982cd02c60a84016800b03120bc474c8fb701ba06fc76e808d04f2031c05586730f561ebc3d887eb105e20c47ea837f21e21ff488a906d207e008c61c8475091a1acc2a7400b9e4a004c0d48f87059a002c0dd8f448017050c00587bf0fbe2ee481f4027805e009a009c1a91f0e0f04806802b0136004a015c0251f0e0f04806824f1c420dd4017802b244e07f401a80850d364724382808107ca029428f806c8103093c040808f055d00d61ba922703fa00ac01780251f0e0f04806824f1c4200d42c3816106a64724382855b00db1ca412d403586ea489c1f280a5004a3e1c1e0900d049e38840b091c90b2634d2009cf25004a0dd400980cb05a609241398207201a00d403680a90e0a3912025c53b051900d61ba8025002602cc065401382de07f40168201002602fc0b385410171004e0b78375034207f401681cd027602640b58012804b009409783751c7e3e1c0eb8e99006a003c820815d000e06a40d981af1ea6042476e8ebf1e8a031c0a082a30ff6012c2138a16804b04bc1ba8e3f1f0e003c820815d000e03bc0c781851e4a3d4c26f81471fe61ef48af81b3035e3b747a2802501b24a9418282a30ff60914069413b83b23e1a097c219201903ce0e4944e8133079c100853d055101de25a84af03f101865d38b9d05962c745cb8b85158e04bc5b740259e8a4464792400f83b2003c28f802502be003c05e851f00da10ac2d5827d0ace02fc214402586960aea007c17d0132043c030807700861cbc39881b502fe469c555836f088629cc0ef8025001e059c1a4802d00b6505c792402581e60e2c01240f3855e0ffc5678682813301840be813b02fa1cbc0da815f234e2aac2218099001e03cc74a836d06a503ce21481fd005a0d241cd831680ef1cbc39886a101e6078c03b862102d104ee1f884328133064c6ae408b88220f841cf824280ef05f421481b50e621cbc35080f303c629cc3aa815f049e225441184430c4e1b040be871d0e520184021817100de01dc0c9838b1aba0a1c1a9810f03be0dbc01286d3035e0cd42a4820907d207e40e1841113f501de294800503fa0b3409880770452052c7928f451ea64d8c09d80990116396a0becaab017e1ffa057c39f046d018639781b501461c740488d590ad618c4057806122d6110c036913080c30184016800e815f075c397871d1ab218c431081b5035e02440c9871d0e5e06d41c5817d1c8a44ac34d82811e7202ba0e5c4150836149a0b4c7272255059e0b3837703bd053e0a780f5033a026c0d0414f81ea072c13e41378c9600b4358949e823b00b400240cb8196001207ec6fd107d03e6a2388e1112503961c2800481631b9c08b87370bfe0dc204ec8d711ca41aa043c3d30a9615145a7407b81622d3a01bc2ad17e100b6016807b02ea01ec01b837d015a021c6aa407ba6be00b202cc3cb167100de016837503c100b61bc802d006e0fac5284037805a01641bc808f006e083432f80bf044a44ac9df4079930e03f201bc1df015a021a016c3b500b200b42ab803706e201de1c981790b2a04c201bc26702f100b601683791d4e0b6a016c3b500b20de401b842d0e9a1ba41ba826506a20d242b3869f026e053c36287010e3600b403d85570ad241e45e4909d084a01dc7f090510b86415201bc3b500b210c4132834926c201641bc843104ca0d243a6837d06ea3d1408e81692082050401b811f05ca0bd434e8701208610ec11482f11f6e047c9b18fd70512270c03c8f8701ca40fa01bd04102820d243a686e91e4a00dc00580f90f7e027417182f30d4e1a7438090431792427421d8fd70b862c8c81e88f3227e40ec0ef840b096e40fa04ecf2506920d44374837521423edc36382bd16be1ccc7eb922d013a4d541ab416986920d3c37487310e3a188c19682f31e4a0af47db8b5f21a23f5a08ec05906f209941be837509a6) (q (ReplayFast.packedGroup 6 0x4040f3836f00da3aec0ef80690349040673881e90dee1d0c4f581a5186e46246f6409f818a070a031c355005a059c04f820503d204047c481c300c607b2080c1e92436238444783bd02010816016809f03d2486c46e88df0dee0adc1aa816706de17744a381a50b121b7c0349375021e159c0f5409f86aa059c01683751e5a07bc10283bd034a027c0a2c36f148a221c45a8101a71207b204fc35502ce1ba41cc8763005a177404f921b220607a437a834904c6043a04fc36f06aa059c01685dd0ec6237c04f81eb0ace155c087815d00d228440f4409f86de1b7c2c4835502ce1d8c3a1802d06ea14a426483bb0852027c0f482b70dee463204fc3e90cc6040437485291e5e3cb41a4811f03de08141de81a50b1209dc2ee85df04c6070c04f8145221207b436a81f884ef14a4522888d20b6156ca14809e80db07a437b825f06de13243a28dfd1c5a01b415886e31baa09dc0d28387038501b603680b884c30424242425d8276052c37f8d58810718e4130825d010508e62698030845f0d2415c80290dd608e498f407780ee08ba171c16311010b6e0ae800485ab0dbc06880710e1e24ca088c4d5023e0442169c0710a220c82011c0230531027e087809f0a820b620d4c11903510b3e2a58306859300b440142c782e64dfa162c0fb0126129c05c42bd83be151c20042af9f263ba47a48f5707ea2622094c663267e0f341e481291cd50ab62ca80a085570e641bd42a38b2a00a209ec2090189017632286f7073a440c46f881311c2223c33183c3027a1a24735843909720174978428183d20ce40f3427d84020ce41a1402f9f8600ba079c0f3005d025e04b802e807300e40174037806e00ba139c3ab005d06460c8802e805300a401742679bd200ba06bc0d7005d023e047802e81130224017426598ce00ba131c68107f5096e340842284971a0412542598c0200ba129c6810ca90926340841c848b1a04209423f8d020b1a004c009005d08f63408cd28477513c01742399d0600ba11bc615005d08ce18d802e845f1a041f7412d825a00ba114d33b005d089e155802e844b4db401741b9837200ba111c259005d08865fc802e843321a40174207900a00ba01ec03d005d07ee313802e83ef0b2401741f5858a00ba0f1c823005d0736a34802e8377310c01741b1890e00ba0d4d215005d064e3408fa2830b2244017417d917e00ba0bbc9b1005d0246048802e82db1d5401740c5818a00ba0b4c6c1005d057e2ff802e82bb1a041b841598bee00ba0a5c77b005d051e3c1802e82871a5c01741418cf200ba09dc677005d04be33a802e8233194c01741098ca200ba083c64d005d03f6304802e81ef181c01740ef8d3200ba073c6a1005d0396173854315f9036606c838503c20f6206cc0dd005a03643c180e481bb29cc1d6824d0726097c06c81b1270205d40f680dd011e09b206ec3c504a215d468488e10bc6483c202882307a2159c1ec40d994e64d7c1c2802f01b20ea41c981e101ba0ccc07581ed0a820b4206ec0eb005a037456285451585037631f86dd1572151455940d9a7c60ea41c9802f049a2b34016816f26be2afc36e8e871e420e1446981cd1016515c06440d3a7ca05d203fc64100fd033615a815881971df4a7540c794a20a32057c6b301ed01ae363806a80bf0e5c02f409b805a0f5204cc02d08d101be230806e803f0e7c00f400984e60022028ca4f063900be017809918ba4134028809b0a8a02ba059c2b701f900be059802f00a200b404c800507160e145a38be3018e156c63e40c780a202644958561194d02ce059802f0efa0264653805101361514028802d02de076493c81dd14e60e149af8b7f0726066c59d809d02261b7440780c8816700bc04c8be3020e02cc1cc8d088167026c028809911ba0e640fa892f02c602b49ff8b46815f026408c40a982da033498b402f815200bc04d40a981320b9a04dc0af013231f4028802d0152026c04c856b194e22ac46e879108d63264578856901323174057809b060a0e9c61b8c9e8137026c057c5670151026e04d80a981320a6a04dc0991722026c04c856b194d026e3b1842d013231f4028802d000a06045f1892b09c9026602885490132158404d80af0152155c028802d0db60f1c466854324f201440168bf3074a2c02054c0990aae01443238099015e031c05980a9198607741068bf306f62d4a063cc3b00a102ce02883990a8607745f940af8ac2155c02880ab8a86040a054c54300a1026e2ab80510a86014436d8ccd173e36e45f981dd1875026602885430a9a32ec622809b00a2150c65d8bfb0132159c656409980a202643d18ba881374f4c0ba4099813602643b88370813701442a18cbb0a9a311404c8393013632b4028856b0752337c5fd802d125600141c58b5a813701442b291df0b2a337c04d8bfa813301442a18cbb013215ac66f409980a2150c65d854d188a115c04c8bfb0ec60dc4435802d000a0e2c04dc37b16b502660bb832a8017002c002405180a2268404c80a9044501462ad80508133159c028c0af00a215c411940518156088c059822f015e02640b1809b047a08fc1cc8367056a0b541c58349130e1bac02880e70a823a240fb40b382de0262057c09902c608fc11c80b3046602bc3b28222815f02bc0bb80988167026c11e82cf015f08e404c8163047e) (ReplayFast.packedGroup 6 0xa6c22883b901460b4405c8093056a0ddc257866500a60a9495d84790eba0e044148827066e05240e890d70bc6223c1628f650032124c30680df04264aca056c2b506ee12bc33286f5141a0d8c145839911c22374472933f0bc6223c836883b004228140e782a701d902ae000807f015601c203bc0b900e2158420380ab00ed027e04f809301574f8c20380eb24f20b4401f810d1b36458a04fc0730ade101a03fc55f0ae20004203806d01720b9c2b4829b0a7a00fc0758077812601ce1ad82d080db0004036807100e615a414d407380024d7c049806d00e215c4039855f05cd01ce29484070732198c2ba876b11c2223c1dd820d0cbe02fc03982a505a101ce07d86411b6601fc2ee80df280219f4207406d80024d7c049806d00e60a6c22880771de2158410682e701f612bc2c486411a3a0b4203bc29b08a2024c086840724361bdc470888f00ee083407d85890c8203e41684077807e458c168407380024d7c049806d021a0e5424585571d4e01dc01f8ef100b23424322815d02ce238471d86ab00e501b61c5848b00024d7c049806d0536155c753859500ee00fc778805901a2191416d82ad073200840b382d5036a0f0c853406d80024d7c049852908a2017c20383991a1223841a482b926be024c9fb80fb0b121904a2382d080bf0e2c3a583af070612a41a48f2d20d2430408583e311f606bc2d280f48003017c04f806d020602ac0008545007e2bd4321836501d62f9a055c06d013e02ac02fc02d015e036c000805f0a7e1b6c074838b05ce047405686d9005a4ffc1068163019604545ef40e98c861b7436d8b2706ca2ada06dc05f01d602b202fc6db00da0a6a000c06d0002017c04f802d00da000408180af80d6200a04ecaff0f1a2f22035c06b0255017e36d829a80030c0c00081dd01590006181809f013a00042af8aea80030c0c04f809d0aea00042af8bd880030a94333802d0c86095c1fe839700be1ff441a88b301d20a7c14e83cd0d121a1c06d81490872074c97887dd00021e2204ec12b0cc60c0c0ec802d0c8602b4826809d05420a94080869104aa44c487d838b03de2ad436e8e87056a39d44698163101650e470f409da09a04ac0168643013a1e342a18bd0813b15d4080855b0cc600b43218691120e242c57186f5290e041404e80af111e20ec094410181b20f8204fc101013e4f8c036802d021e049446690910ac22d3c5f682b518062bf2092d14d0ac22d3a087c5610605040603683ea813f4f8c036838b023a1df41dd83eb041a031c1738543197229344ec83d8809f0e2c05f865f07ae0834374874b0cf6174c9d5895b123e120c79890b5009e46d415d8390810f1b1c36982c10a7101ce0b885290392071c0da82ae80db3a9c01f8557059d018e2288c4a80b33bc41f88ef112ae00fc2ab840d045500fe02c806304fe00fc1f4856b0289018e02c803f0ac20fa202cc03f1de20dbc02c854918910166778803f0aae01cc61f403f80b20a0c02c935f020201b4472883b11be202c02c809f07520e4c031803f010e00b436e819105da2df2080c059013e0ea403181d902de0e149af94150336051c36382c703b501b604f839300d9027e539805880db01647c780d880c70164031806b873e0362031c36f007e1b6c164405980b2040402c808f03be0dbc01f86430cc61bd47ad405983be0e64031806b021e01b401f81df06f60162036c595077501ae01f806306de1bd43b488e1178e077c1bd806b00da152459c406d86de139c01f82b9069200a41c593f70a920d1c7968c41182207bc9b385dd14a6072c9f9406b807e077ca3188dd0f22027c01f81df00c60dec27383cb00522ce2031c06303be00fc0358a2f00da2ce41e5803e80db018c0ef803f00d628bc0368557166d027e161836e80db01cc01f406b80c6077c58d82ab007d018e0ef803f0ec60e2c035806d005a0b6c11480e10c8e018a036c06b03be00fc036864300c501b601f838b005a051c002406b83be00fc0c18db880c72004561403f80d64d7c0ef81ed024e07a41ce86f70ed2237483688df1026238486b803f0f66006c09f806280d7079c0f6803f024e07a41ce86f71f66237c40984091bc2018e104809e807f01b413f812703d21d8c331815d034a0b6c03181df02de07b4a0a82a526be1afc15886c700d6001c14085fb047a064c8da81250e6e3d3402083db02ae40547458459007d069609381e90cc60dd41c581e7256e0a940f6416780ee40fa0a2c15703d5049e09381e724f2077c1ad81ec824f01b41dd838b0ec6165415693d30052001403181de80db156c087855703d6049c0ef86f500da07a42ba81ed0ce2224c47088df11ba435c447887120da4aec0f382b907160d247968d9703de06942c48167054a3be403183bd028a4f0c35585e922b207fa0b3c6e90996059c0a382190ddd059e15c87050692051c1988851118d049e036927903d104062ad810e80db157c2ab81eb060a0e7437b81f90cde51142ad810f0996239441d88dd11be204c470914f03d20e7437b835d037a1d0c0fc84511102023c0b1806d0202079c1408409062a27ac09381a51cfa070c1079095118a2a8410583ce82030dbc46e906d11c2223c46f81e9073a1bdc1c5935d03be0adc0318069228a4cfc0d2825523dd01b60f486f7021e132c1ce81f91102058c46e88df1ce2)))) (q (q (ReplayFast.packedGroup 6 0x15a451440218042008e38e800102c2110c293825904e64faa010c0010e62039c12781fb0e521c740b08039007e357407880b504e206340c4833d112a008400283bb00de0c240fe402183c20042009c09100020974009814b0276008401187251c71008e000813b0296004c01080f70382008c06b800104ba00040a5813b044a025c0ad8e9e8047000412e814b0e6238e2010c001023203ba009c0010376052c1d785610ad600bc2b8825d0382004c1dd83e507660004103802b00c2008470f8113056e008c57b8abb15fa09b458386fd0dba132c2c487a5100e0322011c2570046216c4d182151e21008e5ac82990dba0332010cbe907c22cac17e8bd28027000412e814b0276000408c838b0336067409080bb03ea03ba008c001011e4f8c93c80d30775000e1548a050519000600880030002004c4ab80210716016402493688043014c0018013002200044ab8557020613241d0806304b6001c10d803b0dc600841218059032a0ad48268005046a09bc2ab83a10ab623bca6782470bba21f41204021843603ac93c80d9070e0a3c7b0824080270044000801300424d7c07582a90aae0202010c0130cc6018c00880530002008401182a906e60e2417b82170aae0e6426386f50402440c47088df11ca02042f1888f10e220ec826806d08a22204027816326d20dd41e683c91066105c118870d0651008e01080630022000c029800100460e6402e815d050a001c37a910311be015c2a0803f041a262c8da819300d2149c46382ca80af004400082850dea440c470888f00c60c74753803f226e15a402b405d8732155c03c82d900ba1bd488188e1178e237c1c586451cd617744a3805f1e5201a40f78f2d068501e62a0805d807e4ffc024c16b01fd008e331828d05fe155c26382e10046150446e803f222a4ffc826816322fa0c92010c011000200842ad828c8043004412940138022000c0298001059a012493c80210aae07f41468013138e159c1424021809249e4008805300020084170831d0d9e156c16c4021809249e40298011000201dc2ad80210d9e0ad41bb828b064d0086000805d00a60044024927900ee156c331806305de0bac17f83250046150422888e111be00fc35a90d70bc6223c438816326d20dd40278021096601ac37a815502360cfc20b40218cc6008484a860d0926184c5e485dd080a0f849d9839f26d501de166828d07ca0ad4145826c80bb014c826806680930124008805300020b2c2ab834300ba0774033c541007d0176165834d0d9e156c19d4049859a198c031801100a6000490d86f7073a0ce415992b711c2237c47285fb06ea0ddc447880b1076012416e83cf00ba00fc0758ea707ca0b84826936909920b8c036406380c60a94008800300a60004080824d04da0ca4367806680c70a94008800300020934331806311be0404208826d22021bd403b4063854a0044000826d00c60e2c15280530002155c1998541007e0d2403c4077854a00040334063854a0044000806304da019e2ad832680c74d7c15282a10022000c029800107160404136829507620764034814f01ea06b405d835101a9017e4c58557036d015e13a85570459008e88482fe8023000c008800100b2014c753853b02050046008805300020e64011947d11ba41b429d80570c2619143208a05007e06dc106820080af014c00883990046000402b947d11c2017c29d888f04920a5a02fc53b0459015e82680230aea0eea011c02300a5012e753803e8023000c2ba815d02020a9400391b50326012c0b7935f24f250541c28173047e048c35f86c705220044020819680970004029853b05c2008e75380198a8e00fa001c05300024f8c2b5800305c21584025400380a60004778856b0dfe1d2c32f80bf00ee0064257802300ce018c12b83970a7606dc2c4864104220a5c68e8201116a22cc458844b00be0e2c1eb906d093e0d0c77c859b00d222b406082d705b2058c33d92dd00ae4c5420c800280cf0064000856b00a614ec124402380ee00640008ef100a615ac2b0820d0dce008c15283d8804715ac011853b0401008e2b5802300c714ec1994023895e15ac95d875f0eba20a419b888f0c1a14ec2ee834308da15bc051401980ee199400093e31de215ac2b0830b06220c7413682a50032008c10682a907ca0ad495d875f05f620a41a0833f0186178c2b792f1050a013e2568062804700049f18ef10ad61584136825700ee0c7422886650dfe0ecc4c585890c82507c033882911624aec9c482a90bba013c011401980024f8c778856b00a61584136839704ae0a9403b831d08a2132433283b307020aa402f820d0596262c15b85890c821b7ca0f9061240a20e43fe83cf061e006203bc05300024f8c778856b0ae208b426480bf0cbe1bfc1d98251048a095c1cb80770dd2017c106838b07ae0a4c0d5859b0b12190436f826b0cf635f496e80b3064210842cb8419057e07c404a80a9049501de1cb86670ae24f8c778856104ea02fc18f809b056a1d7417d829304f20ebc2b780a305a63a5a036c31f071e0c9404d8399056a04a2029c06d000202e4029807f00e2199404f80d100ee0b9c05580930e8e0ddc15a80ad080e15ac051829b08a202bc37c80df05a24aec12b84791052507c19b8f6501f502be03880b900a6027c068807705ce024c05684070ad6) (ReplayFast.packedGroup 6 0x4003800b039a0eea005c00103ae07540fa4007800215a4001802b0ace001c083815f0026005c18c8066800f0004001802b000e03741cf85691f1e23845e385670016005c83c803f24f206a4015854707e5005e34780211e69002e00081710e9a00ac2ee80f702b2017c005803f0212115c752806506d226648b5400b8056344c03880d10e7e037a003c001000600ac00585690ace001c0098ea7007e062c04583c5225e23844728bc71076007c00b873b066e0f2415080e6802f000401585dd02b2017c1db8016803f00042b480030016022c01583c5225e159c003801311c22f1c753803f031600840d483b7003e177402f80179a26192404982d1002e01c200fc0011e6a07ec143401380021c14373815f003e0992003c001000600ac005818b000a15a42b38171004e008c0468041035223947a9814d07e620ec0e78007002600a481d8ea727d6100c9018f76800f000401e817702be09ec1378a651ce2410c74c80071fae40f4217804680cf41e400c83f280c701ac015403780020e2c041803680bf04e40c38cf703550176000805d0056051c001853f013d0176005800102be056402e8147000614fc02f80618a76037a02fc001028e000c0ac85dd0e56057c389805d002214fc396808900c20bdc0a98003228223848a788bb0b8a1014008853f07c22f2c1a6820900be1b848a088df0de602246c383dd098a107c17f4061800217748a088e111ba41b446f86f302be1c4c39680fd02860e640308fa525760ad40d6852b1b0d01868a788bb04121bcc19481a317960e3410e803f017e01d41ba909300bf0ac42e0405d80d6004402e82d704020b84379837706be0cca02ec05f00ba446c04c861311ba2d447d68bee80bf00b46608647013901763798669005a39e404c8fca80b3256c4cc890880770d44090838b05f100ae000802b00c200ec114804300b201b2015c001007604bc015938680b3016401580770672018c04b89a2807700ec021c283002100ee015800b00b2018c011809700f200ec021856700d1010e01580770102162437e84c70bc201b2015c0790056010c04a80028087155c021402b8002010c38282590006159c83c856900d21af426286d300be144402d81e300c218440a885dd0412045c01585c080b700042b4907908ae04241ac40438086000c000805d04b2019a021c53b00b9009e37b80848017009c1c58001002204640188003008600fc05f83d707d6022c005811f0619002e08c838b017e0f5c0d0819f034e002c18686250602261a021c031004e11941dd4033809e006c09e82d68063000404740278aae000401385670232047c1c58171006200cc0c783d7051206cc29c9315047100c608f81210716010c47585270056067421f86eb016a01bc018402781560e2c01386e90002016c019817103ae07540d781f50222045c14486c5050d016e9e986e90d4e1c0c1588087014e058c02d8003007e025415e81330a8e0d8416840ab871605c42b38087005642e202dc0bf04c1008e1cd805b00c5004e00980228153004c57240a3802602c2045c0130115028600980a0813f004c081403b802600ea04dc01301c5025e009819480b7004c02d4033802600ca04ac01307e1024600993608113004c1d0408180260daa03fc013172901ee009857280f3004c203407780260a3a036c013049901a6009824680c7004c12140618026090202fc01304690176009822a80b3004c10d405780262d2a02ac01317cd014e0098c6080a3004c640404d8026328a024c01315e9010600983b080530f9c1f6913f007d000e001802905ce1534025401f80561cd2001c02900060a0c14640038026255c136839f0ce200a4000825700060b2c15b912321c2013c47088df0532435c40980c50412007a001c01305ce095c1aa8957073e000415183e500060aa441486cf06be0a14379829903c603142b18419043e09d40bd91dd0026255c01f92e502ee52244c5402f823205040c2816d03ea0222014c013005e0d54a058029000201044ab826d00920a6402682cb009f085415b867104ae446c87088e111be435c409801e809b004c4ab829904da095c1aa940b22362374836800306920ae498f86ef02c900363748349142200341174049802600040ac8957018a082400d82cb03c60d5403b82a909ea4fca020c01303e603940168801074a192c3238753100e00fc05f82e70a86014465c8b4f007a057c373820307f20ad40f782bb135a0b7c19b81130c1e0682014c029005f004406340298026000401783550082502c02480e500520dec03d40298ce2200412b864721c208a401480e080930a1413686f51126095c1af88dd055241b48a28029059501061aa800107ca00b4014826d0596006c10480c5042a0a62017c2e7002632fc2a18956802700042b78012802b00040a08223005e05dc01e815f07f20fdc11088eb009a1c5400a92d103ca02fc067826f006205ac0cb402f8002114c00a895b0071005600091a702fe005422982230022004c0a0802b03c603cc11d832f036606fc0bc80bf04ce23ac0cb826904de37946cc8d6b1a66240c02a401588a600540e2823a80571cbc0104023834606ac0a981871f360daa010c0010e62039c009824f03f6008c0b487290e3a00840b0800f007200fc6ae80f100820cf474e851d06924d7c34f83bb0762)) (q (ReplayFast.packedGroup 5 0x400180230012002c29d834300660cca006c0130006003400a853b017100560068013002e000c00c8008801b002400a8013001a005a00cc53b00e5005e0018013001600562b3800e8027001c0008014801f003c1dd800f209a01ea007c04b059e003c068801327a6004c00280a100121bd400780231f3a238446f90d7102600040118093021a0adc168828b027e006c09e80de80270a0c004800f0026024a007c005003a0094269800f004244fc00c400f8002009436286bd002e001400e874d02ee007c05183f90b6e2aac11b800e804b41e400c4017802e009400cc0190005009683c800108ae001400e84d3007200864b2938b23cd007e000815f02ee134c9d391e6802f0004114400f89a61354747817b016e0662004c009005615240014009801e0024028400f803e00ac00b86dd001e06042b4805500a63a9c01f81370091007e003802a802f139c00780050142015a007c02b0006152400080090056000c03f8051001e0fac099856927a6016c029805503c601243cb804c801f0004015802d000602a402b801720e607bc01e809b001e027a00bc001005602a40168003100e202c84888d3078e04cc3098175228a0152004c02b0006159c1f540058002002400280158006003e753813280130014003c3eb0005001600280070775001600080090a1e001c01580030212001403d81cd08a605b407e815f057601ac05f80a5006a03ca002c0010012143c381817d09ce018c00180070ada001409a800f12b6016437680f70e65003e0008703021200ac00785dd02b2004446d92ed037207da008c06105ad003e00081fb007100160318005000e0042004c00f0012001c001856d05b214ec068400f800200240318005000e000c03d8703001e04b4008c0150056000c29d80b900e2043407d8d090cde0ce415985fb0dc2237c87b880b01920ddc0088092802b00040158201045a09f41a18d090dee0acc46f88130626082406282d71bc20cca007d279001600ac007853b002701cc05c400f80560036100835b0665002e170853b01250026015806b0002001c273807b001200fc229802b0dea00143b488df11ba21c4836800b099613ac20280f3002a4102005c001040205a40d8825504be28141704009800e000c015853d000a080400482e10d9e0a6a004c00700210016000800b001201f400687030dd20014119873301ee00041c58227017602440a740058002003c004800d00fa02f428f8005044e024401240098016001c03d800102d20e2c017803b06a2261c004891a801f00049af839300460034098400b8002002c374800703ae0754009807b0e0608cc00787348027) (q (ReplayFast.packedGroup 1 0x10c0078567000e003c2b3800d001e001402e800127e602f4290851f006e0d1402240018002002400180230016004c08682d1009e006c09e80108027) (ReplayFast.packedGroup 0 0x62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33663 : (runProg 6 (evenMask 217) (s33663,get4 s33663 0) p33663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h86 h87 h96 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33663 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,(R (R Z7677 u64 64) u104 104),(R u1 Z4 1)⟩,⟨(R u86 Z901 86),Z4538,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1763 u106 106),Z5575,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2704,Z6542,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z170 68),Z3735,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1125 86),Z4668,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5760 u106 106),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2859,Z6821,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z418 65),(R Z4200 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,(R Z5288 u87 87),Z1339,Z1339⟩,⟨(R u111 Z2228 111),Z5978,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7082,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u79 Z641 79),Z4340,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u86 Z1531 86),Z5452,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u111 Z2487 111),Z6322,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R u124 Z3302 124),Z7448,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3587,Z7739,(R u65 Z26 65)⟩,⟨(R Z964 u87 87),(R Z4565 u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1815,(R Z5667 u106 106),Z1815,Z1815⟩,⟨(R u117 Z2737 117),(R Z6600 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3799,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1182,Z4713,Z1182,Z1182⟩,⟨(R Z2026 u104 104),(R Z5781 u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z2910 u104 104),(R Z6872 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4232 u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1375,Z5325,Z1375,Z1375⟩,⟨(R u124 Z2278 124),(R Z6098 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3090 124),Z7137,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4381 u106 106),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1564,Z5486,Z1564,Z1564⟩,⟨Z2579,(R Z6378 u104 104),Z2579,Z2579⟩,⟨Z3355,(R Z7495 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3632,(R Z7790 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),Z4600,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z5687,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),Z6682,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z281,Z3839,Z281,Z281⟩,⟨(R u121 Z1274 121),(R Z5208 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2055,Z5823,Z2055,Z2055⟩,⟨(R u121 Z2935 121),(R Z6945 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4272,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1406 32),Z5371,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u46 Z2353 46),Z6163,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7252,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4420,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u32 Z1618 32),Z5523,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2622,Z6430,Z2622,Z2622⟩,⟨Z3415,Z7559,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3690,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4636,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1914 117),(R Z5716 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2807 53),Z6750,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3884,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1314,(R Z5257 u87 87),Z1314,Z1314⟩,⟨Z2151,Z5852,Z2151,Z2151⟩,⟨(R u57 Z2955 57),(R Z7010 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4300,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1469,Z5406,Z1469,Z1469⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6246,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨(R Z3209 u110 110),(R Z7410 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u1 Z814 1),Z4493,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5546 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,Z6494,Z2669,Z2669⟩,⟨Z3471,(R (R Z7622 u64 64) u104 104),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R Z7696 u64 64),(R u1 Z9 1)⟩,⟨Z917,Z4547,Z917,Z917⟩,⟨Z1771,Z5583,Z1771,Z1771⟩,⟨(R u124 Z2710 124),Z6550,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3756,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1130,Z4676,Z1130,Z1130⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5764 u106 106),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R Z2883 u64 64),Z6837,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4210 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1346,(R Z5296 u87 87),Z1346,Z1346⟩,⟨(R u111 Z2234 111),Z5999,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z3037 121),Z7093,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4350,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1536 78),Z5462,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6346 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3318,(R Z7462 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R Z7753 u64 64),(R u65 Z30 65)⟩,⟨(R Z969 u87 87),(R Z4569 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1822 4),Z5672,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),Z6622,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,Z3806,Z228,Z228⟩,⟨(R Z1205 u22 22),Z4720,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2034,(R Z5788 u106 106),Z2034,Z2034⟩,⟨(R u57 Z2918 57),Z6893,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4245 u87 87),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1387,Z5332,Z1387,Z1387⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨(R u124 Z3094 124),Z7147,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4390,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u79 Z1591 79),Z5490,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2583,(R Z6398 u64 64),Z2583,Z2583⟩,⟨Z3373,(R Z7511 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3641,(R Z7806 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z4616,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1865 u104 104),Z5692,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2759 53),Z6716,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3866,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1280 121),(R Z5216 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z5830,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2939 121),Z6961,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4276 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1424 124),(R Z5380 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u46 Z2360 46),Z6178,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7282 u64 64) u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z4474 u106 106),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5527,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2639,Z6450,Z2639,Z2639⟩,⟨Z3422,Z7579,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3707,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1104 86),Z4645,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1928,Z5730,Z1928,Z1928⟩,⟨(R u53 Z2817 53),Z6781,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3914,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1320,(R Z5266 u87 87),Z1320,Z1320⟩,⟨Z2198,Z5859,Z2198,Z2198⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7026 u64 64) u104 104),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z624 u14 14),Z4308,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1476,Z5413,Z1476,Z1476⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6258,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7424,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4505,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1720,Z5552,Z1720,Z1720⟩,⟨Z2678,Z6506,Z2678,Z2678⟩,⟨Z3489,(R Z7642 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,(R Z7711 u64 64),(R u1 Z14 1)⟩,⟨Z928,(R Z4553 u106 106),Z928,Z928⟩,⟨Z1788,Z5656,Z1788,Z1788⟩,⟨(R u53 Z2723 53),(R Z6566 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3780,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1136,Z4688,Z1136,Z1136⟩,⟨Z1990,(R Z5769 u106 106),Z1990,Z1990⟩,⟨Z2892,(R Z6842 u104 104),Z2892,Z2892⟩⟩,⟨⟨Z436,(R (R Z4214 u87 87) u106 106),Z436,Z436⟩,⟨Z1358,(R Z5303 u87 87),Z1358,Z1358⟩,⟨Z2243,(R Z6026 u64 64),Z2243,Z2243⟩,⟨(R u121 Z3041 121),Z7113,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4362,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5469 u106 106),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6358,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3331,(R Z7474 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R Z7762 u64 64),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R Z4574 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),Z5676,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),Z6646,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3826,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1235,Z4732,Z1235,Z1235⟩,⟨Z2039,Z5805,Z2039,Z2039⟩,⟨(R u57 Z2927 57),Z6907,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4252 u87 87),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1391,Z5339,Z1391,Z1391⟩,⟨(R u111 Z2332 111),Z6134,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u124 Z3098 124),Z7191,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u79 Z739 79),Z4402,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5497,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2601,Z6409,Z2601,Z2601⟩,⟨Z3380,(R Z7530 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3647,(R (R Z7822 u64 64) u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),Z4624,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),Z5700,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2782 117),(R Z6730 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z330 u87 87),Z3875,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1299,(R (R Z5225 u87 87) u106 106),Z1299,Z1299⟩,⟨(R u121 Z2125 121),Z5838,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),(R Z6976 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4282,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u124 Z1436 124),Z5391,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u111 Z2428 111),Z6194,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3158,(R Z7361 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u32 Z778 32),Z4480,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5532 u106 106),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2659,(R Z6470 u104 104),Z2659,Z2659⟩,⟨Z3428,Z7588,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3719,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1114 86),Z4652,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1936,Z5737,Z1936,Z1936⟩,⟨(R u53 Z2821 53),Z6793,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3966,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1328,(R (R Z5273 u87 87) u106 106),Z1328,Z1328⟩,⟨(R u111 Z2216 111),Z5871,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z2999,Z7042,Z2999,Z2999⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4316,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1498,Z5425,Z1498,Z1498⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6298,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R u111 Z3247 111),Z7434,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z873,Z4510,Z873,Z873⟩,⟨Z1735,Z5561,Z1735,Z1735⟩,⟨(R Z2692 u60 60),(R Z6530 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3498,(R Z7659 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,Z7733,(R u65 Z20 65)⟩,⟨Z940,(R Z4560 u106 106),Z940,Z940⟩,⟨Z1805,(R Z5663 u106 106),Z1805,Z1805⟩,⟨(R u53 Z2729 53),(R Z6577 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3789,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1146,Z4702,Z1146,Z1146⟩,⟨(R Z2003 u47 47),(R Z5775 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2906 u104 104),(R Z6855 u64 64),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4224 u87 87),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1369,(R Z5312 u87 87),Z1369,Z1369⟩,⟨(R Z2267 u60 60),Z6061,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3086 124),(R Z7131 u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4373,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1557 32),Z5475,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2560,Z6368,Z2560,Z2560⟩,⟨Z3341,Z7490,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3617,Z7774,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R Z4584 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),Z5681,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),(R Z6666 u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u86 Z264 86),Z3830,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 Z1265 121),(R Z5200 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2046,Z5817,Z2046,Z2046⟩,⟨(R u121 Z2931 121),Z6934,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z546,Z4258,Z546,Z546⟩,⟨(R u32 Z1395 32),Z5356,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2346 u110 110),Z6142,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u124 Z3102 124),(R Z7201 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u79 Z743 79),Z4414,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1611 32),Z5505,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2609,Z6418,Z2609,Z2609⟩,⟨Z3386,Z7539,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3683,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u53 Z1039 53),Z4629,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1907 117),(R Z5709 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6740,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3880,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1310,(R Z5234 u87 87),Z1310,Z1310⟩,⟨Z2145,Z5845,Z2145,Z2145⟩,⟨(R u57 Z2951 57),Z6996,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4290,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1452,Z5398,Z1452,Z1452⟩,⟨(R u111 Z2433 111),Z6226,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R Z3205 u110 110),Z7403,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4486,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u65 Z1689 65),Z5541,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,(R Z6490 u64 64),Z2663,Z2663⟩,⟨Z3445,Z7605,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3727,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1118 86),Z4660,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1947,Z5752,Z1947,Z1947⟩,⟨(R u117 Z2835 117),Z6799,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4192 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1335,(R Z5281 u87 87),Z1335,Z1335⟩,⟨(R u111 Z2222 111),Z5958,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3013 57),(R Z7076 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4329 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1504 32),Z5445,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 Z2467 46),Z6310,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3292,Z7439,Z3292,Z3292⟩⟩,⟨⟨(R u86 Z891 86),Z4524,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1750,Z5567,Z1750,Z1750⟩,⟨Z2698,Z6537,Z2698,Z2698⟩,⟨Z3506,(R Z7666 u64 64),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,(R Z7681 u64 64),(R u1 Z5 1)⟩,⟨(R u86 Z903 86),Z4540,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1764 u106 106),Z5576,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u124 Z2706 124),(R Z6545 u104 104),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z171 68),Z3739,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1126 86),Z4670,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z1973 u104 104),(R Z5761 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2878,(R Z6823 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),(R Z4206 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,(R Z5290 u87 87),Z1340,Z1340⟩,⟨Z2230,Z5989,Z2230,Z2230⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7085,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z679 78),Z4342,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1532 78),Z5453,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u111 Z2490 111),(R Z6326 u104 104),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨(R u124 Z3307 124),(R Z7452 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,(R Z7740 u64 64),(R u65 Z27 65)⟩,⟨(R Z966 u87 87),(R Z4566 u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1816,(R Z5668 u106 106),Z1816,Z1816⟩,⟨(R u117 Z2738 117),Z6602,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3800,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1187 32),Z4714,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2031,(R Z5782 u106 106),Z2031,Z2031⟩,⟨(R Z2911 u104 104),(R (R Z6873 u64 64) u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4234 u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1377,Z5326,Z1377,Z1377⟩,⟨(R u124 Z2285 124),(R Z6100 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3091 124),Z7143,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4382 u106 106),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1566,Z5487,Z1566,Z1566⟩,⟨Z2580,(R Z6379 u104 104),Z2580,Z2580⟩,⟨Z3357,(R Z7500 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3633,(R Z7796 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),Z4608,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),Z5688,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),(R Z6686 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z291,Z3841,Z291,Z291⟩,⟨(R u121 Z1276 121),(R Z5210 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2056,Z5824,Z2056,Z2056⟩,⟨(R u121 Z2936 121),Z6951,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4273 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1418 u60 60),(R Z5374 u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u46 Z2354 46),(R Z6166 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7256 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z748 79),Z4470,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1620 32),Z5524,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2623,Z6442,Z2623,Z2623⟩,⟨Z3417,Z7568,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3691,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),Z4641,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1917 117),Z5721,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2808 53),Z6756,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3885,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1316,(R Z5259 u87 87),Z1316,Z1316⟩,⟨(R u46 Z2154 46),Z5855,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2956 57),Z7014,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z599,Z4305,Z599,Z599⟩,⟨Z1470,Z5407,Z1470,Z1470⟩,⟨(R u111 Z2438 111),Z6250,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3211,Z7418,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z825 1),Z4496,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),(R Z5547 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,Z6498,Z2670,Z2670⟩,⟨Z3472,Z7633,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3566,Z7697,(R u1 Z11 1)⟩,⟨Z922,Z4548,Z922,Z922⟩,⟨Z1777,Z5586,Z1777,Z1777⟩,⟨Z2715,Z6561,Z2715,Z2715⟩⟩,⟨⟨Z175,Z3763,Z175,Z175⟩,⟨Z1132,Z4680,Z1132,Z1132⟩,⟨Z1977,(R Z5766 u106 106),Z1977,Z1977⟩,⟨(R Z2884 u64 64),(R Z6838 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4211 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1347,(R Z5297 u87 87),Z1347,Z1347⟩,⟨Z2235,(R Z6006 u104 104),Z2235,Z2235⟩,⟨(R u121 Z3038 121),(R Z7094 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4352,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5465 u106 106),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6348 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3319,Z7463,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R Z7754 u104 104),(R u65 Z31 65)⟩,⟨Z970,(R Z4570 u106 106),Z970,Z970⟩,⟨(R u4 Z1825 4),Z5673,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R Z6626 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3808,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1221 86),Z4729,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2035,Z5794,Z2035,Z2035⟩,⟨(R u57 Z2919 57),Z6899,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4246 u87 87),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1388,Z5333,Z1388,Z1388⟩,⟨(R u46 Z2302 46),Z6126,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u124 Z3095 124),Z7150,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u79 Z736 79),Z4392,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1592,Z5492,Z1592,Z1592⟩,⟨Z2584,(R Z6400 u64 64),Z2584,Z2584⟩,⟨Z3375,Z7514,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3642,(R (R Z7807 u64 64) u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),Z4620,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨(R u53 Z2761 53),Z6717,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z304,Z3868,Z304,Z304⟩,⟨Z1282,(R Z5220 u87 87),Z1282,Z1282⟩,⟨(R u57 Z2095 57),Z5833,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),(R Z6965 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4278,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 Z1429 124),(R Z5381 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u46 Z2362 46),Z6182,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7342 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4476 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5528,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2646,Z6453,Z2646,Z2646⟩,⟨Z3424,Z7580,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3710,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1105 86),Z4646,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u46 Z1929 46),Z5732,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u53 Z2818 53),Z6785,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3934 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1322,(R Z5267 u87 87),Z1322,Z1322⟩,⟨(R Z2210 u47 47),Z5862,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2977 121),(R Z7030 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4310,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1495,Z5414,Z1495,Z1495⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6260,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7425,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4506,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,Z5557,Z1726,Z1726⟩,⟨Z2679,(R Z6509 u104 104),Z2679,Z2679⟩,⟨Z3491,Z7643,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R Z7718 u104 104),(R u1 Z15 1)⟩,⟨Z930,(R Z4556 u106 106),Z930,Z930⟩,⟨Z1789,Z5657,Z1789,Z1789⟩,⟨(R u53 Z2725 53),(R Z6567 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3784,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1137,Z4690,Z1137,Z1137⟩,⟨(R Z1998 u47 47),(R Z5770 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2894,(R Z6847 u64 64),Z2894,Z2894⟩⟩,⟨⟨Z440,(R (R Z4216 u87 87) u106 106),Z440,Z440⟩,⟨Z1363,(R Z5305 u87 87),Z1363,Z1363⟩,⟨Z2246,(R Z6028 u64 64),Z2246,Z2246⟩,⟨(R u124 Z3083 124),(R Z7117 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4364,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1553,(R Z5471 u106 106),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6361,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3333,(R (R Z7478 u64 64) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R Z7768 u64 64),Z35⟩,⟨(R u4 Z980 4),(R Z4576 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),Z5678,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),(R Z6650 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u86 Z257 86),Z3827,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u57 Z1239 57),(R Z5196 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2040,Z5810,Z2040,Z2040⟩,⟨(R u57 Z2928 57),(R Z6916 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z531 79),Z4254,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1392,(R Z5353 u106 106),Z1392,Z1392⟩,⟨(R u111 Z2334 111),Z6136,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u124 Z3099 124),(R Z7196 u104 104),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4406,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u32 Z1607 32),Z5498,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2602,Z6410,Z2602,Z2602⟩,⟨Z3382,Z7531,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3651,(R (R Z7836 u64 64) u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),Z4625,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1900 117),Z5703,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6733,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,⟨Z1300,(R Z5227 u87 87),Z1300,Z1300⟩,⟨(R u121 Z2126 121),Z5839,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2944 121),(R Z6981 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4284,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1441 u96 96),Z5393,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u111 Z2429 111),Z6202,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R u46 Z3175 46),(R Z7369 u64 64),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4481,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1659,Z5535,Z1659,Z1659⟩,⟨Z2660,Z6474,Z2660,Z2660⟩,⟨Z3430,(R Z7596 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3721,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1115 86),Z4654,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1937,Z5741,Z1937,Z1937⟩,⟨(R u53 Z2822 53),Z6794,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3967,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1329,(R (R Z5275 u87 87) u106 106),Z1329,Z1329⟩,⟨Z2219,Z5914,Z2219,Z2219⟩,⟨(R u57 Z3010 57),Z7048,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4322,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1499,Z5429,Z1499,Z1499⟩,⟨(R u111 Z2448 111),Z6302,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R u111 Z3256 111),Z7435,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z879,Z4512,Z879,Z879⟩,⟨Z1736,Z5562,Z1736,Z1736⟩,⟨Z2693,(R Z6532 u64 64),Z2693,Z2693⟩,⟨Z3500,Z7660,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,Z7734,(R u65 Z22 65)⟩,⟨Z941,(R Z4561 u106 106),Z941,Z941⟩,⟨Z1808,(R Z5664 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2732 53),(R Z6578 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3792,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1151,Z4704,Z1151,Z1151⟩,⟨(R u111 Z2020 111),(R Z5777 u106 106),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2907,Z6856,Z2907,Z2907⟩⟩,⟨⟨(R Z462 u14 14),(R Z4226 u87 87),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1370,Z5315,Z1370,Z1370⟩,⟨(R Z2268 u60 60),Z6070,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3087 124),Z7132,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4374,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1558 32),Z5479,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2573,Z6370,Z2573,Z2573⟩,⟨Z3351,Z7492,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3619,(R Z7775 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R Z4585 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z5683,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R (R Z6669 u64 64) u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3833,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u121 Z1268 121),(R Z5201 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2050,Z5819,Z2050,Z2050⟩,⟨(R u121 Z2932 121),Z6938,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4266,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1396,Z5359,Z1396,Z1396⟩,⟨(R u46 Z2349 46),(R Z6145 u104 104),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u124 Z3103 124),(R Z7237 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4415,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u32 Z1612 32),Z5508,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2610,Z6422,Z2610,Z2610⟩,⟨Z3390,(R Z7540 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3684,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u53 Z1041 53),Z4630,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1909 117),(R Z5710 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2787 117),(R Z6742 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3881,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1311,(R (R Z5248 u87 87) u106 106),Z1311,Z1311⟩,⟨(R u46 Z2147 46),Z5846,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2952 57),(R Z7000 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4291,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1453,Z5399,Z1453,Z1453⟩,⟨(R u111 (R u79 Z2434 79) 111),(R Z6230 u64 64),(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3206,(R Z7405 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z797 78),Z4488,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1692 65),(R Z5543 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,(R Z6491 u64 64),Z2665,Z2665⟩,⟨Z3446,(R Z7606 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3729,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1119 86),Z4665,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1957,(R Z5753 u106 106),Z1957,Z1957⟩,⟨(R u117 Z2843 117),(R Z6800 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4194 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,(R Z5283 u87 87),Z1336,Z1336⟩,⟨Z2224,Z5970,Z2224,Z2224⟩,⟨(R u57 Z3014 57),Z7077,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4330 u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1507,Z5446,Z1507,Z1507⟩,⟨(R u46 Z2469 46),Z6314,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R u124 Z3295 124),(R Z7443 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u86 Z895 86),Z4526,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1760 u106 106),Z5568,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u124 Z2700 124),Z6538,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3536,(R Z7672 u64 64),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R Z7687 u64 64),(R u1 Z7 1)⟩,⟨(R u86 Z908 86),Z4545,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1765,Z5579,Z1765,Z1765⟩,⟨(R u124 Z2707 124),(R Z6546 u104 104),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z172 68),Z3741,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1127 86),Z4671,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5762 u106 106),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z2880 u64 64),(R Z6828 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4208 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5291 u87 87),Z1341,Z1341⟩,⟨(R u111 Z2232 111),Z5994,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7087,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z680 78),Z4344,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5457,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2499,Z6330,Z2499,Z2499⟩,⟨(R Z3314 u96 96),Z7453,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R Z7747 u64 64),(R u65 Z28 65)⟩,⟨Z967,(R Z4567 u106 106),Z967,Z967⟩,⟨Z1817,(R Z5670 u106 106),Z1817,Z1817⟩,⟨(R u117 Z2739 117),(R Z6606 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3801,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1191 32),Z4716,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2032,(R Z5784 u106 106),Z2032,Z2032⟩,⟨(R u57 Z2914 57),Z6876,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z493,(R Z4236 u87 87),Z493,Z493⟩,⟨Z1381,Z5328,Z1381,Z1381⟩,⟨(R u124 Z2287 124),Z6110,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3092 124),(R Z7144 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4384 u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1568,Z5488,Z1568,Z1568⟩,⟨Z2581,Z6382,Z2581,Z2581⟩,⟨Z3359,Z7504,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3635,(R Z7797 u104 104),Z88⟩,⟨(R u68 Z1004 68),Z4613,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z5689,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2756 53),(R Z6688 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z297,Z3854,Z297,Z297⟩,⟨(R u121 Z1277 121),(R Z5214 u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z5826,Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R Z6953 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4274 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1422,(R Z5375 u106 106),Z1422,Z1422⟩,⟨(R u46 Z2356 46),(R Z6168 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7264 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4472,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u32 Z1623 32),Z5525,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2634,(R Z6446 u64 64),Z2634,Z2634⟩,⟨Z3418,Z7576,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3692,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),Z4642,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,Z5723,Z1924,Z1924⟩,⟨(R u53 Z2809 53),(R Z6763 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3886,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1317,(R Z5261 u87 87),Z1317,Z1317⟩,⟨Z2160,Z5856,Z2160,Z2160⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7015 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4306,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1471,Z5410,Z1471,Z1471⟩,⟨(R u111 Z2439 111),Z6253,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7422 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4498,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R Z5549 u106 106),Z1706,Z1706⟩,⟨Z2672,Z6500,Z2672,Z2672⟩,⟨Z3475,Z7634,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R Z7704 u64 64),(R u1 Z12 1)⟩,⟨Z924,Z4550,Z924,Z924⟩,⟨Z1782,(R Z5653 u106 106),Z1782,Z1782⟩,⟨(R u53 Z2721 53),Z6562,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3775,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,Z4685,Z1134,Z1134⟩,⟨Z1981,(R Z5767 u106 106),Z1981,Z1981⟩,⟨(R Z2885 u64 64),Z6839,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4212 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1349,(R Z5301 u87 87),Z1349,Z1349⟩,⟨Z2239,Z6010,Z2239,Z2239⟩,⟨(R u121 Z3039 121),Z7110,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4356,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u86 Z1544 86),(R Z5466 u106 106),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6350,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3321,Z7469,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R (R Z7758 u64 64) u104 104),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z4572 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),Z5674,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),(R Z6628 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3809,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u86 Z1224 86),Z4730,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2036,Z5798,Z2036,Z2036⟩,⟨(R u57 Z2920 57),(R Z6900 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z517,(R Z4248 u87 87),Z517,Z517⟩,⟨Z1389,Z5334,Z1389,Z1389⟩,⟨(R u46 Z2304 46),Z6129,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u124 Z3096 124),(R Z7151 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u79 Z737 79),Z4398,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u79 Z1595 79),Z5493,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2585,Z6402,Z2585,Z2585⟩,⟨Z3376,Z7520,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3644,(R Z7817 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),Z4621,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),Z5696,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2780 117),Z6723,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z309 79),Z3873,(R u79 Z309 79),(R u79 Z309 79)⟩,⟨Z1288,(R Z5221 u87 87),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z5834,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2941 121),(R Z6970 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4280,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1430 124),Z5388,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u46 Z2365 46),Z6190,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7352 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z758,Z4477,Z758,Z758⟩,⟨(R (R u32 Z1630 32) u64 64),Z5530,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2649,Z6454,Z2649,Z2649⟩,⟨Z3425,Z7586,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3716,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1108 86),Z4648,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1931,Z5734,Z1931,Z1931⟩,⟨(R u53 Z2819 53),(R Z6787 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3942,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1325,(R (R Z5269 u87 87) u106 106),Z1325,Z1325⟩,⟨(R Z2212 u47 47),Z5864,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2979 121),(R Z7036 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4312,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1496,Z5417,Z1496,Z1496⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6262,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R Z3237 u47 47),(R Z7428 u104 104),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z859,Z4507,Z859,Z859⟩,⟨Z1729,Z5559,Z1729,Z1729⟩,⟨(R Z2690 u60 60),Z6514,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3493,Z7647,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,(R (R Z7722 u64 64) u104 104),(R u1 Z16 1)⟩,⟨Z935,(R Z4557 u106 106),Z935,Z935⟩,⟨Z1797,Z5661,Z1797,Z1797⟩,⟨(R u53 Z2726 53),(R Z6568 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3786,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1141,Z4692,Z1141,Z1141⟩,⟨Z2000,(R Z5772 u106 106),Z2000,Z2000⟩,⟨Z2900,Z6848,Z2900,Z2900⟩⟩,⟨⟨Z450,(R Z4220 u87 87),Z450,Z450⟩,⟨Z1364,(R Z5308 u87 87),Z1364,Z1364⟩,⟨Z2247,Z6042,Z2247,Z2247⟩,⟨(R u124 Z3084 124),Z7128,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z695 78),Z4366,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1554 32),(R Z5472 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6362,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3337,Z7481,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3615,(R Z7770 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R Z4581 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z5679,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),(R Z6652 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3828,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u57 Z1242 57),(R Z5197 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2044,Z5812,Z2044,Z2044⟩,⟨(R u57 Z2929 57),(R Z6931 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z538 79),Z4256,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1393,Z5354,Z1393,Z1393⟩,⟨(R u111 Z2336 111),Z6138,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u124 Z3100 124),Z7197,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4408,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u32 Z1608 32),Z5502,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2607,Z6414,Z2607,Z2607⟩,⟨Z3384,(R Z7533 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3674,(R (R Z7842 u64 64) u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,Z4626,Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z5704,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),Z6734,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3877,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,(R Z5228 u87 87),Z1302,Z1302⟩,⟨(R u121 Z2128 121),Z5841,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2945 121),(R Z6991 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4286,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,Z5395,Z1447,Z1447⟩,⟨(R u111 Z2430 111),Z6206,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R Z3180 u64 64),(R Z7382 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4482,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u1 Z1663 1),Z5538,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,Z6486,Z2661,Z2661⟩,⟨Z3441,Z7597,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3725,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1116 86),Z4656,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u46 Z1939 46),Z5745,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2833 117),Z6797,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z384 u104 104),Z3970,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1330,(R (R Z5276 u87 87) u106 106),Z1330,Z1330⟩,⟨(R u111 Z2220 111),Z5923,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3011 57),Z7071,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4324,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1500,Z5430,Z1500,Z1500⟩,⟨Z2454,Z6306,Z2454,Z2454⟩,⟨Z3259,Z7436,Z3259,Z3259⟩⟩,⟨⟨(R Z885 u22 22),(R Z4514 u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1738,Z5564,Z1738,Z1738⟩,⟨(R u124 Z2694 124),Z6533,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3501,(R Z7661 u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R Z7735 u104 104),(R u65 Z23 65)⟩,⟨Z943,(R Z4562 u106 106),Z943,Z943⟩,⟨Z1813,(R Z5665 u106 106),Z1813,Z1813⟩,⟨(R u53 Z2735 53),Z6582,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3794,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1153,Z4706,Z1153,Z1153⟩,⟨(R u111 Z2021 111),(R Z5778 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2908 u104 104),(R Z6862 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4228 u87 87),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1372,Z5320,Z1372,Z1372⟩,⟨(R u124 Z2274 124),(R Z6077 u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3088 124),Z7135,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4376,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1560 32),Z5481,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2576,Z6374,Z2576,Z2576⟩,⟨Z3352,Z7493,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3620,(R Z7781 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R Z4586 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z5685,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),(R (R Z6670 u64 64) u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3835,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1270 121),(R Z5206 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2052,Z5821,Z2052,Z2052⟩,⟨(R u121 Z2933 121),(R Z6940 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4268,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1399 32),Z5361,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u46 Z2350 46),Z6150,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u124 Z3104 124),Z7248,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u79 Z745 79),Z4416,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1614 32),Z5521,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2611,(R Z6425 u104 104),Z2611,Z2611⟩,⟨Z3412,Z7544,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3686,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4632,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1911 117),(R Z5713 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6746,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3882,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1312,(R Z5249 u87 87),Z1312,Z1312⟩,⟨(R u46 Z2148 46),Z5848,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u57 Z2953 57),(R Z7008 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4292,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1464,Z5401,Z1464,Z1464⟩,⟨(R u111 Z2435 111),(R Z6232 u64 64),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R Z3207 u110 110),Z7406,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u78 Z799 78),Z4490,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1694 65),(R Z5544 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,(R Z6492 u64 64),Z2666,Z2666⟩,⟨Z3469,(R Z7611 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3730,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1123 86),Z4666,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1969,(R Z5757 u106 106),Z1969,Z1969⟩,⟨(R u117 Z2844 117),Z6804,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4196 u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,(R Z5285 u87 87),Z1337,Z1337⟩,⟨Z2225,Z5974,Z2225,Z2225⟩,⟨(R u57 Z3015 57),Z7080,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4336,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1513 32),Z5447,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2472,Z6318,Z2472,Z2472⟩,⟨(R u124 Z3296 124),Z7444,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u86 Z897 86),Z4532,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1761,Z5570,Z1761,Z1761⟩,⟨(R u124 Z2701 124),Z6539,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3538,(R Z7673 u104 104),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,Z7688,(R u1 Z8 1)⟩,⟨Z914,Z4546,Z914,Z914⟩,⟨Z1770,Z5582,Z1770,Z1770⟩,⟨(R u124 Z2709 124),Z6549,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z173 68),Z3749,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1128 86),Z4674,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z1975 u110 110),(R Z5763 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2881 u64 64),Z6831,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4209 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1344,(R Z5292 u87 87),Z1344,Z1344⟩,⟨(R u111 Z2233 111),Z5998,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z3036 121),Z7088,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4346,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u86 Z1535 86),Z5458,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2506 u104 104) u110 110),Z6342,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3317,(R Z7460 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,Z7749,(R u65 Z29 65)⟩,⟨(R Z968 u87 87),(R Z4568 u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1818,(R Z5671 u106 106),Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z6610,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,Z3803,Z225,Z225⟩,⟨(R u32 Z1202 32),Z4718,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2033,(R Z5785 u106 106),Z2033,Z2033⟩,⟨(R u57 Z2916 57),Z6887,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z503,(R Z4238 u87 87),Z503,Z503⟩,⟨Z1384,(R Z5330 u106 106),Z1384,Z1384⟩,⟨(R Z2290 u106 106),Z6114,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3093 124),(R Z7146 u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u79 Z734 79),Z4389,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1571,Z5489,Z1571,Z1571⟩,⟨Z2582,Z6394,Z2582,Z2582⟩,⟨Z3372,(R Z7506 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3639,Z7801,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),Z4614,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),Z5691,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),(R Z6710 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3861,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1279 121),(R Z5215 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z5827,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2938 121),(R Z6958 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4275 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1423,(R Z5378 u106 106),Z1423,Z1423⟩,⟨(R u46 Z2359 46),Z6174,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7277 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4473 u106 106),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u32 Z1627 32),Z5526,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2635,(R Z6448 u64 64),Z2635,Z2635⟩,⟨Z3420,(R Z7577 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3696,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1103 86),Z4644,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1925,Z5725,Z1925,Z1925⟩,⟨(R u53 Z2810 53),Z6779,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3910,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1319,(R Z5264 u87 87),Z1319,Z1319⟩,⟨Z2189,Z5858,Z2189,Z2189⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7021 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4307,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1473,Z5411,Z1473,Z1473⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6254,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R Z3233 u64 64),Z7423,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4500,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5550 u106 106),Z1712,Z1712⟩,⟨Z2673,Z6502,Z2673,Z2673⟩,⟨Z3488,(R Z7637 u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3570,(R Z7706 u104 104),(R u1 Z13 1)⟩,⟨Z926,Z4552,Z926,Z926⟩,⟨Z1787,Z5654,Z1787,Z1787⟩,⟨(R u53 Z2722 53),(R Z6565 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3778,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,Z4686,Z1135,Z1135⟩,⟨Z1984,(R Z5768 u106 106),Z1984,Z1984⟩,⟨Z2890,Z6840,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4213 u87 87) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1350,(R Z5302 u87 87),Z1350,Z1350⟩,⟨Z2242,Z6022,Z2242,Z2242⟩,⟨(R u121 Z3040 121),(R Z7112 u104 104),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4361,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1545 78),(R Z5467 u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6354,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3323,(R Z7473 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3603,Z7761,(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z4573 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),Z5675,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),(R Z6630 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3823,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R (R Z1233 u87 87) u96 96),Z4731,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2038,Z5800,Z2038,Z2038⟩,⟨(R u57 Z2922 57),Z6902,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z522,(R Z4250 u87 87),Z522,Z522⟩,⟨Z1390,Z5338,Z1390,Z1390⟩,⟨(R Z2321 u47 47),Z6130,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u124 Z3097 124),(R Z7172 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4400,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u79 Z1598 79),Z5495,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2599,Z6406,Z2599,Z2599⟩,⟨Z3378,(R Z7521 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3645,(R Z7821 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z4622,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),Z5697,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2781 117),(R Z6725 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3874,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1296,(R Z5223 u87 87),Z1296,Z1296⟩,⟨(R u121 Z2123 121),Z5837,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),Z6972,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4281,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u124 Z1435 124),Z5390,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 (R Z2372 u14 14) 46),Z6193,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7353,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u32 Z777 32),Z4479,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5531,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2658,Z6462,Z2658,Z2658⟩,⟨Z3427,(R Z7587 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3718,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1113 86),Z4650,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u46 Z1935 46),Z5736,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2820 53),Z6791,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3958,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1326,(R (R Z5270 u87 87) u106 106),Z1326,Z1326⟩,⟨(R Z2215 u47 47),Z5868,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2981 121),Z7038,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4314,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1497,Z5424,Z1497,Z1497⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6294,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R u111 Z3245 111),(R Z7433 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z864,Z4508,Z864,Z864⟩,⟨Z1734,Z5560,Z1734,Z1734⟩,⟨(R Z2691 u60 60),Z6526,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3495,(R Z7651 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R Z7732 u64 64),(R u1 Z18 1)⟩,⟨Z938,(R Z4558 u106 106),Z938,Z938⟩,⟨Z1803,Z5662,Z1803,Z1803⟩,⟨(R u53 Z2728 53),Z6570,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3787,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1143,Z4701,Z1143,Z1143⟩,⟨(R Z2001 u47 47),(R Z5773 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2903,Z6851,Z2903,Z2903⟩⟩,⟨⟨Z456,(R Z4222 u87 87),Z456,Z456⟩,⟨Z1368,(R Z5309 u87 87),Z1368,Z1368⟩,⟨Z2264,Z6050,Z2264,Z2264⟩,⟨(R u124 Z3085 124),Z7129,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z699 78),Z4368,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1555 32),Z5474,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6366,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3339,(R Z7482 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3616,Z7771,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R Z4582 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),Z5680,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),(R Z6654 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3829,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1248 57),(R (R Z5198 u87 87) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2045,Z5816,Z2045,Z2045⟩,⟨(R u121 Z2930 121),Z6932,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z543,Z4257,Z543,Z543⟩,⟨Z1394,Z5355,Z1394,Z1394⟩,⟨Z2339,Z6139,Z2339,Z2339⟩,⟨(R u124 Z3101 124),Z7200,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z742 79),Z4413,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1609 32),Z5504,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2608,Z6416,Z2608,Z2608⟩,⟨Z3385,(R Z7538 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3682,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),Z4628,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),Z5707,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2785 117),Z6736,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3879,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1305,(R Z5233 u87 87),Z1305,Z1305⟩,⟨(R Z2131 u106 106),Z5842,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2946,Z6992,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z583 68),Z4288,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1450,Z5396,Z1450,Z1450⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6214,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3197,(R (R Z7387 u64 64) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4484,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1680,Z5540,Z1680,Z1680⟩,⟨Z2662,(R Z6489 u64 64),Z2662,Z2662⟩,⟨Z3443,(R Z7604 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3726,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1117 86),Z4658,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u46 Z1942 46),Z5748,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2834 117),Z6798,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z387,(R Z4190 u87 87),Z387,Z387⟩,⟨Z1331,(R Z5278 u87 87),Z1331,Z1331⟩,⟨(R u111 Z2221 111),Z5954,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3012 57),Z7074,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4328,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1501 32),(R Z5444 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2465 46),Z6309,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R u124 Z3291 124),(R Z7438 u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z888,Z4520,Z888,Z888⟩,⟨Z1744,Z5565,Z1744,Z1744⟩,⟨(R u124 Z2697 124),Z6534,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3505,Z7662,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3586,Z7736,(R u65 Z25 65)⟩,⟨Z958,(R Z4564 u106 106),Z958,Z958⟩,⟨Z1814,(R Z5666 u106 106),Z1814,Z1814⟩,⟨(R u53 Z2736 53),(R Z6598 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3795,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1154,Z4708,Z1154,Z1154⟩,⟨Z2022,(R Z5779 u106 106),Z2022,Z2022⟩,⟨(R Z2909 u104 104),(R Z6868 u64 64),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4230 u87 87),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1373,Z5321,Z1373,Z1373⟩,⟨(R u124 Z2276 124),(R Z6078 u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3089 124),(R Z7136 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4380,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1562 32),Z5484,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2577,(R Z6377 u104 104),Z2577,Z2577⟩,⟨Z3353,Z7494,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3627,(R (R Z7786 u64 64) u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R Z4588 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),Z5686,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,(R (R Z6672 u64 64) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3837,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u121 Z1271 121),(R Z5207 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2053,Z5822,Z2053,Z2053⟩,⟨(R u121 Z2934 121),Z6941,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4270,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1405 32),Z5362,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u46 Z2351 46),Z6162,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3105,(R Z7251 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4418,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u32 Z1617 32),(R Z5522 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2613,(R Z6426 u104 104),Z2613,Z2613⟩,⟨Z3413,(R Z7545 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3689,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4634,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1913 117),(R Z5715 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6747 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3883,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1313,(R Z5256 u87 87),Z1313,Z1313⟩,⟨(R u46 Z2149 46),Z5849,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2954 57),Z7009,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4296,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1468,Z5402,Z1468,Z1468⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6234,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨(R Z3208 u110 110),Z7409,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z811,Z4492,Z811,Z811⟩,⟨(R u65 Z1698 65),(R Z5545 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,Z6493,Z2667,Z2667⟩,⟨Z3470,(R Z7617 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3732,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1124 86),Z4667,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5759 u106 106),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R Z2857 u87 87),(R Z6805 u64 64),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4198 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R Z5287 u87 87),Z1338,Z1338⟩,⟨(R u111 Z2226 111),Z5975,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7081 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u79 Z640 79),Z4338,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R Z1525 u14 14) u22 22),Z5450,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u111 Z2486 111),Z6319,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨(R u124 Z3301 124),(R Z7447 u104 104),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z899,Z4536,Z899,Z899⟩,⟨(R Z1762 u106 106),Z5571,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2703 124),Z6541,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3539,(R Z7676 u104 104),Z3539,Z3539⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33663 ok33663)
