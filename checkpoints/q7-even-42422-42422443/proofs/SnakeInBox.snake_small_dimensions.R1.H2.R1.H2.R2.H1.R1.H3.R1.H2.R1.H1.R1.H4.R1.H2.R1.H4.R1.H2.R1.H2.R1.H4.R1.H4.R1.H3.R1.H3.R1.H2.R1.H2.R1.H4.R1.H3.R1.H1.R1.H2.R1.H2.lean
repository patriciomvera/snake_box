import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s30020 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3490139) (lf 90119) (lf 90119)) (node (lf 8191210140077751713934) (lf 1026919677798498356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217785703672605851654) (lf 140754334302278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1126030763894587562) (lf 122058542121022) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 1006739467) (lf 86870479077406) (lf 1006739467) (lf 1006739467)) (node (lf 15637815465) (lf 9298276008120105762874) (lf 15637815465) (lf 15637815465)) (node (lf 12322920481182758551566) (lf 999900281875922958) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16712114357)) (node (node (lf 7674638256168252850316) (lf 1117004866834595916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148170915) (lf 124803965747212) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 1153030366324899862) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140754468946164)) (node (node (lf 10404369013426501148690) (lf 9297996769550045495326) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1024059) (lf 1022424878290599968) (lf 1024059) (lf 1024059)) (node (lf 1859747) (lf 1153025969217847332) (lf 1859747) (lf 1859747)) (lf 3408159))) (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 9150620987438333214772) (lf 11476967587) (lf 11476967587)) (node (lf 7047028805) (lf 17181925598) (lf 7047028805) (lf 7047028805)) (node (lf 17114718383) (lf 1153049061244076102) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887797105876965343236) (lf 1035923580867362862) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879620749) (lf 9372081008709192351820) (lf 11879620749) (lf 11879620749)) (node (lf 1728595) (lf 1153040261392826382) (lf 1728595) (lf 1728595)) (lf 16712130775)) (node (node (lf 10182836929063844724740) (lf 1035945571099918422) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098979476296319140) (lf 124809469083662) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136903762043081) (lf 1153022670011826202) (lf 136903762043081) (lf 136903762043081)) (lf 9408965512754617893054)) (node (node (lf 10805797005) (lf 6862999539014284247086) (lf 10805797005) (lf 10805797005)) (node (lf 17114325179) (lf 1044959919126413348) (lf 17114325179) (lf 17114325179)) (node (lf 135805324288199) (lf 140748629180454) (lf 135805324288199) (lf 135805324288199)) (lf 3309863))) (node (node (node (lf 122887) (lf 3424633) (lf 122887) (lf 122887)) (node (lf 56628003266595) (lf 981886979388588090) (lf 56628003266595) (lf 56628003266595)) (node (lf 5302231115) (lf 1153029266142167052) (lf 5302231115) (lf 5302231115)) (lf 958547)) (node (node (lf 81604190059559036492267526) (lf 1116991671687872519) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 1135026961187078234) (lf 105015240155303) (lf 105015240155303)) (node (lf 14161584277) (lf 1153035863748902932) (lf 14161584277) (lf 14161584277)) (lf 141303956299993)) (node (node (lf 10256777031044749778950) (lf 138547525812320) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16577454231) (lf 140752723279892) (lf 16577454231) (lf 16577454231)) (node (lf 1126021967331803290) (lf 7674638256163890004000) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3227913)) (node (node (lf 17044242358287) (lf 95663954706478) (lf 17044242358287) (lf 17044242358287)) (node (lf 466977) (lf 1022431476434206768) (lf 466977) (lf 466977)) (node (lf 66527500738601) (lf 999913478297354288) (lf 66527500738601) (lf 66527500738601)) (lf 3260741))) (node (node (node (lf 598041) (lf 3441023) (lf 598041) (lf 598041)) (node (lf 3825541159) (lf 8486484160886587736122) (lf 3825541159) (lf 3825541159)) (node (lf 51132458639373) (lf 7305604285601620901902) (lf 51132458639373) (lf 51132458639373)) (lf 2056403)) (node (node (lf 2214731789) (lf 1035930177937129530) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 9372081023002843512934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104419007622332438) (lf 1153009475603660822) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 9445854497302812229816)) (node (node (lf 10268893333) (lf 1144052852743716988) (lf 10268893333) (lf 10268893333)) (node (lf 16711622825) (lf 140754333909014) (lf 16711622825) (lf 16711622825)) (node (lf 139652943790238) (lf 1153025968949411872) (lf 139652943790238) (lf 139652943790238)) (lf 3178773)) (node (node (lf 122606352326799) (lf 7896044232040197341236) (lf 122606352326799) (lf 122606352326799)) (node (lf 11953940559313576148996) (lf 124809469476926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016041) (lf 936849883737489464) (lf 16712016041) (lf 16712016041)) (lf 3244369)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 2214846481) (lf 963869282746941492) (lf 2214846481) (lf 2214846481)) (node (lf 963880284776317062) (lf 1044959922079203408) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1957999) (lf 1153040265016705092) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 1134993975837704199) (lf 9597722763) (lf 9597722763)) (node (lf 10994520702000933650442) (lf 1135019264605536332) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535523156041) (lf 999903580410855438) (lf 44535523156041) (lf 44535523156041)) (lf 2007269)) (node (node (lf 1812127763) (lf 1144026464598868044) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 1022398488803180558) (lf 1466515) (lf 1466515)) (node (lf 53332287348809) (lf 1153040261929697302) (lf 53332287348809) (lf 53332287348809)) (lf 14093884496544902529086)) (node (node (lf 12550660251) (lf 9298077834343338311710) (lf 12550660251) (lf 12550660251)) (node (lf 4228341807) (lf 124805307924512) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 1153040262869221412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211553))) (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 10773132748219717271556) (lf 9372062981116543303732) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13490512069) (lf 1153003977374351372) (lf 13490512069) (lf 13490512069)) (node (lf 17248936113) (lf 140751447752784) (lf 17248936113) (lf 17248936113))) (node (node (lf 1155211) (lf 1135002771930857479) (lf 1155211) (lf 1155211)) (node (lf 11409850508) (lf 138546787385422) (lf 11409850508) (lf 11409850508)) (node (lf 6107586579) (lf 140752387686414) (lf 6107586579) (lf 6107586579)) (lf 2089207)) (node (node (lf 1220755) (lf 1026940570734198874) (lf 1220755) (lf 1220755)) (node (lf 1098979476296204436) (lf 1022399588717477908) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1117012018962432152) (lf 891797394789285914) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 17249050873)) (node (node (lf 87971266199692) (lf 7527109347266800336942) (lf 87971266199692) (lf 87971266199692)) (node (lf 12819226783) (lf 1022421580158320678) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394310) (lf 999900284157624368) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309873))) (node (node (node (lf 1171591) (lf 3187075) (lf 1171591) (lf 1171591)) (node (lf 10847144907794660253702) (lf 1116994970222968890) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758980291) (lf 140746884349964) (lf 13758980291) (lf 13758980291)) (lf 679987)) (node (node (lf 87420906365067) (lf 1144013270459334708) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221903) (lf 9298194960918998990938) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443285653) (lf 5903651740395191353366) (lf 16443285653) (lf 16443285653)) (lf 141303956283625)) (node (node (lf 14429708439) (lf 1117018059967332359) (lf 14429708439) (lf 14429708439)) (node (lf 1107989974287270038) (lf 1022407285433204758) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 68725987057755) (lf 7010591498306157215776) (lf 68725987057755) (lf 68725987057755)) (lf 3178765)) (node (node (lf 10551816850933027127318) (lf 9298122879135705120814) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1597507) (lf 140752723509296) (lf 1597507) (lf 1597507)) (node (lf 15638257893) (lf 122057602596912) (lf 15638257893) (lf 15638257893)) (lf 3211591))) (node (node (node (lf 1253511) (lf 98965106622469) (lf 1253511) (lf 1253511)) (node (lf 7046766629) (lf 1026922976333529146) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 7010483402019495477262) (lf 114912724082885) (lf 114912724082885)) (lf 1728691)) (node (node (lf 5436088337) (lf 1135009369739460666) (lf 5436088337) (lf 5436088337)) (node (lf 1369121227842846736) (lf 1022399588180606988) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610110881991) (lf 1153018271696814102) (lf 122610110881991) (lf 122610110881991)) (lf 1024123)) (node (node (lf 10805780629) (lf 9371729702649489375262) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424494424216) (lf 1022424877887946778) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332555735073) (lf 1153030366995988512) (lf 53332555735073) (lf 53332555735073)) (lf 3293461)) (node (node (lf 122606218076311) (lf 8486340042399976734772) (lf 122606218076311) (lf 122606218076311)) (node (lf 13758963909) (lf 1022431477776384068) (lf 13758963909) (lf 13758963909)) (node (lf 909387) (lf 122058139467832) (lf 909387) (lf 909387)) (lf 3424599)))) (node (node (node (node (lf 548899) (lf 3473761) (lf 548899) (lf 548899)) (node (lf 10625756950164884619280) (lf 9150566944242804670516) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1035945575395639430) (lf 140754334449752) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523735119) (lf 999913479773749318) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403045515) (lf 810743599498428462) (lf 10403045515) (lf 10403045515)) (node (lf 1400971) (lf 9371927886321861476428) (lf 1400971) (lf 1400971)) (node (lf 53331750412305) (lf 7674737325460087685134) (lf 53331750412305) (lf 53331750412305)) (lf 8523817079)) (node (node (lf 12013723795) (lf 125353386082382) (lf 12013723795) (lf 12013723795)) (node (lf 3825639461) (lf 1022408384407977998) (lf 3825639461) (lf 3825639461)) (node (lf 66526963769369) (lf 1153049058022850582) (lf 66526963769369) (lf 66526963769369)) (lf 141304358953183)) (node (node (lf 12550627467) (lf 9298122870339612098590) (lf 12550627467) (lf 12550627467)) (node (lf 8523341871) (lf 140754333990944) (lf 8523341871) (lf 8523341871)) (node (lf 9003056068993060733092) (lf 1153018272770555942) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195173))) (node (node (node (lf 172037) (lf 3506539) (lf 172037) (lf 172037)) (node (lf 15369281699) (lf 8043699252721969889338) (lf 15369281699) (lf 15369281699)) (node (lf 14027399365) (lf 7231916387398939181068) (lf 14027399365) (lf 14027399365)) (node (lf 15638077617) (lf 122060286951512) (lf 15638077617) (lf 15638077617))) (node (node (lf 13758505101) (lf 837768495797583924) (lf 13758505101) (lf 13758505101)) (node (lf 26941189316623) (lf 9150566962934502342742) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728659) (lf 7010483405318030360596) (lf 1728659) (lf 1728659)) (lf 2039929)) (node (node (lf 12147957909) (lf 1135026961187028997) (lf 12147957909) (lf 12147957909)) (node (lf 12819308695) (lf 1022413882368851988) (lf 12819308695) (lf 12819308695)) (node (lf 12765696388745191309338) (lf 140747823874074) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3260675)) (node (node (lf 10738630796) (lf 837765194645454894) (lf 10738630796) (lf 10738630796)) (node (lf 1144019321196232862) (lf 124805710577702) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076870067985174806694) (lf 855780692398161968) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309881))) (node (node (node (lf 139271) (lf 3416479) (lf 139271) (lf 139271)) (node (lf 15503532199) (lf 963872581281824826) (lf 15503532199) (lf 15503532199)) (node (lf 14698504331) (lf 5903633721598635327502) (lf 14698504331) (lf 14698504331)) (lf 2007267)) (node (node (lf 783705509597364358) (lf 963872580610506757) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015105872015) (lf 1135032458745249888) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098997070428668052) (lf 1153006177068728342) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 136905641238713)) (node (node (lf 3825410071) (lf 1144039658738401380) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 1022424877619511318) (lf 1515577) (lf 1515577)) (node (lf 1567320846287716428) (lf 1153022670414479392) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3293453)) (node (node (lf 88521357615255) (lf 1135002771931267118) (lf 88521357615255) (lf 88521357615255)) (node (lf 14161600707) (lf 1022425979412856888) (lf 14161600707) (lf 14161600707)) (node (lf 15638257833) (lf 7674701319752812838968) (lf 15638257833) (lf 15638257833)) (lf 3490125))) (node (node (node (lf 1253521) (lf 126452897726469) (lf 1253521) (lf 1253521)) (node (lf 11342766245) (lf 1144016568389992506) (lf 11342766245) (lf 11342766245)) (node (lf 114362968260748) (lf 8560009904213916385294) (lf 114362968260748) (lf 114362968260748)) (lf 8121131109)) (node (node (lf 11879456911) (lf 981896877879017548) (lf 11879456911) (lf 11879456911)) (node (lf 11879702673) (lf 1022408384273760268) (lf 11879702673) (lf 11879702673)) (node (lf 119311441649815) (lf 855766398747000854) (lf 119311441649815) (lf 119311441649815)) (lf 2072827)) (node (node (lf 14563942553) (lf 9297969747952281223198) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124557991190806554) (lf 124809469181978) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401323032608) (lf 999917875270189088) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3227927)) (node (node (lf 105014031999119) (lf 7896125296833490157620) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412634141899923931268) (lf 1044959921273897028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056431) (lf 7969885257028256448574) (lf 2056431) (lf 2056431)) (lf 3211609)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 1135006070466150452) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 17181925468) (lf 5973286983) (lf 5973286983)) (node (lf 2089199) (lf 122059078991942) (lf 2089199) (lf 2089199))) (node (node (lf 13624369291) (lf 95666571952174) (lf 13624369291) (lf 13624369291)) (node (lf 12550758563) (lf 1144026463994642508) (lf 12550758563) (lf 12550758563)) (node (lf 12396644407632368042000) (lf 936826793993306126) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 8523800663)) (node (node (lf 7748434236364146507923) (lf 139647037456462) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568007182266614972436) (lf 1022425976594284558) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12691900407449987383320) (lf 999887088541499418) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 140203773386943)) (node (node (lf 102815008776331) (lf 9298185920734395400222) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823216705567) (lf 1022424878559035428) (lf 69823216705567) (lf 69823216705567)) (node (lf 65427854647335) (lf 1153030367398641702) (lf 65427854647335) (lf 65427854647335)) (lf 3162407))) (node (node (node (lf 1220741) (lf 3424627) (lf 1220741) (lf 1220741)) (node (lf 15369412773) (lf 9150503897146556252218) (lf 15369412773) (lf 15369412773)) (node (lf 15638077641) (lf 7231952416195958210572) (lf 15638077641) (lf 15638077641)) (node (lf 130857454665904) (lf 17181687900) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 43432789811215) (lf 98965106982964) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637770711055) (lf 9298185951520720978006) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569923) (lf 7305766418486741418004) (lf 14698569923) (lf 14698569923)) (lf 13872496543863466033208)) (node (node (lf 47830836371475) (lf 125353386082400) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819259543) (lf 1022431474555158548) (lf 12819259543) (lf 12819259543)) (node (lf 122610245001371) (lf 7010510433512864399392) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 34636831121435) (lf 9297996778346138517550) (lf 34636831121435) (lf 34636831121435)) (node (lf 4228325425) (lf 140754334040102) (lf 4228325425) (lf 4228325425)) (node (lf 57731273498665) (lf 882802290162434096) (lf 57731273498665) (lf 57731273498665)) (lf 3522881))) (node (node (node (lf 598021) (lf 3539325) (lf 598021) (lf 598021)) (node (lf 8486285992611741450374) (lf 9298122885732774887482) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140421) (lf 999881590177972238) (lf 51132727140421) (lf 51132727140421)) (lf 2023651)) (node (node (lf 1140973581) (lf 102263641866298) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 9298194966416557129828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 7674566193072293806102) (lf 48934106488855) (lf 48934106488855)) (lf 141303956054201)) (node (node (lf 5972893717) (lf 1144040758250029158) (lf 5972893717) (lf 5972893717)) (node (lf 11511308765289616048152) (lf 124809469149206) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202699579551) (lf 7969849211738563002400) (lf 140202699579551) (lf 140202699579551)) (lf 3244303)) (node (node (lf 88521357582479) (lf 9298276001523035996206) (lf 88521357582479) (lf 88521357582479)) (node (lf 55530236715075) (lf 140752723574840) (lf 55530236715075) (lf 55530236715075)) (node (lf 15638241481) (lf 882806688208945208) (lf 15638241481) (lf 15638241481)) (lf 3490127))) (node (node (node (lf 1646745) (lf 918821194462494750) (lf 1646745) (lf 1646745)) (node (lf 11879653541) (lf 9371972912422530613306) (lf 11879653541) (lf 11879653541)) (node (lf 44535523106831) (lf 999890386271125518) (lf 44535523106831) (lf 44535523106831)) (lf 7852564533)) (node (node (lf 14026940557) (lf 1026932874152804428) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1022424876948422668) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 1153029266813255702) (lf 135804116066455) (lf 135804116066455)) (lf 2072701)) (node (node (lf 50031738740763) (lf 8043618172535514284062) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998013082) (lf 1022413883174158368) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843875) (lf 140752387833888) (lf 843875) (lf 843875)) (lf 3162395)) (node (node (lf 7010483411371519295630) (lf 9298077846437966217268) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 56630151012419) (lf 124807858061382) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859755) (lf 936853182272372798) (lf 1859755) (lf 1859755)) (lf 3359067))))) (node (node (node (node (node (lf 155655) (lf 3539291) (lf 155655) (lf 155655)) (node (lf 1318945) (lf 1035926877187457076) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 124808529150032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 140750239793214) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812045835) (lf 1026907585519583262) (lf 1812045835) (lf 1812045835)) (node (lf 15637881001) (lf 9372062984415078187066) (lf 15637881001) (lf 15637881001)) (node (lf 12322920481182758518798) (lf 1153022669206519822) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 16980549861)) (node (node (lf 1204243) (lf 1135019265209892940) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 124809469067276) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 936831192039817238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16980590836)) (node (node (lf 10404369013426501148682) (lf 9371783745845017919518) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389091381) (lf 1022425977802244128) (lf 8389091381) (lf 8389091381)) (node (lf 1876069) (lf 1153030367264423972) (lf 1876069) (lf 1876069)) (lf 3490079))) (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 9298194940028278063156) (lf 12013838499) (lf 12013838499)) (node (lf 5973352521) (lf 140753059471464) (lf 5973352521) (lf 5973352521)) (node (lf 17248936169) (lf 999917878491414608) (lf 17248936169) (lf 17248936169))) (node (node (lf 1207006482449645572) (lf 1116988373152940039) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11812552868) (lf 1117010363385823310) (lf 11812552868) (lf 11812552868)) (node (lf 6107619411) (lf 122055320895502) (lf 6107619411) (lf 6107619411)) (lf 2040055)) (node (node (lf 1243022086067363844) (lf 1135024762902249558) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1098979476296319124) (lf 1044959917650018318) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136903762043033) (lf 999903581216161818) (lf 136903762043033) (lf 136903762043033)) (lf 141304359002361)) (node (node (lf 10403094669) (lf 8043591159733843034158) (lf 10403094669) (lf 10403094669)) (node (lf 105015911243935) (lf 140752723410980) (lf 105015911243935) (lf 105015911243935)) (node (lf 128108608413863) (lf 140752387883046) (lf 128108608413863) (lf 128108608413863)) (lf 3326247))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 10846892702916925472774) (lf 102261024473146) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107537483) (lf 1153030365653811212) (lf 6107537483) (lf 6107537483)) (lf 974947)) (node (node (lf 81605370651179753903570950) (lf 1116991672695062580) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 1144034160576036954) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443449541) (lf 1153040261795479572) (lf 16443449541) (lf 16443449541)) (lf 141303956299961)) (node (node (lf 10256777031044682629126) (lf 139647037456480) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577257623) (lf 140754333892628) (lf 16577257623) (lf 16577257623)) (node (lf 1126020317460381850) (lf 792721501521838112) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3260681)) (node (node (lf 34636696870935) (lf 1035923578652573742) (lf 34636696870935) (lf 34636696870935)) (node (lf 401441) (lf 124806381666352) (lf 401441) (lf 401441)) (node (lf 13282128667113555558440) (lf 1153035865627951152) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3293509))) (node (node (node (lf 598057) (lf 3473791) (lf 598057) (lf 598057)) (node (lf 7046766631) (lf 9150566947541339553850) (lf 7046766631) (lf 7046766631)) (node (lf 59929625468941) (lf 999883789201260558) (lf 59929625468941) (lf 59929625468941)) (lf 2056371)) (node (node (lf 3288473613) (lf 1116994971229945914) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 9372081032898448162936) (lf 1450033) (lf 1450033)) (node (lf 122610110882003) (lf 999890386807996438) (lf 122610110882003) (lf 122610110882003)) (lf 9187586568371679461560)) (node (node (lf 10805780631) (lf 1144052852877934716) (lf 10805780631) (lf 10805780631)) (node (lf 16711622809) (lf 1022405086678351898) (lf 16711622809) (lf 16711622809)) (node (lf 139652943757470) (lf 7969885240535582031904) (lf 139652943757470) (lf 139652943757470)) (lf 3195157)) (node (node (lf 122608365609119) (lf 8043618184630142189620) (lf 122608365609119) (lf 122608365609119)) (node (lf 11953940561512599404548) (lf 1044959920871243838) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9150634525732254580904) (lf 999913478834225208) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342673)))) (node (node (node (node (lf 548875) (lf 3375457) (lf 548875) (lf 548875)) (node (lf 6509830175) (lf 9150548929844295155764) (lf 6509830175) (lf 6509830175)) (node (lf 1035937878814244998) (lf 140752723771472) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735143) (lf 140750642446404) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403029131) (lf 1134993976576671774) (lf 10403029131) (lf 10403029131)) (node (lf 1433771) (lf 9298122895628379537484) (lf 1433771) (lf 1433771)) (node (lf 53331750412365) (lf 1153025967741452302) (lf 53331750412365) (lf 53331750412365)) (lf 16443547829)) (node (node (lf 10134659219) (lf 117656804573262) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1022399588314824718) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 122055857766422) (lf 66526963769431) (lf 66526963769431)) (lf 1720444884832141374)) (node (node (lf 14698143899) (lf 1035914782559551518) (lf 14698143899) (lf 14698143899)) (node (lf 4228341791) (lf 124809469231136) (lf 4228341791) (lf 4228341791)) (node (lf 128108474179749) (lf 140748494962724) (lf 128108474179749) (lf 128108474179749)) (lf 3244321))) (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 10773348921001831055364) (lf 9372080995515052818484) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027399367) (lf 1153006176397639692) (lf 14027399367) (lf 14027399367)) (node (lf 16040730801) (lf 1044957173300133968) (lf 16040730801) (lf 16040730801))) (node (node (lf 13758472331) (lf 1135002772669693998) (lf 13758472331) (lf 13758472331)) (node (lf 11812503692) (lf 1135032458745249870) (lf 11812503692) (lf 11812503692)) (node (lf 1761491) (lf 1153049057485979662) (lf 1761491) (lf 1761491)) (lf 16577781975)) (node (node (lf 12147925139) (lf 1026940570868416602) (lf 12147925139) (lf 12147925139)) (node (lf 12819308723) (lf 1022405086275698708) (lf 12819308723) (lf 12819308723)) (node (lf 1794139) (lf 999913476820959258) (lf 1794139) (lf 1794139)) (lf 141304291885304)) (node (node (lf 10738679956) (lf 837765193437495342) (lf 10738679956) (lf 10738679956)) (node (lf 17114325167) (lf 1022424878693253158) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 1153022671488221232) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227955))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 1135009369000886330) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698520779) (lf 140752387670028) (lf 14698520779) (lf 14698520779)) (lf 111830139851395718072385586)) (node (node (lf 96217938911371) (lf 918836587491065914) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105904807) (lf 9298276025712291807322) (lf 105015105904807) (lf 105015105904807)) (node (lf 134154915823812) (lf 7010456384819777716246) (lf 134154915823812) (lf 134154915823812)) (lf 141303956283609)) (node (node (lf 7895918115861830975622) (lf 1135032459349426276) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1107986675349635222) (lf 1022408384944848918) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 68725718605901) (lf 7674674284960909033504) (lf 68725718605901) (lf 68725718605901)) (lf 3195149)) (node (node (lf 10551816850933027127310) (lf 9150566940944269787182) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4765294659) (lf 140754334122032) (lf 4765294659) (lf 4765294659)) (node (lf 136904835916005) (lf 140749300269104) (lf 136904835916005) (lf 136904835916005)) (lf 3260743))) (node (node (node (lf 1384583) (lf 112159246352389) (lf 1384583) (lf 1384583)) (node (lf 3825606697) (lf 1035930175722487866) (lf 3825606697) (lf 3825606697)) (node (lf 114912724033677) (lf 7305631307199385174030) (lf 114912724033677) (lf 114912724033677)) (lf 9224480056518695862450)) (node (node (lf 5436219409) (lf 1144016568994218042) (lf 5436219409) (lf 5436219409)) (node (lf 11879702673) (lf 1022401787203895308) (lf 11879702673) (lf 11879702673)) (node (lf 135804653084887) (lf 999900282412793878) (lf 135804653084887) (lf 135804653084887)) (lf 1040507)) (node (node (lf 12416393365) (lf 6862999530218191224862) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 1022425977399590938) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 936836689597956128) (lf 53332287299617) (lf 53332287299617)) (lf 3326229)) (node (node (lf 105014032031887) (lf 9150422829054728552500) (lf 105014032031887) (lf 105014032031887)) (node (lf 125907840344261) (lf 1022435875822960708) (lf 125907840344261) (lf 125907840344261)) (node (lf 909355) (lf 140749837140024) (lf 909355) (lf 909355)) (lf 3473751)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829785) (lf 9298140896832749518900) (lf 10805829785) (lf 10805829785)) (node (lf 1646665) (lf 15235530844) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 1153035867104346182) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476787339) (lf 837765192095219717) (lf 11476787339) (lf 11476787339)) (node (lf 11745452195) (lf 1026932871938179148) (lf 11745452195) (lf 11745452195)) (node (lf 101553310987325458780586000) (lf 891790797719519246) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8121147495)) (node (node (lf 14161207443) (lf 126452897726542) (lf 14161207443) (lf 14161207443)) (node (lf 3825639445) (lf 1022413881966198798) (lf 3825639445) (lf 3825639445)) (node (lf 12691792317210438467608) (lf 6125039693076896153626) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 141304358953151)) (node (node (lf 14698111115) (lf 981871586628550686) (lf 14698111115) (lf 14698111115)) (node (lf 8523341855) (lf 1022408385884373028) (lf 8523341855) (lf 8523341855)) (node (lf 1099004218327990436) (lf 1153022670817132582) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3227941))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 918836585008037946) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270277) (lf 7674638245168773726220) (lf 14564270277) (lf 14564270277)) (node (lf 17248690353) (lf 140751984623704) (lf 17248690353) (lf 17248690353))) (node (node (lf 13758505101) (lf 918833289090400308) (lf 13758505101) (lf 13758505101)) (node (lf 34637904994319) (lf 9298140915524447191126) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 1153009475469443092) (lf 14698602707) (lf 14698602707)) (lf 66527500640313)) (node (node (lf 1482901) (lf 1135026961187028999) (lf 1482901) (lf 1482901)) (node (lf 16577454265) (lf 1022418280415428628) (lf 16577454265) (lf 16577454265)) (node (lf 12765696388194831515674) (lf 140752387784730) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293443)) (node (node (lf 1302559) (lf 8412553062806469427246) (lf 1302559) (lf 1302559)) (node (lf 516153) (lf 124809469280294) (lf 516153) (lf 516153)) (node (lf 1908841) (lf 999903582692556848) (lf 1908841) (lf 1908841)) (lf 3391803))) (node (node (node (lf 204807) (lf 3441021) (lf 204807) (lf 204807)) (node (lf 11745419427) (lf 8412679170193105797178) (lf 11745419427) (lf 11745419427)) (node (lf 981896882577490058) (lf 7010438366023221690382) (lf 981896882577490058) (lf 981896882577490058)) (lf 2007251)) (node (node (lf 783713206245908614) (lf 963872580610506759) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403384938639) (lf 1135033558256894048) (lf 131403384938639) (lf 131403384938639)) (node (lf 134154513055892) (lf 6125039690877872898070) (lf 134154513055892) (lf 134154513055892)) (lf 136905641107641)) (node (node (lf 5972893719) (lf 1117019160485757030) (lf 5972893719) (lf 5972893719)) (node (lf 8120639541) (lf 1022425977131155478) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612375) (lf 7231979448788838760480) (lf 140202699612375) (lf 140202699612375)) (lf 3326221)) (node (node (lf 88521357615247) (lf 1144009971320225838) (lf 88521357615247) (lf 88521357615247)) (node (lf 14161633475) (lf 1022431476971077688) (lf 14161633475) (lf 14161633475)) (node (lf 136904835915977) (lf 999903583229427768) (lf 136904835915977) (lf 136904835915977)) (lf 3408207))) (node (node (node (lf 1384593) (lf 783713205641134110) (lf 1384593) (lf 1384593)) (node (lf 11879653543) (lf 8486529196882861523002) (lf 11879653543) (lf 11879653543)) (node (lf 112713499443340) (lf 1153009475066789902) (lf 112713499443340) (lf 112713499443340)) (lf 8121131061)) (node (node (lf 14026940559) (lf 981896878013235276) (lf 14026940559) (lf 14026940559)) (node (lf 1450153) (lf 1022413881831981068) (lf 1450153) (lf 1450153)) (node (lf 122609976631447) (lf 999903580947726358) (lf 122609976631447) (lf 122609976631447)) (lf 2089211)) (node (node (lf 14564139161) (lf 7527109338470707314718) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276699) (lf 1044959918455324698) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401054597152) (lf 1153040262600785952) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277079)) (node (node (lf 122606218043535) (lf 8043699249423435006004) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 140752723673156) (lf 1630279) (lf 1630279)) (node (lf 1958091) (lf 891817185998585918) (lf 1958091) (lf 1958091)) (lf 3227993)))) (node (node (node (node (lf 1138823) (lf 3457381) (lf 1138823) (lf 1138823)) (node (lf 2617548835) (lf 8486529193584326639668) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 127558584352872) (lf 7047028807) (lf 7047028807)) (node (lf 1958063) (lf 140750776664134) (lf 1958063) (lf 1958063))) (node (node (lf 7453250302387237781643) (lf 963865986829303854) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 9298185946023162839116) (lf 12550758539) (lf 12550758539)) (node (lf 14027432137) (lf 999913476015652878) (lf 14027432137) (lf 14027432137)) (lf 7986798679)) (node (node (lf 1220629) (lf 981902375571374166) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 936826794463068174) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384969) (lf 8560009910810986151962) (lf 14564384969) (lf 14564384969)) (lf 9445881521099734106334)) (node (node (lf 120409073901723) (lf 9298194927933650157598) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216607263) (lf 1022425978070679588) (lf 69823216607263) (lf 69823216607263)) (node (lf 108203214782563847118798918) (lf 999913477626265638) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211559))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 9298077849736501100602) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 7674674273965792755724) (lf 15638143177) (lf 15638143177)) (node (lf 140753461969072) (lf 140753058463836) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 43433863553039) (lf 1026919677798285319) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122169894) (lf 9298194958719975735382) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569875) (lf 7969849205141493235732) (lf 14698569875) (lf 14698569875)) (lf 13872496543862660726840)) (node (node (lf 10256524826167014998022) (lf 126452897726560) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12013854871) (lf 124804502618132) (lf 12013854871) (lf 12013854871)) (node (lf 120410684874907) (lf 999890387479085088) (lf 120410684874907) (lf 120410684874907)) (lf 3383707)) (node (node (lf 18144022421519) (lf 9371783754641110941742) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228325409) (lf 1022418282294476848) (lf 4228325409) (lf 4228325409)) (node (lf 66527500755017) (lf 1153029268558086192) (lf 66527500755017) (lf 66527500755017)) (lf 3547567))) (node (node (node (lf 204817) (lf 3359103) (lf 204817) (lf 204817)) (node (lf 1384489) (lf 9371909862027747311674) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 1153003977508569102) (lf 44535388872717) (lf 44535388872717)) (lf 2023635)) (node (node (lf 2214731791) (lf 1026922978548154426) (lf 2214731791) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 9371981942711529554020) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104419557713788998) (lf 720658409925640214) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 136904835801273)) (node (node (lf 3825475609) (lf 1135043454599921784) (lf 3825475609) (lf 3825475609)) (node (lf 12416622761) (lf 138003608682518) (lf 12416622761) (lf 12416622761)) (node (lf 139652943790294) (lf 855771896305139744) (lf 139652943790294) (lf 139652943790294)) (lf 3260687)) (node (node (lf 105014166282391) (lf 9372080992216517935150) (lf 105014166282391) (lf 105014166282391)) (node (lf 55530505183301) (lf 140754334187576) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835899593) (lf 7969885253729721565240) (lf 136904835899593) (lf 136904835899593)) (lf 3539279))) (node (node (node (lf 1646761) (lf 86870478929950) (lf 1646761) (lf 1646761)) (node (lf 12416524453) (lf 9150620990736868098106) (lf 12416524453) (lf 12416524453)) (node (lf 43435743043599) (lf 1153012773601722382) (lf 43435743043599) (lf 43435743043599)) (lf 16980582645)) (node (node (lf 11879587985) (lf 1026932874287022156) (lf 11879587985) (lf 11879587985)) (node (lf 11289668610479358230546) (lf 1022425976460066828) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 9076798002144061571270) (lf 7674737329858134196246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8389566557)) (node (node (lf 50031738707979) (lf 837756398552432670) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126002723126591642) (lf 1022418281220735008) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876195) (lf 1153049058693939232) (lf 1876195) (lf 1876195)) (lf 3195163)) (node (node (lf 8191075032088930599054) (lf 9371864822732938641460) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 56630687883331) (lf 124809469542470) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056395) (lf 999913479236878398) (lf 2056395) (lf 2056395)) (lf 3391835))))) (node (node (node (node (node (lf 548871) (lf 3195229) (lf 548871) (lf 548871)) (node (lf 2214846489) (lf 1116991671688085556) (lf 2214846489) (lf 2214846489)) (node (lf 127008023060679) (lf 124809469624400) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693645) (lf 140752388079678) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812062219) (lf 1035914784774340638) (lf 1812062219) (lf 1812062219)) (node (lf 1400875) (lf 9372080998813587701818) (lf 1400875) (lf 1400875)) (node (lf 12322920480632667160590) (lf 7674701296663068655630) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2072821)) (node (node (lf 1543675923) (lf 1135019265344110668) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 1044959917515800588) (lf 1532083) (lf 1532083)) (node (lf 9076798001593970114710) (lf 999913476552523798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089087)) (node (node (lf 10671579283) (lf 8043699237328807100446) (lf 10671579283) (lf 10671579283)) (node (lf 1024053) (lf 1022431475360464928) (lf 1024053) (lf 1024053)) (node (lf 57731139018789) (lf 999913477492047908) (lf 57731139018789) (lf 57731139018789)) (lf 3522847))) (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 9371981916323250487348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 140754334580840) (lf 7047094345) (lf 7047094345)) (node (lf 16040927441) (lf 1153040265822011472) (lf 16040927441) (lf 16040927441))) (node (node (lf 1207006482650996740) (lf 1116988374160179246) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 96768433094796) (lf 1135024762163740750) (lf 96768433094796) (lf 96768433094796)) (node (lf 5839151123) (lf 140747018567694) (lf 5839151123) (lf 5839151123)) (lf 17114783975)) (node (node (lf 10268876947) (lf 1144031962157006934) (lf 10268876947) (lf 10268876947)) (node (lf 9002839869819446395028) (lf 140752723230734) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885001) (lf 1153025968546758682) (lf 16711885001) (lf 16711885001)) (lf 17249067261)) (node (node (lf 10805747853) (lf 9150395804158429397038) (lf 10805747853) (lf 10805747853)) (node (lf 140200551866543) (lf 140754334023716) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143297191) (lf 7010591507102250238000) (lf 131407143297191) (lf 131407143297191)) (lf 3244331))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 1026922976333381690) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 999913475881435148) (lf 6107553867) (lf 6107553867)) (lf 974931)) (node (node (lf 81605370723237347941498886) (lf 1135006071070359604) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 8486529214475047567450) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564237461) (lf 140747421220884) (lf 14564237461) (lf 14564237461)) (lf 136905775456473)) (node (node (lf 10671546515) (lf 1035953267547095140) (lf 10671546515) (lf 10671546515)) (node (lf 855785096216887446) (lf 1022401787874983958) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9224371956382669815962) (lf 999895885037305888) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293449)) (node (node (lf 34636696870927) (lf 1135002771931119662) (lf 34636696870927) (lf 34636696870927)) (node (lf 3825606689) (lf 124809469362224) (lf 3825606689) (lf 3825606689)) (node (lf 13282196222757367775272) (lf 999917876343930928) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3342661))) (node (node (node (lf 79791760605869320014184452) (lf 3506559) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288670245) (lf 9298140900131284402234) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947140) (lf 1153006176531857422) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1859795)) (node (node (lf 5435957261) (lf 1135009369605242938) (lf 5435957261) (lf 5435957261)) (node (lf 3288719401) (lf 1022395190134030348) (lf 3288719401) (lf 3288719401)) (node (lf 119311441748167) (lf 1153012774138593302) (lf 119311441748167) (lf 119311441748167)) (lf 9445854497302006923448)) (node (node (lf 12416393367) (lf 6862972508620426952734) (lf 12416393367) (lf 12416393367)) (node (lf 136901614280873) (lf 1022413882771505178) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332555800657) (lf 891800693324169248) (lf 53332555800657) (lf 53332555800657)) (lf 3227925)) (node (node (lf 87421577519247) (lf 837768493180338228) (lf 87421577519247) (lf 87421577519247)) (node (lf 13758931139) (lf 140754334236734) (lf 13758931139) (lf 13758931139)) (node (lf 909421) (lf 1153035866164822072) (lf 909421) (lf 909421)) (lf 3359063)))) (node (node (node (node (lf 286739) (lf 3408225) (lf 286739) (lf 286739)) (node (lf 6509830169) (lf 9298122882434240004148) (lf 6509830169) (lf 6509830169)) (node (lf 8486466154191170060422) (lf 140754334384208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927759) (lf 140752388128836) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476770955) (lf 1144001175697211422) (lf 11476770955) (lf 11476770955)) (node (lf 1400995) (lf 9150566957436944203852) (lf 1400995) (lf 1400995)) (node (lf 44535523155985) (lf 7674728318260832927758) (lf 44535523155985) (lf 44535523155985)) (lf 2007221)) (node (node (lf 10403094675) (lf 119855827861582) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1022405085873045518) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348761) (lf 140747555438614) (lf 53332287348761) (lf 53332287348761)) (lf 1720444884832075838)) (node (node (lf 12550627475) (lf 1134993975838097438) (lf 12550627475) (lf 12550627475)) (node (lf 8523341883) (lf 1044959918857977888) (lf 8523341883) (lf 8523341883)) (node (lf 1099005867797004484) (lf 140752387866660) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3277089))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 918836583800078394) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270279) (lf 7010483400919983849484) (lf 14564270279) (lf 14564270279)) (node (lf 17248886993) (lf 140752388227152) (lf 17248886993) (lf 17248886993))) (node (node (lf 13758472331) (lf 1144009971924451374) (lf 13758472331) (lf 13758472331)) (node (lf 1433647) (lf 1135033558256894030) (lf 1433647) (lf 1433647)) (node (lf 1794259) (lf 1153003977911222292) (lf 1794259) (lf 1794259)) (lf 2023655)) (node (node (lf 12147957909) (lf 1035947770123173978) (lf 12147957909) (lf 12147957909)) (node (lf 12416606359) (lf 1022407285298987028) (lf 12416606359) (lf 12416606359)) (node (lf 12765696388745191374922) (lf 1153035864151556122) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3162371)) (node (node (lf 10738679948) (lf 7896044228741662457902) (lf 10738679948) (lf 10738679948)) (node (lf 17114325151) (lf 1022425978204897318) (lf 17114325151) (lf 17114325151)) (node (lf 8781695141208057757862) (lf 7674701315354766327856) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424565))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 11342766243) (lf 1144016568389845050) (lf 11342766243) (lf 11342766243)) (node (lf 13758980235) (lf 1153002877996924942) (lf 13758980235) (lf 13758980235)) (lf 2023669)) (node (node (lf 6420178585566483398790) (lf 918836587625283642) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 9372081016405773746266) (lf 96218744414351) (lf 96218744414351)) (node (lf 118761350267028) (lf 7305604289999667413014) (lf 118761350267028) (lf 118761350267028)) (lf 141303956283577)) (node (node (lf 1677910037) (lf 1135032459483644004) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287171734) (lf 1022418280549646358) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 68725987057741) (lf 828750298540867616) (lf 68725987057741) (lf 68725987057741)) (lf 3244301)) (node (node (lf 10551816850933027094542) (lf 9298140893534214635566) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 13356277955) (lf 1022421581366280248) (lf 13356277955) (lf 13356277955)) (node (lf 16712016103) (lf 140752387964976) (lf 16712016103) (lf 16712016103)) (lf 3342663))) (node (node (node (lf 1646727) (lf 9060335621) (lf 1646727) (lf 1646727)) (node (lf 7046832169) (lf 1116994970223116346) (lf 7046832169) (lf 7046832169)) (node (lf 114362968260804) (lf 720654011879129102) (lf 114362968260804) (lf 114362968260804)) (lf 2007157)) (node (node (lf 9731956877) (lf 112159246368844) (lf 9731956877) (lf 9731956877)) (node (lf 1450159) (lf 1022405085738827788) (lf 1450159) (lf 1450159)) (node (lf 122610110881943) (lf 1153022669743390742) (lf 122610110881943) (lf 122610110881943)) (lf 1007707)) (node (node (lf 14563877013) (lf 810734800788160542) (lf 14563877013) (lf 14563877013)) (node (lf 4228341787) (lf 1022431474957811738) (lf 4228341787) (lf 4228341787)) (node (lf 1585320401323098192) (lf 999913477223612448) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162391)) (node (node (lf 122606218076303) (lf 9297996781644673400884) (lf 122606218076303) (lf 122606218076303)) (node (lf 15369576645) (lf 124807723843652) (lf 15369576645) (lf 15369576645)) (node (lf 109412288176133264657432618) (lf 140752388030520) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 10805829777) (lf 9371927873127721943092) (lf 10805829777) (lf 10805829777)) (node (lf 4899528773) (lf 127558583386204) (lf 4899528773) (lf 4899528773)) (node (lf 7449731119) (lf 999917877820325958) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 837765192095219719) (lf 13624270987) (lf 13624270987)) (node (lf 12550791339) (lf 1035940071327137868) (lf 12550791339) (lf 12550791339)) (node (lf 12396576851988690042896) (lf 999907978457432078) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8121147479)) (node (node (lf 12013756563) (lf 136348502523982) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 1022418280012775438) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900403601495359512) (lf 7010483408616565243930) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141304358756543)) (node (node (lf 14698373275) (lf 9298140884738121613342) (lf 14698373275) (lf 14698373275)) (node (lf 34638576082975) (lf 1022418281489170468) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892455) (lf 1153025969352065062) (lf 1892455) (lf 1892455)) (lf 3260709))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 12148088997) (lf 8412634134196832010298) (lf 12148088997) (lf 12148088997)) (node (lf 15638012101) (lf 792710506405560332) (lf 15638012101) (lf 15638012101)) (node (lf 140753462165712) (lf 140752388292696) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 1679501) (lf 98965106835508) (lf 1679501) (lf 1679501)) (node (lf 25841409253391) (lf 1035945568885276758) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134467) (lf 1153018271562596372) (lf 14430134467) (lf 14430134467)) (lf 13872496543863466164312)) (node (node (lf 1237015) (lf 1135026961925505114) (lf 1237015) (lf 1237015)) (node (lf 12416508055) (lf 1022424877485293588) (lf 12416508055) (lf 12416508055)) (node (lf 122610245066955) (lf 7010501426313609642016) (lf 122610245066955) (lf 122610245066955)) (lf 3416479)) (node (node (lf 18144022454295) (lf 8486340039101441851438) (lf 18144022454295) (lf 18144022454295)) (node (lf 516145) (lf 1044959919260631078) (lf 516145) (lf 516145)) (node (lf 66527500755045) (lf 1153025970023153712) (lf 66527500755045) (lf 66527500755045)) (lf 3522875))) (node (node (node (lf 335879) (lf 3473789) (lf 335879) (lf 335879)) (node (lf 15503515811) (lf 8486466146488078221370) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 7305586271203111387150) (lf 1679437) (lf 1679437)) (lf 2007219)) (node (node (lf 783713206178758790) (lf 963872583899070522) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458745999) (lf 1135043453861691488) (lf 131404458745999) (lf 131404458745999)) (node (lf 134154915709076) (lf 7010483406417541988374) (lf 134154915709076) (lf 134154915709076)) (lf 141303956185305)) (node (node (lf 2214797333) (lf 1135033558256893957) (lf 2214797333) (lf 2214797333)) (node (lf 66524279119913) (lf 1022431474689376278) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245099679) (lf 7305766425083811184672) (lf 122610245099679) (lf 122610245099679)) (lf 3162383)) (node (node (lf 105014166282395) (lf 9150611976940543574062) (lf 105014166282395) (lf 105014166282395)) (node (lf 8338874188302428700867) (lf 124806918537272) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835915945) (lf 1153025970560024632) (lf 136904835915945) (lf 136904835915945)) (lf 3440975))) (node (node (node (lf 1646737) (lf 810734803405406238) (lf 1646737) (lf 1646737)) (node (lf 12416524455) (lf 9150611983537613340730) (lf 12416524455) (lf 12416524455)) (node (lf 114362968211596) (lf 1153011674090078222) (lf 114362968211596) (lf 114362968211596)) (lf 8389566565)) (node (node (lf 10805715085) (lf 112159112298572) (lf 10805715085) (lf 10805715085)) (node (lf 1450129) (lf 1022418279878557708) (lf 1450129) (lf 1450129)) (node (lf 118211661586583) (lf 1153025968278323222) (lf 118211661586583) (lf 118211661586583)) (lf 2056411)) (node (node (lf 7969822190145161576596) (lf 837756397344473118) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998078634) (lf 1022407286104293408) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12986944727638820388896) (lf 122056528855072) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3293463)) (node (node (lf 122608365592727) (lf 918833286473154612) (lf 122608365592727) (lf 122608365592727)) (node (lf 47834058006599) (lf 140754334285892) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958059) (lf 1153030369009254462) (lf 1958059) (lf 1958059)) (lf 3277145)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 9298185932829023305780) (lf 2886000675) (lf 2886000675)) (node (lf 5436416069) (lf 17181687907) (lf 5436416069) (lf 5436416069)) (node (lf 17114718439) (lf 1044957172629045318) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 981880385338818606) (lf 1155085) (lf 1155085)) (node (lf 11879669925) (lf 9298194953222417596492) (lf 11879669925) (lf 11879669925)) (node (lf 14027432081) (lf 1153035863346249742) (lf 14027432081) (lf 14027432081)) (lf 17114800375)) (node (node (lf 10182836929063844724740) (lf 117656804655190) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 1022431474152505358) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885015) (lf 1153009475872096282) (lf 16711885015) (lf 16711885015)) (lf 9445881521099734106302)) (node (node (lf 8043618172539877081226) (lf 9298275992726942973982) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 1022431475628900388) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798886) (lf 1153035864956862502) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227943))) (node (node (node (lf 1613957) (lf 3375481) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 9371864826031473524794) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 828739303424589836) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140753059315888) (lf 140753059430504) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 25840603750411) (lf 1035926877187244037) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015240155307) (lf 9298276023513268551766) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564352197) (lf 1153025968144105492) (lf 14564352197) (lf 14564352197)) (lf 13872496542763149099064)) (node (node (lf 84023517438318590189256710) (lf 136348368306272) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819161239) (lf 124809469132820) (lf 12819161239) (lf 12819161239)) (node (lf 1126021967331868874) (lf 6789194540624220913696) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3178761)) (node (node (lf 34636831121431) (lf 9150503890549486485550) (lf 34636831121431) (lf 34636831121431)) (node (lf 4228259873) (lf 1022424879364341808) (lf 4228259873) (lf 4228259873)) (node (lf 66527500754985) (lf 1153030368069730352) (lf 66527500754985) (lf 66527500754985)) (lf 3195205))) (node (node (node (lf 335889) (lf 3383707) (lf 335889) (lf 335889)) (node (lf 2751782949) (lf 981886979791339578) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140365) (lf 5903651735997144842254) (lf 51132727140365) (lf 51132727140365)) (lf 2023603)) (node (node (lf 3288473615) (lf 1026922978682372154) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 9372081021903331885156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104419557713788950) (lf 999887088273063958) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 9445854497302812360920)) (node (node (lf 5972959257) (lf 1144050653250650119) (lf 5972959257) (lf 5972959257)) (node (lf 12416622745) (lf 1044959918186889238) (lf 12416622745) (lf 12416622745)) (node (lf 122610177982622) (lf 999903581618815008) (lf 122610177982622) (lf 122610177982622)) (lf 3293455)) (node (node (lf 122606352326807) (lf 7527109350565335220276) (lf 122606352326807) (lf 122606352326807)) (node (lf 11953832472922519257092) (lf 1022424880303865918) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899561) (lf 999907981276004408) (lf 136904835899561) (lf 136904835899561)) (lf 3178833))) (node (node (node (lf 7379454317793767374980) (lf 963857190736281630) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15637749925) (lf 9298194943326812946490) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182758551622) (lf 1153018271159943182) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16712114405)) (node (node (lf 14027071633) (lf 1035940073407561804) (lf 14027071633) (lf 14027071633)) (node (lf 1482931) (lf 1022431474018287628) (lf 1482931) (lf 1482931)) (node (lf 8191327264458147414166) (lf 891795195766030358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14020088513050675347548)) (node (node (lf 10404224882845061103626) (lf 8486340030305348829214) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9224227823600260169882) (lf 1022421579755667488) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892579) (lf 1153012775078117412) (lf 1892579) (lf 1892579)) (lf 3244315)) (node (node (lf 8191210140627843104910) (lf 963869282075787316) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 56630687948871) (lf 1044959921408114758) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056363) (lf 1153035866567475262) (lf 2056363) (lf 2056363)) (lf 3440987))))) (node (node (node (node (node (lf 155659) (lf 3244381) (lf 155659) (lf 155659)) (node (lf 53328528793625) (lf 1135006070466002996) (lf 53328528793625) (lf 53328528793625)) (node (lf 127008023044291) (lf 138003609157712) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501005) (lf 1153035866970128452) (lf 8389501005) (lf 8389501005))) (node (node (lf 2885804043) (lf 1116979578067157022) (lf 2885804043) (lf 2885804043)) (node (lf 3959808043) (lf 981896874993238092) (lf 3959808043) (lf 3959808043)) (node (lf 1712209) (lf 855762000700489742) (lf 1712209) (lf 1712209)) (lf 16980549813)) (node (node (lf 1812111379) (lf 1144026464464650316) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 140754333827084) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 1153035863883120662) (lf 1777753) (lf 1777753)) (lf 1720444884832141422)) (node (node (lf 10671579275) (lf 918821191845249054) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 1022435873407041568) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 1153035864822644772) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178785))) (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 9298276004821570879540) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 1152999579327774732) (lf 7047159881) (lf 7047159881)) (node (lf 17248936145) (lf 122059750080592) (lf 17248936145) (lf 17248936145))) (node (node (lf 9731940491) (lf 1135002771930857477) (lf 9731940491) (lf 9731940491)) (node (lf 11812552844) (lf 1135026961187029070) (lf 11812552844) (lf 11812552844)) (node (lf 6107586627) (lf 1044957168870948878) (lf 6107586627) (lf 6107586627)) (lf 17114783959)) (node (node (lf 12147925139) (lf 119855827910746) (lf 12147925139) (lf 12147925139)) (node (lf 1098977826827436180) (lf 140754333843470) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711884953) (lf 1153029267081691162) (lf 16711884953) (lf 16711884953)) (lf 17249067257)) (node (node (lf 87971266199692) (lf 9297969756748374245422) (lf 87971266199692) (lf 87971266199692)) (node (lf 140200551866527) (lf 1022413883576811558) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805189808295) (lf 7674674293757002055728) (lf 135805189808295) (lf 135805189808295)) (lf 3457327))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (node (lf 10847144904496058220550) (lf 1035930175722340410) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107521091) (lf 1153035863212032012) (lf 6107521091) (lf 6107521091)) (lf 974899)) (node (node (lf 81605370723245044522893318) (lf 1135006071204577332) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131404458762415) (lf 9298185953719744233562) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443449493) (lf 140752387735572) (lf 16443449493) (lf 16443449493)) (lf 136905775325369)) (node (node (lf 118208171532435) (lf 1035953267681312868) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107989974287270054) (lf 1022405086409916438) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332555817037) (lf 1153018272367902752) (lf 53332555817037) (lf 53332555817037)) (lf 3326217)) (node (node (lf 34636696838159) (lf 9150548926545760272430) (lf 34636696838159) (lf 34636696838159)) (node (lf 1441185969377509408) (lf 1044959919931719728) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 13282196222757233557544) (lf 1153040263674527792) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3162439))) (node (node (node (lf 1187975) (lf 3539327) (lf 1187975) (lf 1187975)) (node (lf 3825541157) (lf 9371927876426256826426) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947084) (lf 6125039686479826386958) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1859763)) (node (node (lf 3288604689) (lf 1135009369000722439) (lf 3288604689) (lf 3288604689)) (node (lf 3288719377) (lf 1022398488668962828) (lf 3288719377) (lf 3288719377)) (node (lf 119311441748119) (lf 999895884366217238) (lf 119311441748119) (lf 119311441748119)) (lf 9445854496202495295672)) (node (node (lf 14563877015) (lf 9297942726354516951070) (lf 14563877015) (lf 14563877015)) (node (lf 136901614280857) (lf 1022418280818081818) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332555800609) (lf 999907979665391648) (lf 53332555800609) (lf 53332555800609)) (lf 3277077)) (node (node (lf 105014032031895) (lf 8412553066105004310580) (lf 105014032031895) (lf 105014032031895)) (node (lf 15369543875) (lf 1022425980218163268) (lf 15369543875) (lf 15369543875)) (node (lf 893003) (lf 1153040264211398712) (lf 893003) (lf 893003)) (lf 3408215)))) (node (node (node (node (lf 548883) (lf 3440993) (lf 548883) (lf 548883)) (node (lf 6509830161) (lf 981883681256456244) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575462789254) (lf 124809066020952) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449927727) (lf 936857580318883910) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624254603) (lf 1144001175831429150) (lf 13624254603) (lf 13624254603)) (node (lf 1532075) (lf 9298140910026889052236) (lf 1532075) (lf 1532075)) (node (lf 53331750412361) (lf 1153029266276384782) (lf 53331750412361) (lf 53331750412361)) (lf 2023543)) (node (node (lf 10403111059) (lf 9060483150) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 1022407284896333838) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 140752387751958) (lf 66526963769417) (lf 66526963769417)) (lf 14093884496544902529086)) (node (node (lf 14698111123) (lf 9150548917749667250206) (lf 14698111123) (lf 14698111123)) (node (lf 4228243487) (lf 140752723378208) (lf 4228243487) (lf 4228243487)) (node (lf 1099005867797004452) (lf 1153049058962374692) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3326241))) (node (node (node (lf 106501) (lf 3457387) (lf 106501) (lf 106501)) (node (lf 12148056227) (lf 7896125300132025040954) (lf 12148056227) (lf 12148056227)) (node (lf 15638012103) (lf 1153009474932572172) (lf 15638012103) (lf 15638012103)) (node (lf 17248886961) (lf 1153049061915164752) (lf 17248886961) (lf 17248886961))) (node (node (lf 1187981) (lf 837768495663366196) (lf 1187981) (lf 1187981)) (node (lf 26941189349391) (lf 1135043453861691470) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728707) (lf 1153006176934510612) (lf 1728707) (lf 1728707)) (lf 2023639)) (node (node (lf 1253525) (lf 1117012563415990362) (lf 1253525) (lf 1253525)) (node (lf 12819308711) (lf 1022408384810631188) (lf 12819308711) (lf 12819308711)) (node (lf 12765696388745191374874) (lf 1153040262198132762) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3195139)) (node (node (lf 10335977612) (lf 8043618181331607306286) (lf 10335977612) (lf 10335977612)) (node (lf 140200551768223) (lf 1022431475763118118) (lf 140200551768223) (lf 140200551768223)) (node (lf 9076843046387410583718) (lf 7969849220534656024624) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277113))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (node (lf 11745435815) (lf 8043744288718243676218) (lf 11745435815) (lf 11745435815)) (node (lf 14698504387) (lf 5682272792713718054926) (lf 14698504387) (lf 14698504387)) (lf 2056437)) (node (node (lf 711647915559436422) (lf 102263641718842) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015105904783) (lf 1035953265466703968) (lf 105015105904783) (lf 105015105904783)) (node (lf 134154915823764) (lf 999883789738131478) (lf 134154915823764) (lf 134154915823764)) (lf 136905641238745)) (node (node (lf 2214797335) (lf 1144039658604183652) (lf 2214797335) (lf 2214797335)) (node (lf 1107989973884518550) (lf 1022421579084578838) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12839492374438441861196) (lf 999900283083882528) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 3260685)) (node (node (lf 10551816850382935736334) (lf 1035923578652721198) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 13624729795) (lf 1022424879901212728) (lf 13624729795) (lf 13624729795)) (node (lf 15638257865) (lf 1153049059767681072) (lf 15638257865) (lf 15638257865)) (lf 3457357))) (node (node (node (lf 1253509) (lf 125353386082309) (lf 1253509) (lf 1253509)) (node (lf 7046897705) (lf 1135009369001033786) (lf 7046897705) (lf 7046897705)) (node (lf 936861435992506508) (lf 999887087736193038) (lf 936861435992506508) (lf 936861435992506508)) (lf 8389599349)) (node (node (lf 10805715087) (lf 963882479503720524) (lf 10805715087) (lf 10805715087)) (node (lf 11879702697) (lf 1022407284762116108) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415303) (lf 7305766419586253045782) (lf 135804250415303) (lf 135804250415303)) (lf 1007675)) (node (node (lf 12416458905) (lf 9150395795362336374814) (lf 12416458905) (lf 12416458905)) (node (lf 3959840795) (lf 124804905271322) (lf 3959840795) (lf 3959840795)) (node (lf 1585320401323098144) (lf 1153035864554209312) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3211543)) (node (node (lf 122608365592731) (lf 9371783757939645825076) (lf 122608365592731) (lf 122608365592731)) (node (lf 15369609413) (lf 124809469526084) (lf 15369609413) (lf 15369609413)) (node (lf 1958115) (lf 1153029269497610302) (lf 1958115) (lf 1958115)) (lf 3178841)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 88521290481808) (lf 1116991671688233012) (lf 88521290481808) (lf 88521290481808)) (node (lf 5436416071) (lf 17181728860) (lf 5436416071) (lf 5436416071)) (node (lf 1958119) (lf 1153040265150922822) (lf 1958119) (lf 1958119))) (node (node (lf 11476885643) (lf 837765197262700590) (lf 11476885643) (lf 11476885643)) (node (lf 11745452171) (lf 1135019264605683788) (lf 11745452171) (lf 11745452171)) (node (lf 12396644407632502259728) (lf 1153030365788028942) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8523800679)) (node (node (lf 14161240211) (lf 138547525812302) (lf 14161240211) (lf 14161240211)) (node (lf 3557072917) (lf 1022424877082640398) (lf 3557072917) (lf 3557072917)) (node (lf 103972048137830297584074776) (lf 7305631313796454940698) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 140204310257855)) (node (node (lf 102815008776339) (lf 1134993975838244894) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216705583) (lf 1022421580024102948) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 891803991859052582) (lf 57731273252903) (lf 57731273252903)) (lf 3309861))) (node (node (node (lf 1155205) (lf 3391859) (lf 1155205) (lf 1155205)) (node (lf 15369314469) (lf 8486421110491804434490) (lf 15369314469) (lf 15369314469)) (node (lf 14564335817) (lf 1153018271025725452) (lf 14564335817) (lf 14564335817)) (node (lf 140753462165680) (lf 1153049062452035672) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 1171471) (lf 963869285364187188) (lf 1171471) (lf 1171471)) (node (lf 34637770743823) (lf 1135024762163822678) (lf 34637770743823) (lf 34637770743823)) (node (lf 14430134419) (lf 1153022669609173012) (lf 14430134419) (lf 14430134419)) (lf 13872496543863466164280)) (node (node (lf 47830836387863) (lf 1144034161180262490) (lf 47830836387863) (lf 47830836387863)) (node (lf 16577405079) (lf 1022425976996937748) (lf 16577405079) (lf 16577405079)) (node (lf 122610245066907) (lf 1153011675298037792) (lf 122610245066907) (lf 122610245066907)) (lf 3514795)) (node (node (lf 18144022454287) (lf 9150422825756193669166) (lf 18144022454287) (lf 18144022454287)) (node (lf 516129) (lf 140752723427366) (lf 516129) (lf 516129)) (node (lf 57731273498697) (lf 7674728336952530599984) (lf 57731273498697) (lf 57731273498697)) (lf 3350935))) (node (node (node (lf 598023) (lf 3506557) (lf 598023) (lf 598023)) (node (lf 15503581351) (lf 9150548933142830039098) (lf 15503581351) (lf 15503581351)) (node (lf 51132458688525) (lf 675618015605342222) (lf 51132458688525) (lf 51132458688525)) (lf 2056439)) (node (node (lf 1187857) (lf 981886982408585274) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 1144052852273938528) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 7305631311597431685142) (lf 1761367) (lf 1761367)) (lf 141303956185273)) (node (node (lf 3825410069) (lf 1135033558995271782) (lf 3825410069) (lf 3825410069)) (node (lf 8120639529) (lf 124804636835862) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612319) (lf 7674701306558673305632) (lf 140202699612319) (lf 140202699612319)) (lf 3211535)) (node (node (lf 122606352326811) (lf 9298185929530488422446) (lf 122606352326811) (lf 122606352326811)) (node (lf 1613893) (lf 1044959920468590648) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 7674728341350577111096) (lf 16712016101) (lf 16712016101)) (lf 3457359))) (node (node (node (lf 1384601) (lf 837756401169678366) (lf 1384601) (lf 1384601)) (node (lf 15637749927) (lf 9298185936127558189114) (lf 15637749927) (lf 15637749927)) (node (lf 44535523139599) (lf 7674593210272011567118) (lf 44535523139599) (lf 44535523139599)) (lf 8389566517)) (node (node (lf 11879456909) (lf 112159246516300) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1022421578413490188) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 7674728322658879438870) (lf 122609976533143) (lf 122609976533143)) (lf 2056379)) (node (node (lf 1269787) (lf 7896044219945569435678) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 1022408385615937568) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 827491) (lf 140748226527264) (lf 827491) (lf 827491)) (lf 3326231)) (node (node (lf 122608365592719) (lf 9150503893848021368884) (lf 122608365592719) (lf 122608365592719)) (node (lf 56630151028807) (lf 1022431477910601798) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859787) (lf 7969930293024530235454) (lf 1859787) (lf 1859787)) (lf 3342681)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 9371972909123995729972) (lf 11208532131) (lf 11208532131)) (node (lf 5973286981) (lf 17181728990) (lf 5973286981) (lf 5973286981)) (node (lf 16040911023) (lf 140752388145222) (lf 16040911023) (lf 16040911023))) (node (node (lf 1206973497100812292) (lf 95666572099630) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11476967565) (lf 9298276018015710412876) (lf 11476967565) (lf 11476967565)) (node (lf 114912656949392) (lf 999917874062229518) (lf 114912656949392) (lf 114912656949392)) (lf 16712130791)) (node (node (lf 1243006692703223812) (lf 1026938371845161046) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 828761849185206420) (lf 124804099964942) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564384921) (lf 1153018271965249562) (lf 14564384921) (lf 14564384921)) (lf 9445881521099733975230)) (node (node (lf 10805797013) (lf 9372080983420424912926) (lf 10805797013) (lf 10805797013)) (node (lf 12819325087) (lf 124805576359972) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563297027211302) (lf 1153040263003439142) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260711))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 963872580610670650) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 1153025967607234572) (lf 1663051) (lf 1663051)) (lf 974965)) (node (node (lf 43433863667727) (lf 1035926879402246196) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510351) (lf 9372062999808240975958) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564352149) (lf 999913476418306068) (lf 14564352149) (lf 14564352149)) (lf 141303956300009)) (node (node (lf 10256777027746147745798) (lf 136348502524000) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454247) (lf 1044959918052671508) (lf 16577454247) (lf 16577454247)) (node (lf 1126021967331868826) (lf 7010555469509138186272) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3211529)) (node (node (lf 34636831121423) (lf 9298077843139431333934) (lf 34636831121423) (lf 34636831121423)) (node (lf 466993) (lf 1022425978875985968) (lf 466993) (lf 466993)) (node (lf 66527500738633) (lf 936845485690978352) (lf 66527500738633) (lf 66527500738633)) (lf 3227973))) (node (node (node (lf 598033) (lf 3408255) (lf 598033) (lf 598033)) (node (lf 3288670247) (lf 8412697184591615311930) (lf 3288670247) (lf 3288670247)) (node (lf 59929625468997) (lf 7010456380421731205134) (lf 59929625468997) (lf 59929625468997)) (lf 2056419)) (node (node (lf 5435957263) (lf 1035930177802911802) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 9298276032309361573990) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104419557713690646) (lf 8560009908611962896406) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 9445854497302812360888)) (node (node (lf 5973155865) (lf 1144050653854679160) (lf 5973155865) (lf 5973155865)) (node (lf 16711622837) (lf 140752723296278) (lf 16711622837) (lf 16711622837)) (node (lf 1144036915530088606) (lf 8560145022098342395936) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3326223)) (node (node (lf 105014166282383) (lf 837768491972378676) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681079912863791333380) (lf 1022431477373730878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016073) (lf 1153030368606601272) (lf 16712016073) (lf 16712016073)) (lf 3211601))) (node (node (node (lf 1138699) (lf 981871589245796382) (lf 1138699) (lf 1138699)) (node (lf 12416589993) (lf 9371981919621785370682) (lf 12416589993) (lf 12416589993)) (node (lf 12322785372643846045710) (lf 7010591488410552565774) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 2040053)) (node (node (lf 14027202705) (lf 1035940073541779532) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 1022435872064864268) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571222) (lf 999907978994302998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140754468946164)) (node (node (lf 10404368998033136959498) (lf 9150422816960100646942) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 483381) (lf 1130507970812559392) (lf 483381) (lf 483381)) (node (lf 1859779) (lf 1153018272636338212) (lf 1859779) (lf 1859779)) (lf 3277083)) (node (node (lf 8191210140627843072142) (lf 981883680853704756) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 98530627489893313900199942) (lf 140752723689542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1663147) (lf 1153040264614051902) (lf 1663147) (lf 1663147)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p30020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dbe1c489da9edb212c3a54f578db63d5a7b3c1f506953d8e0a4834a9ebf05c4612c0fb00f92e9646d894b0cbe195c2f8864f0c6e18d436f8f5f04fe03fc6128ba500fa3a4c02785ab1ec6255a612cf67174b00ec01e8c25174a16145fa4f6781fe193c32b86df04fe3d7c03e8e930be2197c32b85ab009e1bdc7b1838111c13d8e6128bb90b2e300246dc94b0cbe195c2f8864f1ec6236c2eb86370c6a163436f858f04fe03fc01e807d1ece1bdc7b5c385070208e44584f678dee23e6474837f0472231a46dc94b0be223e446d827f0bc218da4a5c6570be2193c2ef8635086e1b7246dcf630bfa17c47b3863b11b6252c4a6807d01f20a9a46dc6f717960e041e188dd11b62e447b4c0fd00f93d9e7b186f71ece0e0446e88db1e993d9e7b1894b129a3d3247ccf630cae193c36f85e10bbe2f6c1e083bf17222f2c31888f89ecb02bc1534f638cae1bdc3278f5f1ec61b845ed817107822e427b1c5d706ce3d8c53b837f14393d8e1b385d71ec30e141c089e69ebf195c32786dd02e61b7a47cc5f10c76303447c80fb00fa3a2c0248c01164e11e44884f5d87fa24427abc64f0cae1b8437a86f31ead3d6e3a5884b0edd3d6629386e09eaf14747aac55b184124a6495892900f91e463c8873e8e871d0c08f88330ecd3ace0328eb30fe93d467a887409ea71fcc7a8c83b0fc123e660685fb007a00dc2378bf5160e116c47c479390761e4a7a7c94f12a201f27a6c2f500f93d2e0b9807c9e930bb430d82dc89ab12cc1e8840884cb099411444cd899a194c26a4f479e5a150c30084bb09720a44146802c9e8b0f441e684ca9e870c341858eea9df71bcc3108efa9e831bcc352861d0e393a0674087f89cc31bc47304f3f81f6085a3f4c8430fd11f6640a87d89e7b05cc13f8f3b81fe01f279cc7bb0f69208e41a88229e6f128c2964f358dde05e42984f3390a22032773c6f7074a1884300853908a2113c773837c9d8b15e47624f318d2e182c3834f2f81e2033a773c30b1dcd3cb62fb86650a853cae1fe859a9dc31cec7704f2987ca00b2793c27f06d13c9605a81ac9ddb10d403e4e4988963922725c6f71c8e0dec725830b061a3bb2726c6f71c991de642487789e473acc0324e478dee17fc14c829b1c8d20b641688510fa51ec640487b09e43128c26e482f905e17b278fc6190e353c76256853c9e371a9c38d4f198dd21a643854f158dee3c5429f4f178dee06542a0853f0bfe3c56334837c8e6b1cd44274ecf860a3b3a72cc6f71cb13b6637684430c0e3b62789c2950c013c461f7846c9e1f195433484ce9e1b0a3c785c0b5054d3c2642e87f89dc31bb4298852f0bd23b82386c6eb0e193c1e308870c90b71cec5084813817e322239dc6e910b6217c39d8735109a1fec78347378e6e204a783c5310a5e179c32086fc9dc70e7c37b8ee29e0b1a142674ec18dee0c147604f038dee0c141cf837686f31bdc1bc4f01895e12c40164eff8d5e05241a745038d5e0d3a27ec5030cb613f277ec6eb0dfa3adc384c6eb0d2e182c384459f8af2167a77dc3a50e393be61d5871c9def15f42c0825890571cec41585ec90031cdc4004ef58c0e152c779c6eb1de21bf4426873b0ff2216c3dc4ef1888a1844375863f0c821c1c73f852c9ddf21443fd4eed88a2113c0164eeb889a11240164e7f9cfe1fea774c09907a6045c0164ee7861a00b2772cec910c13b8e182837c9dc319143834edf8afe16040164edd8d321c1a3e7c8350f9d3b6e25585009db3217c39a87fb10b61cec426854b0dfa19042964ed78dd61c2275dc3050dee0e7c14a8eba9dab0e7c769c28f060a1bdc75d4ed18af63a52767c6af02920d22766c0b505493ade75b885a9d9719a42824ec990862082763c2870575395e72b85ec9d8b0ff42cf4ec3904620d43f54ec1873e0dd275fc0b505511c1e37587069d7b05cc1b44ebb83120df275cc7f91d6f217442647a7906a1e9a75ac0d501a6008c038814a9d6720cc3a14eb1879a102a194c03b04e2087c11d431f863e19541944eaf8ec63ab64258788830712cc29f41818306001c0c04eab85fe0dd2754c6af02953a9e17e83489c8b1ab47224ea589c613ac3354ea3807205ac03e4ea18afa16943004e9f8d1a0c8a74bc04f1d2d3a76026828b051a096274dcd550836357a74cc27304e20a8a74bc3cf0811390e721840f085210ac2364e958dee0a3c3004e93809a09d403e4e918a721802747c28b1d1b112c3004e8b809e10bc03e479190961e42744c16f042d1f1e42487c69d0f0e54742c0bf03951c0637886830e013a0e21c807c9d0321744054e7f8e6a217a233c48b0882119a73ec48b0ae139ee0a484fe9cf31a143814e778af6163273ac6af0cd539ce37a844b0a8539c609981aa8f731bac30884450e0e191429647398e721ee2737c4330db939b6728880a8e071bc43814e6b846a01f2734c2390af60fbc2c94e678dee0a3c1bd4e65851e398e37b830506e91ece42887b29cc31a143804e5f891615b272ec6eb0ff21fec39d8735109a217c37e85e50e0d0de614783789cb71bdc0bb8e59851e0c141bd4e5790a220b272ac50b0d2a394e33983530d71394642e885a9c9f04cc1914e4d8d0a1c0a725c5430cd20dea724c4ad0a85391e2a184b9097600b2722c57d0c3e095c2d84e43879e1042720c6a90e4138fe22083fd08f9) (ReplayFast.packedGroup 6 0x90e02282428497011412541238062048a124c0450491047e018811e8803011c2004403808e100a1ffc04707fd1c2e375870a8b3b15e42ce480590a2205a3f2c85d10391f2e42e87e4802720cc00947c190661f023cfc8330f3d1e5641987948e9f20cc3a7475b90661d6a3dfc8330f950bee41d82fa8f7720ec3df479d90761e723b8c83b0ee11d9641d87648f0b1eec3c247ed902a1fb23e8c8150fa11e0e40a87828fef20d441747e3908621023d6c8430f591f1642188188f6f1edc3e247cd8f6e1fda3dec7b70fc51eae3db87cc8f53202441447a590121ea23d0c8090f411e5e40487968e5f212c3974799909620123bdc84b0f791d1e425877a8e5b2124396474590921e622f6c8310bd90bee3d582fa85131e9414440658e8e019239fc74500c91cf639f80648e631cf403240138e62004a399c73300251cbe39780128f6b1ed43dd88671dad1fee42f88510ff614ca783c6eb1e0d0dc637783708dfb1ba437e45318dda14c2299c6ed0a6514b6376852c8a5f1bb429745898aee16227d0c04f1f413e7e0248f9e92071bcc48148fd8de623f2797c0491e5d23d62be88f488df1bc423744d5809e13527a4c28b1e913c7e3798f1e9e371bcc78d4ea980963aa2758c04f1d613ebe3088edc83071bd40c14eab8dee3aaa12cc04d04b11036027840c8823013c208440b809e102a204c04f0811103e027840e8e3f1bcc38f471d8de61c7238dc6f30e351c8637987209c831bcc72045418dea150229fc6f50a7d0df637b837c8a8b1bd42a2453d8dea14f22a1c6f50a853c7637a8f1c844b160411243d58afe0f52068c04901a1035602480d48b6315f42d8414b8096052a069c04901a5033602480cc819f0124067458f8af6163a2c8c57b0b2116be2be85ae8b5b15f42d645ab8afa16aa2d4c57d0b5108ee01d823a87e300f41f843758dee0dd21bbc6f706ed0dee37b837a8b2715ec2c946ff8de21bfa7d1c0491f453e663748f989c931bd47244f7980763de2796c6f51e593bde0268ef6905b20b42f6472d8e5a004a7d6c0cd01263eae04a8600823b019408e87630e7d3ea6206857f07a219aa25bc66b02323e9a25ac4b5096e00b27d3c5f90bee026c76f4f679ece0d1a7d2c60b0b393e8e0798f9e9f430f3c2054f9f812a033a7a8c57d04ae3d427cec67d0bae1b727cdc305073e3bfa7ccc6ed0dd62b327c6cf8d1f2f013c27e4f7b8882122c2404f598cfe3d62737c3631ef5163633e8e6f0b193e5635084ff0ca61b827c9c6a10cfe14743704f91851e06841534f8f8a3a13f27c6c6a109fa13fc1e8840a8dcf12ac26846e58dca19343734f8b82ce05943704f858cfe12b43354f7b86c201f27bcc06b003e08ea7abcd5518d211e46ab4f338cfe149436e484f9e66213a5d2c57d1ea1240e34e88fc91cb0ff45fd48c5918a23944818ba5070222ba7aac77902f93d462e6869f11e9304630b8636981b0e8447e4c018cfe1b7a3ebc8350fad23961c288c5974a2314481837f11c9240e01b803b12052fd6176828b05492e963408ba4977317d431d4b0788462c1a5d2c03900760bf41af8324972309745da4b079ef601924a5c2bf058a0df2483c0651ef60292481c28f055123f630c871c91eb185c2d548f18ab23c7a46dc8e506fe23123fcc7f910ba202c2b648cb8af6232a410c82110861f52465c67d0bae163241bc03700760aa228bc20b1af111be2fe8ba50a2e00ec01b88cb129600dc01e85fb08de20dc48148cb8a2e00dc01e8ba50b9a236c2fd86030cea2c1c2378037007a1bcc4658837120d232e01b803d0dea1bdc41b88fd119623c447a838d0a923bf2583c517006e00ec5d285fd129718c4152481b906a206a41bcc0d17ea116c58347f38c16166a3a0c83b0e8201923c7c7e304221edc3c7464f9ea2019228bc51712962e942f085f1177218ec41b8f570c9d1e4603287910451193e606864f0cae3de45c880e90d623044211815d0ad6125c3f0883b0fe6146228bc64f0cae252c5d285e10be22ee431d88371ef217343588c0d172203a47aa86e1182205742b58517081e30040788f848a2f303460884230cc2195c26b85170fe620ec3f084991f16300428080f102ca01f27c5ceb117ea116460c4f559eaa148c03e80f1180213a46104f558dea1bcc7aa4f89858209627c2c36300f93de67af8c250dc11fbe3f7876d90921db2612c16f184920de024804f1ef21b6c7c28c011f11192e42888370c9530066068c0108f22c9a7c4c6610096013c32b85011216304426c8c009f0b012c5b04f818a923bca5edc47909b2242a5dccba50bc2252c3188bdb1f022ee47c24f8791c20e0c45f4f858cae193c37086611d46133a3a1c74300c93dc61088f710ee12ee66088bcb0cc2195c2fe85f100960124026804f16c22c9c5dc82db1802140415884d911351fc63f8876390961d8a7c0cba50c6203f47c04a998a962a627c1c41f0a313e065e583c317213df6032809f1ef73db439f4bdb8c621b6c7be80fd17b63dec5e54f7d8db618c42f08f7c9eff152c2a488f69efb2f6c5e58f7900fa05c47bdc3c517213de6026804b0cae198c1a54ead820a04f23a5cead0e953dbe1c68f6e9eef012c026834e907319e442188390c953dd641d87f29ee71e1c3aac8490ea93dc641d878a8e1f1a5c305850107e61c3c772859a9d871a6c26d8ec30b35)) (q (ReplayFast.packedGroup 6 0x16603985e30a3a103a02bc081082a355402f8063013e1d343a887490f261e9402b82e90455015e20a8d5500be016402b806307b21cb4174c219043634e42d18259055a0ba287fd0ff000e020463480f31aae436c6ac806100be13146588d5b023e11743b391018e9e029287fd0db1ab2018402f8b7d16fe131425e84c321e632c4082809f19aa1d343b28123062a352487ec337065a19aa87dc33b0cd543e602f806321e6003411590f78f2643d63a6809ea1e7436c6ac806100be131465890f1813e43be844811ea1db086c11550eb820e047a874c05f00c60ac404090e7848a02847b6879aa1af435c6ac90db8846355c21390daa1cb32c418a90e0a1c720bc3b78763023d43860308063045a048c86fc7970ed1431e04090c6a1bb3db43ab50d78a3e434c6ab90d71aa6108486dd0cf1abd4366090908f0279435e28f90d31aae104c80390cf1d354356038849ea1a7104c20b841d1aaa401c6a950d1860600b2867c62d1ac142ae8558758a18f030c8638756a19b04240bf813d0ee21df2865c413082e108c6aa8d59079a1024864c4e91ab9431e7b680a0a18b05fc3bc8748a187022407680cea183199c32c834aa17f0a3c73382ff061642f615382a9217709e411d50b981f63a22776c03d1dd942de52a8381157542d63f68846a1671a5428584daa1631a3478084d0a15f042409d50ad810a030a855c771027542a614582daa14f1ab42d850a58f2e1cfa2e3c73f0f52171a851c6970e123b943f950a1823200b2606c4291819427e34b87091fca42763f18860a137086c1145099862e2e8277ec6751df9425e105870d1cda15c284ac6f7060a39d2843c305210d424e07780d2a1230484847c7630edd42363098ed68fb7070463447858f0a1f6a845c2691e4542263a78766a10f0e7414a837ca10b1fbc28a50838d221c2a323c6a30c8d420612b834ea0ff043c0a5507d8c8a17a42964fcf86be3f3a83dc7050ac141d643288571e731c3438585e50c7e1bf2401c3050cd5191e34090748bd71a4475b43998d1a19aa1b8c80310023ce443283990e1a1c2c2f5864706e141e61cd86130e193f3e17e8fce90671aa43108832a0ef0c1c12c507586be1b82839c2fd06be0c82838c28b054d41be345866aa0db08e4193506b82663a7a834c4450c2a1212833c4431e693f5e3458fd69d6f1bf475b870a9dc302240164e5d9cba3b82832c2390b1d0dde17f8376a0c71cec38550618d1a04cc2684fdd9f863f7426e4e698d1239a282fc7410eb1417605f86151ef5416e3378fbea0b317fc1535057888a02fc30a8480a0ab01d410b50538d1a04cc26750518956133a827ceb90a6141361f284caa09702d4824c1330361411e39b8846a08b0bfc191504387263c1a820c22f051a3afa819c6111e0e122c8198f7aa07f08e42c9503d832a392a81dc44b203540e63858e6d0add40de2698171086614a281ac28f06e940ce0df8570a0630bfc335502f884a09bc327c64f092940b6348866f203140ae30186750df940a604980d4a04f0a3c75550258532408e14d8f00a04304cc266501f845e0a8a80ec44b1e39406e05a8470a033397429685e70bd21bf475b8706a02f0e4c38550158a1615ba809c80d10161cd472890118dfa1794383500f87e616a2297c8010a5d403628386b4a01712b4265500981e60b72803c3cd081140162a68fbf09163eb442b4f2982660c0479484d2a007215c39b8f46a0031874352842d087616a27ffc4ab09953ff60da8cf49ff735bc6b4847918e53fe60878ea89fef3bbc296406587ba1edc0324ff58d6a1f963f2883c9fe716cc35a4ff19ae635a426c8ce08b1b176c2c643eb87d639da7f7c64b10bd3fb61a883209fd702440664fe98cfe14943704fe78e6a20fa7f2c6710b6a1ada7f1c7e30ff93f8633f86dc9fbf136c7eec7e90ff93f6e14a83749fb3024406a4d7b9af635cc3598d509faf08e41904fd58ef60f727e9c26f04c221027e8c72f0ead3f3e34083229f9b1db43984fcb8d1239da7e4c0911e5d3f1e04880ce8e371a7438d4fc5889614f27e1c5470886205a7e0c5471f113efe2a68fbd8c0e1bf2421c48b10853eee3378fa58c0e152c7d28fb99d721bf27dbc0f301a53ed63eb87fe9f67142c71a4fb189d214a27d6c7370ad93e96251854b1f13110c2964f8598e606f462d4f47841615ba79bc4450a593cae22185309df31a24773c3ef1ced3b0e303854d1df93ad628586b49d5b0a1c1b84e438faa38fe3f484da9b3f03c40694c259b3e165c70b4c0d879a103209cc5b50d6904de09b81390e5a1cc2387c6eb0e1d241e017890692971bd47a348f1852a3b9a42ec0491f5921462bc8ec28b1b15ec2c6484b8d363caa424c04f1c85210e3068e3e908315e47d2483b8dea3e1241ac6f3181920ce3798ef890631bdc4a5482f80863ab23f9c5790fe520a637988f0903b01347c4481984fe309240bc6ed1e6d09960198264902b012c75a4809886e127a2c3c5770b0d166e2bc859a845700cc115422d806608b2114c03304510f8e01a83e287bf00d41ef43dd806a0f721f0c03507c1028e01780a2813f00bc04f40a1805e0282052c02f014904fe021813e827b010c09e41438086050a0a0c043028104ee021813a824300c409040c180820302062c0410189030e02080c2818f01040634245808a0912123c045048d) (ReplayFast.packedGroup 6 0x1ec419a83db190525263598585129125763e087f491470c542c288ba89f3011463d8047192e168c12b8cab0d6625741c888a289eb13d427c866aa167128c859514984760ca413e85aa86eb0c2c14c8374a28f1b0c366866aa28b03d423851438c561802100c04b009208028a0c44b0a8144fe2518532a27b0e84720510da21a20f233dc67b0dfd44ee0f785609fdb180c2da8feca2731d6c3bf439989560e6289bc6990946406289ac533100221947d74fe789463f9a80cc5492031212e2bc884aa2670ff46b4513182c6052a29bc6690a6e391c1be4fe78a923ae637e8eb91e6d352e34a85490a161bf47f386b49a8335046ab83b91a9544be3518802a25b110423e512b87ae161a401c6f7100544a643087e30d694346146829121a11f9635a87e50b35449e2e486170c69449684e8ed6a2470ff47d788630fae11f2890c3fd10a1447e37986a9223b0bf433548cb87de232a811c66921d2408c1bd4fed90c6218440d87e30b121adc1138fec9dcf0fbc77384cd09a610ec88dc4ab0a514466402883ea22f05c488ac0fd042d444e18181270645016615582a7045e0162888c4ad20a50c7e099831ea21f196c371510d9ca21c1a885c1331f9d44260ca8e48a20f165c71d510587de134a881c4b31ce51b3e2f088c500f91b162e6840e8223044408986cf0d8a19aa87fc1c1218d43e615c8242a1ef1b6c36383350b5543ce08981110cd51eae3d5875e819b033439850f1820a04823c7c0e90f1e124a874c30b05320dea873c4150796047c3a883dc848b165c12250e581d21e2c10890e18366430a86fc0e1005e055409187670e9e3c8c000c00101411e8e3d587a2819b1db43a2813b048606cc15680cca1b703840178043020a1d0a86bc5ff08e1434e36d843b0b26178a3bbc7ab0eed433e1e583dca197011c0218cfe89df13bc6bc50c987ba1ede3db87529dff01dc2944ecb80e214a2612cc251c6d003609d800d04853a6e3ab8f6d013d3a2e256818b0a7d35567168e350aca38e26a9c42f081d34d6326865b099d1e962f984708ea31edc3b5472d82e214a22d0c15921d513be71685691c71139620d874089871abc0a48ecb1dfd12f6356861f04ae16aa1f1c5ff05450d363438702868b0d3432e834487b71acc1ac4061897a130c335400f801e34fc03080ff1aae10748658d5280c3003c69f80611aa6108420e8d5f0c62355a030c00f1a7e435c01e80611aae105c2128d551abe0a047454061801e34fc3188e9b07c611540078d3f082600f486b804f00fa09e469a82731a72086c13f8d4907b630b46af90db1ab2018402f8063098a32c418a90e1024616dc3b087670e8a1d3c12280a1055a01fc04080d118d10f8e0078d3f082600f486b804f00fa09e469a82731a72086c13f8d49079a436c6ac83f1098a160c872400f87c6355420b800f1aad0f8e86d8d59001e355c86490d2801f003c61690cf07b7104c6af84250842355c6a980f9022b11ac24f4019822a19aa007c00f00310ba6082811e80333a6c6af84211aa6104c00c900680b30a440164019a1b643246ac400f803234d401d90db1ab2435c209827d001e1b3c34484c30d1a178c6a98d5b1ef208ec1948595083a118403e82191a72355c07987a4801f006469a827d21b6356486b841316fa2dfc0078d55082a354c25e858b04ca19ac11180590475099636285e30d5614a2007d0db1ab2104c00785a109de103a007d0db1ab2104c5be8b7f001e0ba4132866a85d30f44272840884cb006469a805986360162007c0191a6a09f486d8d5916fa2dfc0078d53097a162c3358057844608ea007c0191a6a09f486b803b1d16015c658841d1aae03cc63482650476160c040806100be027c3a687650f76047c00783e308c2356a132c081003234d486d8d5900be018c2098b7d16fe00ac10c821f044634e433582b109ca356c20684610b2a439a02cc3bf1a91015e00c8d350076436c6ac90d700be018c20984c51aa6356c2108415083a11846af8d551aae09f474580f318d20204050874d0f3a1eec02b85950b4634e4158824880af01642c183e30792102a00cc72d1aa60ba402b801919620f6c13b8d3904360a0c6a4805f1ab61184052874d0f260c44132472d803232c486d84c51ab10f6e01c90db1ab2435c7458d55082a13146a9422b800e027a00cc2e900ae435c396822b0032355420a8d531dda012c0248cd518d2041404090f28457018402f8009001a43c200cc05705d2435c027872d1dda354c209807d002e006486d8d5900c2017c03187510ece047c0918007020a041c18a809f19aa34546a4874d09e21e4c0a5840d066a08ac0f285951a720f6c3d2d0e918d11d4602f80630e9e1e5405283db04551cb6030806304ee0a0c69c8d4904360c5409183d9a1be08a2174c05721b63564030805f00c6104c6af8e9b0842354c1e684c519620ba43a6809f014a001c0048455023e0fc43b385830f2a08aa174d0db1ab210846a984c5196200f486b806100c6104c3b2879d023e048c003800d062a43e46a485b71d26091c69c405780ae357c74d84250842355c6a980f318d2020486d8d59082613148798cb1020a3354278900680af43fc6a9841d1aae03cc634808100be43dc03990ff1aa610746ab80f318d2015c00684151aaa436c6ac8063082608ac2c183db00b216542d190e91a71))) (q (q (ReplayFast.packedGroup 6 0x48ee0c8818d1dbd2176078885c88cb110423252398ca6196c37052378856102a765cfeb021242aa16fc0751d950b5e16f85f505ad48d62a085430966158a7edc3051fb548c691881caa46712cc2a9853ca4631e0c432522f8caa0d22916c0ad24570a4404d4e15993e388c23c8e14a453185c2d452278a86075c29e5225901639447d7522387fa16d4428517b820a45ea174c14d05d1488675491990cd5487e27b814aa43b3db48f651e180ee01cc10b43d987b2048208bc35923c204ea00cc1170031486e22e921981024862864c2b92191486606c80a0a42f0c2408c429f853e180290ac21b0485484e01a841d1e4548461e5841507b91d2e3a580a0a41f10b403e520d810a46c28aec02f01d2053c0da804322ba1cc2905c1c5236148260f990c2a40f078486152059e46480e3c68210a193165c12450b188b643248d740178046007400b80292161480609f8777080546a60b891a8a3ff162c2f1495d92ba144a8fec173239147ee21d8528a3f303bc06751f78c9a0cdc191506f85fa41ba0a1c771028547d6082814d09ae438a8f9c1e1042d47c6082814d0eca047a8d7c0e5235d47be072845d23db020c0504f71829e06d47b8813ca3d70a0c03e51e9895a150a8f3c17101de085a8f2c52b0ab9478e0b88216a3c31ec43ba517b829a45ea8efc1d120fd47760eb8216a3b7175c31b51d9a1e6052a8ebc1731d250d0619c83410cd545ee08f87610eda45ea481c727120547562168408a3a7041475751d188b20f728e7c10b03e2052a8e6c333065619aa8e1cf6d0ef6470a8e5c4ad0a7d2236447888d00f947261418368a38f10dc29451c5897e131c87e51c388c20f7400580a089cb011c27251c1802e007403e4015802a006c03e51b583d246d28dfc4610141446e0388075223546f621b80fd093d46ee350869f081946e602383cb00c946de14185e2811f0554875408d811a023c30051b589da46b28d9c2b9018146c623c80c29fd70704856474380621d0a0f5c1eb1fd546be22d80a0a35b059c83f51ab895614128d4c03701ea01f23e4c77f0e9e0282164c41507960ffc1ee877b0f910afe15f82c90c01469e0f4907ea34b136409e51a3885e168c7d0422984361e5c11451a1808a106c2cb873f233f1e84123519d8066054c02184272115466e0a78109036a3dc409d47f182b2047c3f88512a33313cc089814aa0ab05c482a872c845b097410d822ca32f12ac28e867f09a14656239849ea327024c15f80d09d5f0844757811ea00f10a48034e8381fe3a0a8c8c2c304b20094068518f810a030274cce99103a0d228c6c3c107862eea5e6c3c1076e2f328c5c0911dbd460e2fc9182a3130d7c45d5187809601348605173841625aa5cad173172a0c5c599518581b62c728c1c2a921760a9a8c0c6510e0545fe22d80e5014945f61898157024145ee082813aa2f30f045eb517187822cca8b7d16f17e210746044b91a2e22e445d05177862e426a8bac0e10106027a85dc57b0b0242ea8b9c31306222cb28b8c26904c62e4a5ccc03500662e628b7c42508422fa23c8c21b0f2145ae8b5873ca2db03840748afca2d71d8c0915169863a22ea8b3c0411621459604480d0974f2e9c5e3825f17692e9e1368263174d4536216914ca2c701cc0388368a2c301e403d83688fdf04f43f78512a2bf0364791474b8e9608428aec76d0275456e2bd857d0506178c03c8368917715ec2c088baa2b316145c05157829e04f28aac04700862d4a8a9c1650cb219942be857f081614028a8c57b0b0209f411d514f85ea18ea3d4c7a90e7d45362be857f09d210328a5c0f90c7543ee17982830c6d169601c85a4a1ef1964333857d0b020d241a583a904b142160ec8348a0cb2f5c1e28bc69fd32e542c28bce9d670ca416c494981f2127a472c7450e61230632c86650afa012c027893b0a0a2474472890e917709ec11d48a396f62dd418a8b2a8d072e3c5ec83c51791169e17686368b4b04340458ede89f31a0c38143db8326063c01643438d16419219dc3690d62421409f40038086000c62d40559d66144a001c047008a325c63d83430b4616942d3805500061b7487b86de80072c94593804518f6011c64b83430b4e01542d1800307b6328419d80611ced0f6e0228c7b066a320c1a1833d19163d0427c40038006011463d833519062c945938047192e0d0c2d380550b4632ac1948c7507b632844a486b311820c5462684c121f50f6e0228c7b00060ca463a8b25164e011c64b83430b4e01542d18cab067619ac03084bf07b501560238c97008a31ec1a185a31956169c0018b27164a195434483350652320c63a80551942018426383db991e228c62643438006011463d8047192e012c5938b2506860cec19a8c83117613c427a8f9319421a2419483db18ea015465548bb9906011463d8047192e30346478fe90cfe1a241948c7507b632ac02a8585194222ec263805287b709dc1ed4fe9808e325c6068c83008a31ec5938fa9085a10bc7f48ca1129239dc19449499956323c63a859112910f6e21785e280ab1a2433f89490d66323c46084c900a70c546264003808a31ec0238c97164e2c943468003067613d2001c0030d1a011463d8047192e2c9c5928343067619ac2578408800704cc0238c97085e32ac2168ca1061e011463d800300a6015462681210ed2) (ReplayFast.packedGroup 6 0x3f02896c48b22594cfe1eb9060a5df185c977533d8c7211b42d9912aa01b1a2477c83ef0b66403426547ef82a61fba399c0330e6608b2999c68d0996133c1f49332a587181c96153378aee181499b533b87e2134a99cc5f308e54cde3778613050e1fda99ac43309a54bee97d932ea66704c403e45898ce218142c453318516186c17682d8a65f184476b532d8c264cb214ec29d0c014cb630889c4a6570c740d844058b9e1aac30b84050b514ca6055844d08e14c9e14782a6a0d302fc83453258c2e1aac2e485a8a647012c02481f8a1f709ec92490fa85bb17fc16e5321816e0b82415c615088220aa38fc6a90aba1c7a71fce3f10c14c7e2fa82a68a8b064c2288544a63b1844383459f8c16167a846c39721194c6e354930ca63306ac0d8808b033946461399190a62f0c1498ac1951ccd4c4e2a9929ca5530c1c95445d98516186c176863b0c6e0a9c2ec8948a4ff062c0c15233851649fa78dd2330be63c6a988c5ff089e114441b802ca61f1a9c33541838aaa060a986c6190e414c2e2ff8542a61300ec01c83268d0f1a1c88e53078aae4a72940c16125014c161c8908ca6074be44f2838514dd4ac679692b10a854c0635688f4a5ff065484352fd84e209624e0c61313813a3e37a861b1d1d4bee73f8f3693a7274c53883911361270630889c0a5f30e041bf8a189e27186c78952718c3649c297bcd771bd60f146e549d3871a0e244e952f58aae390278dc5531e354bce354871ca5e31aa41d688fca5df172431c52a38aae4a8a958c4b909764ac430052ed990e33c40dd8d5aa5d70bb41458f0a86df0dbc29952e985fe0a3c91e8ebf045e3d0a720c3ad1c814b9e2038452a5cb0eb4971c5591c814b860fc871503f54ad6082814d25693f367e6813ca5bf080c0d452dd851e499296dc2fd025a0d7419152d98c3a16a2969c6a70c42156496952d78d4e13ea1d3c3a71da54b5631092d3875e1c824b4c38b071225a27ebc2fd1fad3d8e22584709dc71abc7b14199813a06b20cbc659060a0e7c77181991eee065c76f52d18eca1f821bbc18906ed4b3e2d98680a59b04d411e834e8d031a8c340835f0dc5443e329910ea5970bfc1bd52c9884a1d02963c69f0b514b1632a865d0dc54b0e22087f6a583013402785b0a57f17fc152479f84861e7c3b952bd80f6096295dc21f06954ae610f8258a56f0e84813474b810603843a552b5a12204ea959c10702414ac614b829300594abe228844f248a00b41178320a0e71a04839508187524202956d0d71e154aae259866aa5530c2401652a78d5a16ba952c6ad04ae0d2a61dc32f05b930e661d845918714a8e0c591408e671e5c39943018b660d0a112c30104494a8630e86a50b5508961468224a53f17fc154529d8c420eac720506da0da26041c48966a53700640ce506d87160e3c4dc468b8d1641b26f0c3c3076a356a61ecde108b630f294cc0bf19014a5e0d182a8a52b08bc154529383460c741555291816a06c218cc227063136966d283c31a914a3e2f9846c9fb70e747ed528d809e101c016528b84ea0962840c6ad210107fe025804903fd3c5678a85ff0a814a2616c8f2f05c14a1e12982daa50b11d4238803d1dd544f689e85f51d813c661c98f1887470a541d1837c9fef3b742518ff710bd407e146901ea50705940a552818216052a93fc61b05da18dc15185b3044e49ea93ec4bd1c8a10bc26ac4d51d2e150a93dc6030cea162293cc53d07b614fc2a084bb08a200b229ec4b9089e14f293bc44b016a11ca827c4430a96413c8154225845e089293ac18924e70bfc733527185161802937c42f081148c630980bf24623b5a936c30506f504de02181368d9f177c367470f8af21c3a4aec41f12b908a61338228a3a7053c8e951b9882a46e208bc151022d468613191a09d5f05547574ee78d123b9a132c43304c93ea60278fa8a4a7109c9294ecb83823b2a7b8c1091ee1432613190c8a417037c905515d821245728e1c0e1238543fe06c90fea1b7053c86d51238c22448a869c28321a549462139250a49f055c9274f6980963da2906c0df241946c606f91b0a0df15ec83751a582a646928bbc25d22ed46460789190a4d7055408f50c781b2431a867c419219d49a60a990f0848b098c1224fe58d263f928ffc27d23fd495613e9254a4cf05c48e3522d889a48b200bc12b002d473e0b091cea137097484d484b8c1a212a7e9c6971fa5210634b8840905f053441747f38d2e1fca414c6a710512076139881c906b1aa441a40038082000a8b2c0ed22c940fe345903e9f4310ac7d04eb188523ac2932c3a11cc5491618192449e873bac7a1818d06f541c61769070a4c71c94730523f8d3a48fa930c215042601f21f5c5d907d53d2e13f8f4a904f1dec413525f8856103a8ffc43523fd132626084c90cd5497635585aea4b707cc7db52598086054c3a0519384c616148764fab8cfa163a3dbc0f101a2464c7d5406380c6017405287b707bd495e0798fc783da3f1a92ac58b0475494e137815f0e8149460af86b30a31001601a87bb0e8200141ee524f862a048a362c4e90d8a14a2926c455093d492e0db918ea49317d41514e8385023a0a04bc099012e1802923c6890b1d4916180802ca48703cc24f4f6982c63da24aec95d07b9490635388fca47f1c9c78f50318dee40c291ece671d2a)) (q (ReplayFast.packedGroup 6 0x147446b931b0ac51a1e343926311d51a1e46e804d0096141c3088e61276a138c275872911c619c4348870710c21f8c72986b911620d448608686a76b01a403687290a51187630e86a5258135ae0dd8d6508f235aa963c5cd258d4ece025804f0a094ec635783070cd5118e33f9094888f111c299445788c6115c3fb5231873648c29d7c6a310754eb626c8d0ea757054c866520f809e483a9d4c19506f14c8611e9320a74f152c7de53a5868e079c1a553a3836e32229d0c7091dca210250bc69b142d4e5679686f50a7e150c22784510ac64aa4354866a9e8309548534ec5871236d256ac0ab08e529b62be857b0bc524f67a082588c0b4e5449e838114d917b62bb8605088217b2185c5b10b560f3c937429986160a641be4a178c1a3b1249fc4450a6124f649e8a171cf20e1456a493d927e24f49aed2730322063476f902705fe1a3437b935d02660c9c1178f0123994e5e045802c9dfb180c77e53959cf22b52955c6f525551ed63248645072e1ed475652238c1a488a3c8c0450f214e3e30c863494c3180c2a68a60a71b128c0bc8532905b15dc302882d1ef51e060bc84451d0e1e0477787b30a66192475647e58d2a0ff430687e49ab7356c9c2cd770e2a35d275ac6951d694e0639b937d841615ca952d2a507614dde31a863701fe127a427c84f0ae14d666dd85851afd4c2e0698c6e993f35c48498c9ea59f16cc1f992d8909f213c81552cd8b6a1fca3f2c5b50fc9291e11e8a46a597099c93d529b8702290293bc257266142463088613135541060ca930b259540e60bc81ca9eab0e0434248e591ca092279ec691202d39f630983910e19138696684e094fb218c83c4a7ba49218ea539c105029a4242535c4d9039d291e1718ec6946f3d543b0424fa6620bb412786370c7610e42f149e9a6b220424dac4452709163633e86190d3a16323d4c7a90b8925f6105839320712386216840c91bf082c73e468591be23843428e7926ee29f2342c18312fa29ac10589e9146e26d4344868514e629f4302854d148e2986245929a936b27a451b8a6b1cf229f42a68fbf136a04cc9c749b594d626d453092cf14f527a679e937d11c226d45308e4911be0f941ed8385208227a279ec9b524ee298253fc3e524ed29ee42b8737095a133c283856c936b060c4be89b5146e3cf453f938114f61a4473c8a7d1db2405a7dcc6070a8e191431f8fb91f814e0679e8a7f14d626d451b818312fa0e4c8ed8a7d26ff1ca473051db8a8e3b6483a870b100219147e04f3d9e7a476c3938a7aa3b726d451b8a6b23b64e0440651db830625f4535820b136a28dc2a392cf0ae13cf6523818312fa29ac10589b5146e151c245857110221f5c82e938c8b1b175c8ed8f9d0b1a18d479e86dea59f122c523529b8cea1bf4427857094ab025c94d49b594d64dfc73c89b5030625f45358a7d272a2154429884d10ae206c3f18f090e6e4e5c7a3938f0a0e29ac0999053099a12ac1eb83ef14aa29cc28586750b0e4b3c53d49b5830614ac71c8561030625f4535820b1aee20cc4da539fa1120ba24daca47030625f44da80bf212632929cec50b1c654e6e0879399812206729cbca6b0a92179c301852d14e6128432086451196403453d5395a05629cc77c83ef016a18b423a539387d213329c8c4791a0d4e3e1c289e8a71b20cc4da51eb887247aa9c5cca90376343a9c4c3530ce61ada9c2c6111fed4de62ab923ea6e71c8c730480b8d461b8a0c1ce7914fa4de40c1884d26e5060e4058a7f030629547288faf148d4de6535854d0a9228dc530931b83163922405ca7d10164a8e1d6931a90174de453d866f0306295434a8a6b0a164a8c2ab8a4714c243443fe8f090fc6202c35c83c10add4de639392f0a6e7237c470838520564dca951ca6b0a9a15249518a36a6ef0e1433a937393d240fc53952a3a5462982304c6910e0d060e535937d148e4e1451b938714fe182453d818326ee21347848e510f72298425985551f89060e0c1854926e54dde81588cb14e518269c38a7f0c121a44383885f0e6a21843f1866f270a28dc25593770aaa29842a4902b26f14dde33793770c064de29c2d38514fe4e1e30c92e4a70b291c77a927f14c14e0e2a4902aa7031cd482d937ca6ff15249bece7914f94dee73c872aa6f3403453953778dfa152480e8a60a6eb12ac28e84fea6e3190437e41838a92060c53046098c124dc44da861325ca29fa9b9c18b14c14dc69698a7f0c22291a3c8c25d0f2100363b8879d00194dbe04080c0a6db10cc01e804901e23d2a9b5c3bd1ba94da63958636a6cf0fbc23a53658a1640127a1c28f1d7e02d41f782311e8611ca9b1c68d064d4d7609990458d1a4112868c4a31e6d40fe099903f26ba1a2c1f390d0a6c304143a150fb85e643ea789c6f71e251a1e37886869d1b1bd4746520b810a482a9afc699265d167e34b859e832f17e40cb40cd808a03327f6c6751fd90cee0a9833a9e531954794535d826640fc11c82a90d160f9c05492448b1316d42c48fe4a6b7172477c5119a2323f929acc7d720b94b6635292d8a6af3bbc40b5355891611929a9c80d0ad920b6220882ca1b3041486c535183163c929a7c42700a9162688c8588a69b0bb431c534b8b664d262438638a68f0f341f853459bd637942b48d508b4f186c2d35343886e0b7c24f53418c82) (ReplayFast.packedGroup 6 0x461c3338323024e029a0f3c8c50076461c2f78a1f0c72079c85d4a1f8076461c32c85ef0ca2177c2f086d5229e18ec03e8f8b1d31231650f91591189287e32c86510dc618b437048c58f52287c32c8651118a1b7c3199064943f2e34462c6310d0718b434147a98cb219442d988c5143e1b8c36f87a90c66393c8a993b922b300ec21b91870cb2199c07e817100fa09c49db8346a2a719642d986510dbe18cc8c64e4f8cb216cc4628651143e1ea436f8633129d11ae23583f09533199432884d28f532a6450f86590ca216cc46286e30d62461c2f785f70af615fc31c8e9902ce393c7a78f4d0f5200f41f8847101ee0bcc03e4fe997f215a45fb4f4d807609e47a647a98bde16cc31c857d0b021ea47d4c27305da09623d4cfe90b6645bc74c86590cce0d1c73587a89e9f15f42bf84f1081939ae07d93b49c9f19642d988c50ca2287c29286e2973315f42c0881d1d32461c32c86670ca242ec150832302164a048e793a51f4d1ea61378b99210a056c72780451cd62e745cd80e90b2e1ea2735c58504362fa45f380e92341393e5c985851755171e10685c695334f4c54c4a1f918a3d3c3338651143e393c85d4a1f8afa2a6446286670af619441908385143d029e76f857f00b2029c7354f4f8b662b6e2f79368918b16cc2f788c527aa18da4a7c5f9054523164628a9927aa253c2be91590b6617bc31a80ff04fe16cc2f786350cca199c2bd857d0ca20e1450f835d261201f421b843120c1253e2d985ef27aa18d413f857b0afa160456d894f17fe165c5db85a704b1253e2bd8951129e03fc13f86590cce197c2be865108563d3c7a591531f514f56462872aa7a715ec4a8894f0bde17dc3338381247a29e28acc9590b6a257a570c6650ca2133a462ca9906be45644628ae0a2b30e144644ae195320d7c2f785f70cce48f456ec381070a27ba54cc5b30af62b742be8ae10b6a2b8c4b0ca991456258c4b081e6a10b45645ba41e78d020d7c32886590cce15f42c08323064205b4842827905420bb474c82f504b2042c03e83470a42473c0f39280a10b199c32883232776421488993d1834a067c7d34a9995324f329e7c1a523054f361bf8a84a76f4ed41a54ac38a8e2b3254cc96112c64eda548ca910a922a62548cac30a9a2a4256ac5f715a94f0e2c0857f27854f2e332865109954f26076807ca78f09dc77b53c58cb21994333865f0ca2076c0ea84b6a7870f6c796508582e203bc32c8667042e077c84253c19dbe17e405482a883cf079c7d353bfa47a0ec274cc6590bf2199c2be85811d314ef63338651064617e415381a5277746349dccb7b077e2de29dbc5ef0bee199c91e53b583b6085a74cce9921814ece3328651232f10cc267518b800e49aa7fac10f23153e6e34986710b6a3fd42ce435586aa1cf2767c57b1f35289621c8a6c943f28a450f85b514490a6e2fa863680df3b3c037829a9f3712ac34490948b3f3cc4772859e9d9f01bc0cb84629c4b35dc719856b1c51118e2558462874715a42b38e2480df01bc01c803d1f360e7c767827524ea465c1b4429b9f360e7c76782750d5e0c147bb814924ea06248b0916307460df4930829b01a207e29c7c51d0db939d69548e74a6a7210c410884aa05b128c81653258bbe178403e52258c9a194c9d947238e462362894ce27194611e470c506f9c5a387c23c8ca89fe7225c05f88768e473fcc39188e9276a39827f9c183009e012c255906e8e47060c027804b0e46235c7f984b320df1abc2824ff38e46235c7f988eb0306141c46a901d119a153446792251cbd3fce0c18fac9f1f1a9c25993b28e47233c39188cd0a92060c027804b0a0e11147d688eb0c223fdc7798ef111aa180c46e93250d0a3cc434b88610fc63e3c77c8ff311c53eb6034806d247e1bc429447238a0e233c37fc48b0d0d1bc635384ab27651a1e2a484e326a5060e0c188ce89c73bbc39a8fc10c824e9a0c1c1830d0e23a20c1c18309c619f446c804f009a147446a86f10dfe1b5436087231df216bc47588cd0d0a3dae22091228de3122c46588cc8d0f138c0c1867d0bae3dac2c744e380d201b429484eb09c6238c0c186870cde19cc47488b10de241ba343c06900da14a4471818311b2141c73c88e9200a233477c85b30d0e23ac423c69122521822343c5b311c618742a985590d0a235c43b86930a921ad48238f468307013c026850711ba1a1c0c188e9108e1c94316872911d64a9c47186850ce21a4430485b52251211e0c18e6111d1060e46e8675009e0134283884711d6060c7d688e30d22182443087e30d6a16cc2da925d0d093eb646e804d174a4edc342418380da2374034804d0a52158c5d293b70305211e46e86030cea019c343848711b201a402780490096187434288470e4e147446a83fd192e34047f388d70aae21dc0dd82171ad1211e30e86850cea2364034806d0a0e238c29486930b6a154c35a88d7108e15247d6468791ba2364283868711d219d49c788e32772214c42687e31ca21824475861d0d0a04e634981388c13184430453b991ba19d480288cd2056152481d88d6a71f237434388e9009a2e9434293b70e4e19d446c8507200a23349c785b32772207c425851d11a94ee63018675100a1cd42c3902b07ae1524236844b11ad4ede33a88d90a0e23ac798900510be233439a902b0a92)))) (q (q (q (ReplayFast.packedGroup 6 0x2a1c5e7c1a5177b406c56ac6650af615fc328919707e12a1e2fb857b0afe11c41f8806d276627fe094914e89272d8c4ff80df090e17dc2bd857f08e22bb41f8808108ba02842198753170e1ef42b2849293ff00f42c0857f0ca22be45a3870313fe245c9cb83db030a26340e38b8b16fa1e645c749ff95f22d1c0d18b2b090e037c2c0857f171e2a1c1ed89ff0a96152417492d109252a1e2bd857d00da01ac0268ad512262d9436a85e293ff243491d929a8a9f17dc243866502ee150c2a789ff0a9a152480d8a8693ff19942fb81770a8627fc8c08aa693ff153c2fb84870a8e406c8c08a888f331c542b0475f89da15722a7c085082e037c2a7879923621d7c3de84968f3319942bf857b08aa19441f88433099e19942fb81770a8617e4333865106f61c0c3cc8a4b02f22a9a3ccc54b148204cc1c189fe8a9f17dc0bb8487082e037c2fc86670ca2124c3ee87df0eaa1e64906837b0e06153c1c0901b1459153e2a7817914952eae0b193b4970315f47584b698e3a156a235c57b0afe10c42354b51980a11e45fd4b1782c6477a57cc04b021e4e5a56acb85170e012c0278183168e2f6c5c1403980724f2a0c1c6590cca0436025804f0a0100e60c184d717de15f48a684ed17ce45545a880390092013458b8bab15aa2e040a793d301b62be45f8841b0b2e098c43888850e6204343b68b69166b042409e4af9807201ac036857b0afa178c36a8bf295ab00e40268bab00d601b40c18bef17da45345f39369166a17dc332857d0ca2067c2a1870317ba14742cb8a6d17e100e69b48b35026600e49e78b8080734da459a803902523b7c03f813303062fbc2768b5117da135c0a793d3177a2da408490cd027a1dbc7b68ad515f2038405085471ee12b560c18bef09da2d440a784d727a64da459a8133007204a476f8bbd16d2042409e87730eb62b5428d914d17ce022458b920d12922fa25ded369166a068c8c1418397de4da459a86590cce060c9408bcf069e3b845de932b0abd3b865f793cb229a2f9c5e78bab0ca24da459a8183250243048b4857d21a62fc42cb8b510092019c4428b1703763a245c04bdd925a24ec2a48956979f060c5f7804d0aba2ef69b48b3500724f0a0c1cbef030607740fa8b81076e2f720c1d369166a2d440868b69030601dc0b590f6821b2fbc9b48b3500721964333810d030e07bc7bb8ede83072fbc9b48b35007219942fc86670ca205dc5de81a503c2078c1bd8bdd06da04a426581831f4d2ef60bb8bef0bf2199c5c0837b177a2f3a5f5c0491dc12f3e5f69369166a466c2b4856707822fa45f58bf3179e1b649eb4bbda6d22cd401c857d01d2039c06d8be9177a2c5c92f804903ee2f9c7418bdd23222fc41b68bab0b2e1a129ebc16d238d4f563428a5707fa29229e9d369166a06d40dd8b6922322c5a9e8c10b1dbd4efe0999182a233012488c53978b0215fc01b93969def09cc1618ef6a77b20fc35a44e584da13920f5c2c503d54ee63b1808ea76f117405253a58102027a7e3c0ef1f8d4da608d8a98944b0a0c36d8a24a6571c545f9523d83b2085a8e7c0e9042146261628d9ea2df0114131873ca2b7199c328832321750476082811ca2b309841215153830e3b7a589c0db01ce2c4a8a7c03927a1452e8a581b5036e2c2a8a5cb4703822c3288cc0390b0215fc048810d005942165a58b5d0b2e2d4a7c5c6751f493d365c58b3d1606436c5ac4bd997462fda5b2cb6517052ede0718906974730242cb8bae96cb2ddc2cb8b8c93b7308c5db859717fd258623089069193308c5f9858517451ea68428b8c89a3077c74440a7a302134439580a70f52308a053c4d1014e0a0c2be857b0bc610ec541915322b51346464896309a2029c2f789610dae1b3c07b914a92c32584464c4d1014e17e433388c913b60d7c0d1837b15b9276e2bd857d16ca0a0c8ad85e300da276a5b2c5ef16ca09fc9b44b6582d617e433383690702276c47581a306f5276e01b80a9024e3b7a464c0a71532276c4648a838af615f4141915893b7029c332865111921b6c26748c989a200dc05385ef0cce19441c2838111920d7c19382a126d123262f785f70cce27bc464923c89a313440538b651f16453c11383510f5215f41c093d30d0a2f6454144d1814e2d947c59119229e41c418e830f0f5215f454289db07123d348ff84d09e9b2cfc5f1833107622d740d992b489a3029c88c914f0bf20a9c1ae89631e9a0c74332865109a1456621a85e2a2a71994830514f8bf20aa288cc0a70bf222ec1544fa9950a0dfc5154f8b814e17e48c482a89c9f2a4456b4b6596ca080c05385f923064cac1544bd9a23249ea268c43b09a11b3e1b186ce97af03f431d4b6596ca029c0b785f91d822d9e79f82a696cb199c2fc837b014e1ea45c682a90af615f401d9189247601b48db4a1f96ca2d9c1e28b62814f029c50f93ba973317e41524adb84ee096250fc0a70f52253c5c6862f171d253e1e08bd70c5e2f62462c2731ded029e2be8581014e3ea40538e99230e19642f785f70bf2199c1a381db118a0ec441b923c918b0bb4053c0a7129d079e16d83b0814f029c0f390bb22a22b6a0f3c03b230e19642f785f70cce4ef474c827905da3bdc1a38b9902924efa053c6590ca2079c3719151014e194496d40a78cb219440f386e10dc618bc2ef91510076) (ReplayFast.packedGroup 6 0xf665c68b85084a2cac1ec8aed01ca262c5cc815702b22dec9b68b86973322ec5ba8ef716ee086c0228b8d04d200cc01e873d0ec62e648758b6297333bdc5bb80f1009216042bf80911fea00b45a381030199262e1ec854f91762e621eccb2b0af615fc1ec81590a9e2e1a1ecc0490afe160401e8089005a040c5958b85171a22ec5ba8269131603ac5bc8ef716ee086c1ec8b2b062e2dd24c5cb8d11762dd41348b85084a262c024857f0b0200f4044802d02061d0c595498b8cca1944023804317062d1c2148f4f099d22ee5c685ef11762ebc4c5915b0c71262e5c688bb2232262c15081ac975f2e3445d91690bee2ef25c5c049007a17dc2bd857f086605cc1f893c908e122ee024803d0cca15ec2bf843101e60fc45c5827b117601f40b9933297172dec137857d1d622e0c20d80470af615fc21883f108aa11ac5768b8b098a2cac8ad8157176e2de25c5c57b0afe10c41f8845508d62bb4332857d0ca22e1c267842702be1acc88c8b631c92020c051874d1eea145426b8b8b181a2e0c2ae84d903e62d1a32fc1470cbe2e3a5d1c2831d452dc623584310c622bb45bc80e30af615fc1f88455098a28945958b7b02ae02943a6876502460c3c8a888a296d30fc45a8c5f701fa45120e9c5810afe0124044802d0cca199c0ec81d302311d7e21a84938bee19942bd857f0ca2124a32fc0390cbe2d44592843101fa15ec2bf83f10cca194426781690afa3ac401e80490ebe307a5a8c65f01fa05c410b865f007a15f475884311cc2131407e8b6902e206cc5a8932500960124585917b16112d4632f857d1d621964332926716a22c925b4c17101fa19642f785f70cca194431b8217244e2dac7a586df24ce2da45924b6b8afa01240268b1916462c7c588859717b92da632c8665042e2d460f081d90a09197e01e85f70cca199c2c0857f0cbe131456a8471164a0124861808903b2074c850465f964a03bc33286510cbe05a4267465f842e078460f449387e2133c0d28470828f00e424981470cbd1d7e32c85ef0cca085c46281dd03c639cc2808b68828f00e405b81471402199432884cf0afa3ac45a8803d0bee15ec2bf843307e211c40d0875e950f302423c8bfc8ebf199433385f70a861d7c08c847101ea16042bf9329005a478c32c866703c63dda2a7c43317cd051e01c854f0cca1944267814701fa05c42358217036606bc0eb8b5922f62cf2501c14d21b123164628216828f10c407e817108d6051c0e88216828f012c0b8857b0afe0fc422a80b7007a17dc33285431f4e1d7c58192190e921d543bc8a03028e085a501c0d901021d7c05b804b1f4e040c0b88529247e029c10b81b3278a4dbc5b88be1072e05f23afc1dd0ebd153e2a78038938704cc11d465f8afa3ac45c18479170a2e2c2bd857f08620fc422a846b15da48643a687650cca19442a78b2b099e06a417491b5168d153e23593be892700e42be84930a9e3ac45c1454f807215ec2bf854f086211ac1f8845517022bec86381b301fa197c5a98163042d197e90c874d0eca43fc1748b6b033e2cda25bc04f0cb21994333865f0ca23e9c09484cf1e9e12da462c18522a5153e01c80b714022f3c05a8ad4892702dc01c84930a9e2fa446289c31403069454349c397d223141f985ef016e17e42be8b3917e22f7c5008a0317b22ebc17082b91385280e19a8b55038e45ea500cbdf17a628041dc8bc094032f4c59c8c09007a1964333857b0afa19448ad8b9d064a0c545018a01116a2e8c2da8273140a1b8c2198f5e97e32ce4333857d0b0219444c5881d17b22fc45e9915b173a0c9418a8a0297e315f4489803d276620624c5c5ef0c712316332857b0afe194421880fd07e2115446290c70366262c8f184ce931705a4462857b0afe10c41f88455218e06cc88a48c588d60104582841b118a2bcc06e826d13162fc40b181d122292fc62358ae9033e2b9c5f6c14d26c1262e06e843108d600f4575898b15d207047f587590eca1dc45f6498b95d6021413680dd083603f402080b700963da40b18fa70206042c573874302ae2bd4749827b15e22bbc158821b018a09143aec7a10eb923162358b05086202dc01e8bf115d602145f988c500b6030c3ac87650ee22fb4574804b1f4e20640858af502ae2b9a462c46b15d62fcc01e857d181e0ab44628af10b2e0ae457b8ee103b6262a770caeb17e602dc32c86650cce197c2be86511606078c4428f3f02d212da5f8c46b17e2075c5814c0f88d602dc01e8aeb17e6021406387590eca1dc45f68ae900963e9c081810b023e2b9a5f9c0fd038a070457b8bab15d12fc607e86650ca2085c0cf8bef82e2133a5f6c2e902122b9c8d28bee97d317e45f48bed08d60a9a5f7c4c515fd2fb62bd857f086a2f9e5f383f097d315ec2bf843507e217dc318901a97cf17dc80d4b7d81fa3a222a7c57b0afe2e14218846b07e22bb422a802f01020364050874d0e921d5406282ad0a9e4f1c5bb82b10c622de22a7c76500822e3420d854f170e131459582e9168e2df45bd815704de1d025bec33516ee0ae41988b7c8a9f106c3ce80410cca19442839253099e2dec8b48b7504d249645a38331066a2df48648b768927124c5c4854f00712f6e60784d916ad153e05b84870a9e2a1a5e7c0b7150d153e2fb8bce892717dc1f980b7090e105c01c854f0926)) (q (ReplayFast.packedGroup 6 0x17bc1e28b33168208a431c4207819a048c01c8119098a2cc41038b3f144a0f14599420780720464262846b15ce00bc066804702462cc40738ad508aa10cc01e85ef0bf215f4136841b054a2ccc0b9827504ce2cbc079859705b62c2490c82b10e9a1d244e787410eaa081c9b742a5824600e408c84c516620f1406642678836048c01c8119098a2cc4136846b15ce033402380e715aa1154101803d04ce2c2402489070352053c7fa8b2884cf00e408c84c5086605cc01e8e93165e165c573812316622b5422a85ef0bf215f405b921905620b6c3a688a10f3a01f4122827b04362cb20e9cb810071048e01c8119098a2b542fb812308e218c40668203007a15f40e980491d623bdc9b6915b17220a9492b8ff518362fec20d8f4c83a7099c0e982a4864f0384047908923d90a9601c8119098a048c96f80cc84cf00e408c84c515aa17dc09184710c66307a0e9c2670072046421984c515aa17dc09184710c6203fc066803d229a46d40e98ae516462c64585841b21b609bc1318b1523ae2c420e9c267007204642628ad50bee048c238845503a60a9490c874d0eca0ba43198b5e854b45ec57441d3819a036c0aa8031007204642628ad50bee048c238863108aa15f42c081bb037e2ba40e98b5d169e486440e8f6d22de2d2a133c0390232131456a85f7024611c43198b40824703dc150803908d6046421984c5019a00f43338651064e124c091936d1e96153c025804d009e099c15284b716a62c2c5a48479062e22d225bc0cd020a0ba4757876703761e54587917716210a96066854f163a2d540dd91d284cf013c026803f009603342a781550072046426286510cce0c9c2be8fe904ce2e7458e8b55062e06ec86c88bf07fa22d2133c0cd0ad2105c5cf8b57176209745f64123819a124c0aa80390232131415082a5172a048c3b384b7129e2cac2b48b9f17aa304c133914d17f2011c59dc4171e452cae066803908d62caa59cc41b1e45253e10780cc896f00e4066846b096e03a459544b78072046424980cd02aa160415084c5172a048c3b1876508d615f45e6881d165612dc2d9894e96570f045e944b7819a45e401c8119098a0a94212916f096e43948b344938072046426280f70866033401e849300963d2c8b84493819a00e408c84c5165245c4066814f00720464262846b16722cec2b480f715aa1154219803d26da3d2c584804f03762cdc20b849296432e9c1508b9095eb17e415341eb81e207aa570d21d0e792ad68c580a094031e3c19a915484eb17bc2fc857d0b0209d412c8e93065e03fc80449ff89b2144a4c5c04b27a123160db920c91770f1457a411980720464332905308d6460a451c1b507b11fbe07380e115e5197e0dd81bf16ba0cc45f141198072046432f803d0bee15ec2bf901b07e22b54036812927811e3e023804517591d7e5ed8bf8823301ec03581188cbf19942bd858120a608ea2a7c0e9230912de2be85810e7a2e445e6881d2319124e5848b37167211e43c742a5806200cc5964147978204961e28bd2823300f4332857b0afe19441f884cf265204a476f40cd8072197c06681250232051c15281a50cca414c8c142a595c2051e0778171028e085a0e9cb5d08362d4a0a3c171009200f4077843300fa096c2628ad50bee15f40ec81e103a611c475891550c662fec5ac8c1b167a2c0c5e2841b01c62fb208cc125019a051c01c82a5023219943288bee8233124c584821703660464025917b161504662498217007a231456a803d0cca199c0d780ab1dbe04640ee8b20892715ec2bf807516d10a9601e86511402067c79681a508621c0c4ff84b716d50496066865f00720494152862d14010f6608487ee854b00e40a3865f019a04945708435045215fc2bd83f10afa05c436a8b510bc609dc10b82a503c62c82152c6590cce0d1a092c039086a15ec2bf83f1019a00f42fb80ef024a0a941ec817108e2074c10b43d980720334092875e854b10d42628492824b18b432f40cd8cbe051c01c86650ca22c3415280cd045204945b884ce84531b5c54141258072197c0a38b0d019a0a9421a812514da1b54570412596f62cac0ab857f0af610d41f88049007a17dc2c0827704fa2ddc5ba88a308e202240168103024208a43b440cd8af615fc152843507e2012401e85f70b0213145c383d9170a11c421180ed011200b4081810b024a04ac5a38eed22a2054c12d827705022dd45bb8b790066086c07580cc87b318b4152c2a50c6611ac2a742a5971a22ec5ba82690066012401e85f9170a10941ec84c5170e262c5bc80eb156a49645a3810b1dbe02241524ab581d613145c38049007a1f845c485650252126476f845d01122bb24c5c3d9170a012401e85810afe262c0728aed011200b40858e9907b201242bf8581007a2e144c580e515da0224016810b168e13145c38b890aca3bdc07886590cca15f413f8ea308522e0c5b2850109b22ad254ac38d0d09262e45d8b751dee2ddc10d80f107b213145c38b8d170a10941348033009200f42c0857f13162bb4044802d0206042c5a381530199262e5bb8045098a2e1c5c68b85084a2dd4134803313163c8c3fa8a9516f649442b28b88952b2e345ba8b770066262c10d827f1d4610a48d08b82931713145c3815f16f609fc751842916ca0fa42628b870afa2e2422e85651529) (ReplayFast.packedGroup 6 0x17fc2f982e081a310a49a340418082316406880ef19ba03c4673804519c6040c19783c519d5040e0208c5901a203bc66e80f119ce0ef467940d1808231640228ce321962d6c08180d1004e009404980951d424af42054103808231640228ce321962d6c5ac82cd05860b4c30091a30c7212f47d0405b805e01048af4051838a463a01ec393071626ea01dc4bf098e19aa01bc03b00720f5c332865100b600dc5a381a509a500de02d803b00be069401b8b8501be051a01bc03b00b6017c0d2817b05422dd40d18b630212199c2fc837b0ca21c0c028803907ae15f431887a902062c34042812117060f2c093803d006e2ddc5b2821b0d0a0e0c3994037806e16042bf804d015200b2093cb63229615ec2be858113322b640fc881d16c9040e2bd82a100720f5c0d286310f52199c0d185f906f61944381857d1dee040c0908b65024e1a1450d838315b105ee02d805f007606945bc80dd028f2c340948103806e16042bf8bea80b7029c081805b01ca038c5e080d9163a3bdc01d8b8501ae1964333814709a20d3a0a3c05b01ca038c74c8bc0824742ec099915a8207035c01c83d70bee040a066c5f708e5029e01c83d72795016e02d805f80720f5c54c405b80b62bf458180df15ca00ec576816901ae47ca02dc03b15da00e41eb85f70cca194423991bd099500ee02f80d70072038406d80cd00b645b457286311dee2c14578812115f60f2c2cb803b15d2029c5758109036a048c201877722ad048e0908afb00720f5c2fb84d915fe040e21b9194814f495c581403b81c2016c066916d0c622c1406d8ae51dee2bc40908afb0b2e00ec0248ff5014d00ee01c857b0afa00ec0818944814f016c07080cd01b62b9477b8af122da18c4582812115f6165c2fc86670afa2bac1bd868506da029c57b41038b0a2bba053c2c524b62c0a02dc0e900b603342a780a7076e2f7a053c2c522c9016e06d805b019a18cc592405b80b6194401c83d70092169433284d280b7012401b80891dbe033477b86310542014406b86590cce15f40918f2f01a20ab4162883102f60484081920900b64b545c98b9b172e029c2cb8a948207040c01c85f70cca15f45a28b4916962d4c842821b079609143428543028e1e6a090c57d0afe48da02dc17b0112033401b898b24122cf404480390b0a012401b8edf02063bdc18b805b02421d9c3ca822d176505ee066808901ae03441568123009200dc76f81031dee18c4150805b00ba2d745da8ba113162cfc0bd81210ec21d1490a417b967e0a8484c4147807200d42bd857d04361614397817b1589048e870808901ae048c068412587960ffa091c089009200dc76f81230206016c09d4123819a0b141568ef7054201743ba87a1076e2e5c90a8ba882331e7c09d40cd8fde2c4c024803701123b7c01ec03907ae1994328812909a500e601c80cd024600f43f7846b04cd00f601e812315e900f60a380cd040e048c01c8119086611ac1148f4f15f23fa41528047011e1d9c01e856917820494605403d8072046410380cd08d608a457c82a5011e1d9c0e98757028e10cc7a78fe9008e059c0258155006200f46018417118a3c8c58f825b279108a601c846b028e033410381550062048c08c83270ece124c6018bc316ae010c6098c17229a3fa420b8f2304da09ac60a822917a9124e01c846b064e1d9c0a380cd024604642b48bc116aa30146058043229a3fa4092c125019a081c0aa8031007208a4604849316710c9e0a38207019a0c9c2b482e916a90c9e10382e916ad074e01c8119040e03343b1808f028e131456a8455096e0ba40e9846b054a2be45aa856916ad0a960a380cd16da15a45b741d382322bac57491b51605051e066820702aa00c409180390232131456a8455028e11ac3f782a503a60c9c3c4878b096e2bcc2728afa864f033401c8119098a051c23581230fde081c56a8455064e1d8c25b82e915e6197c57483bd06622bda193c0cd040e055401c8119028e11ac09187ef03a60a942d98031086600f42bd857d064e05cc13a8ba714021cf420d8bff0db218142df85bb159d0c9e066820702aa00e408c84c5028e11ac09187ef042206cc152803115aa1154101857d0cbe1a0c193851d143e30348d691550f1e09bc1e2873d08362efa3c7c207024603345dd8bd1169a09b420d90da8d0700e40a3846b0cbe033409182a50fde081c0aa80310afa1814758868317762f44136804708361cf2341c207024600e408c84c515aa1154066826f078a0d4c5df841b21bd197e09180cd11762bca152c0cd028e048c10182a50d060a94066812320c90a960668039023213140a3846b02461fbc103815515aa115421986590cca05cc5128b05178e0a9419383f316e612dc3c48211077a197c6118be316461b6419892570a0a14a225bcf6d0ec62ad2249c123023200e42f785f90afa160412d8ba7171630ec12c42a582322ff48a68c1a828f17bc0918639023200e40a386db1505051e13380cd040e055401881230072046421985ef0af615f431d86d523fe178c12d82771d621e3c0a387650e820a9420b8bd3249e2e72152c2071736493c5e8414784ce033409180390232131456a84550fc2051c24c8417177e0f145e84147819a048c0a342678246033407480e71781081e01c857d1d6200e408c84c5019a2cdc10381231662))) (q (q (ReplayFast.packedGroup 6 0x117e255851d0f1d0e2e027804b0d42147476d424b8496250c44789191cf2258c1c587a312110e2e245854d1505092e27c8ae111820084036854f0496117c43c83f1095a161c50d856315d22bbc283838b110d161e43c854d0aa339e4445445f89f2092c4418e791116180c33a88c10896153c027804d08da0f5c256901d0ac62bbc443860910c6206c2c385b30b6a4a9c442424b918240ec2a7845f049613e4460802100da23ec1f88807108e15442b14847809e01240258cff08f23162403c24b15c2153c22f806d09f200841f888fb118201a403388070ad21544578480780d2019c024897d042e082c63645518966013c0268aef15d224042838671108e16cc2da92a711fd117e03684f900421e8c1f8854f1506092c460804b08be154467b445f80da13e401087a307e2117c1258ae10a9e230402781bb038e3c1c43287370ae6141c574856315da23ba2a8c52b009e012c6828d0719f6158c1e5841515ca0f7437c87bb100e15423d1d03b1181117e0248ae10a9e326c2b188c12086219439b804f0966012c35785010a0e4df2125cae10a9e184427c86eb1182013c0268021009201b422a848b08820fc45418aeb1ef6326c6488c77163632343e987d70ac6117c1e584151cae218c26b821d20f23cc420187a304952bae245804b15d62b141058cd895d7122c541854d0c2206ec0e38f0710c621943eb8737225a15cc28384d91cf22ba44914a838092012c575454f89f22b84460887b1222153c73c89168a9f2bdc42f873508162be227ccae1118213e42a78a8310f622d433b8af710be1cd47df8af9a07623b257bc04f20f23cc44898e4511312bc62b18af095cb12cc577872a95072a0c2a784f915ca2302575cd0312fa3262572c38515d622ca541cae10a9e13e44608049009615342458a1b1a0632642b1897d10ea19dc8028fbf0a0e21345728e510c12221a4bec06900ce013c57b454f95c213e42bd88c1150615344be887b0a9e286a4bec4f915062b842a6897d00d2019c027804900962bcc2458d0319322bde10b8d6a95e70e044674a8391822a0c57588ec950723045418aeb10f12a0e57088c100d2019c579857b028d25f657088c1150625f44768af710f22a660348067153125f657084f90af62304027804b0a9a2be443d81470ac6242c70c8d0b0d3213644be4af989f22b842a688c114362bde2b184b320812a0e460844b032a48d227ccae109f20d342bd88c11116245c0348067042e082c541854f828e158a27cc54f09f2222c44387290e012bb626c8e1095cb013c0258aec89f3153c5708ae509f2256c460806900ce085c1058a830ac612cc5774aed89662bb22a7c54f15cb13e448b454f95c2182443087e30d222304027804b09f2231c57b84b30a9e2b9257bc6b100d2013c024806d0ac6248c294850b1c292bce2b18a9994362a64578c21715052bae2258f1095c323044878ae10ac612cc81d8aeb12722bbc3028691263a21843f18af10a0e2bcc4a0834d1ca622e2579c5070d224c7443087e30cde211c35c85b306a60d0c45c4af18966013c0258ae495df013c025851d15db1a84280448d82ba056c35c40b98882123405c848095d70084036858307e22ba4283851d0c0a19c4423804f009a16cc2da92a712752ba6259804f0096402c326850095cb1abc2804ae191022b845628a8295c301240258ae918b206d46318195156b39e450fc8d907022502460c561143e2ad44408927121e23042228ac515062b84783885f1dde2b94574c04f009606ec573ccff08f23412572c9271102007400d8049009631640da8c630a66067425084a3123a489484a4ae18092012c56ac1bf037a3162562c06900ce085a55ac06900ce39e410b8ab510f6243448b820b0a9235d255aca1b15062a5454cc049009615a464d81bb1a092a5643f854911152a0e02780491ada31bc23c8d66944b15946b64a1f8ac2250c49b89191436152473c89629437013c0249128886b10d41f785e29403069426649cf9f863ed442142bf857e367a192c68d0649262e8b18216929f05742b38210928b05948cc90fc91b74a7435481f3069d20de17e8836918b1844251844525f6136c2b2847c9177174460848af9f46034c06780930c36180241cc12723d520de3578398904300bc57043ff836a04f2005c75b0f7e030c00583fe903b0f2c20a83e08fdf077491047db8796474238fc71f0abd13ee35784fb0a0205242b047a987fa42ca2cdc59b104211f23cfc34520ee0d223cdcdf3190e11e46fc40198d861b3400c478f8cfe133a3bbc0e123d91cce1d592768e5f1a8433f938e8e071c0c6b083b91aa11c0e1e2936a8d0700cc845466582a604f2110c2ab054e088411d465f824e01f47a582810dbd169609380ff1d063d2c36f4323824e04cc3468323222619a47944585974a1734351872712060cbc36f44e588ba36da093c4e51cf220dc093828f11b5153e2838e5289cb049c1c08837051e0e1445744b78c2e4b1a249c04317d911ae34f85cd0db9102e33a8fbe8717397c7368608864f465423a42d38aee20e2166c50b0d2a1ae2162c4ab09a50a960e08cdc84cf193432d84d2848b34543ed8cd48453082c1c58f56840f016c3b941d38cde352a0bdc08101b23a6c9b741478d5e1a3417e92aa824f1a3417e93088243013402586690cb60d3a081c04d0092) (ReplayFast.packedGroup 6 0x1af6339864b2779103e216840e8d771aec31f86bc81ab025406a4015a38200540ce42db8c420b6a4fac9f913e615244fa4ce3a2c214a266cc02d15f20f52546c5490a9a2a32608cd4118220f141de8dd0855f0abc0bd4ccb82e609ec1b44cc9804a3322661cf9f23d100062308000977b10b47d84993930e330c4c94245977a0912664c0290339330e2a58996993312c425693189923151c2a6899498bb1aa43cf4bbb81d2010c0a792132405258669581b51a0909161228bbb18ba071c6644005836a06f46914001800a25843a68000991b10848529192952711645494c778212262a62fc04d04e601f2629c0ef02c648f2628cc7d1a3e07046744c4f9a8e31f40dd8ce89893351c0da8ce8988315ac6e24aed95da322c6b081bb19e930ee663917b1a1d30d607280d9193930ce018916a9863311c9d28c9c984745fc04f8081191d03c602480f0983f013403e4c1b843645625decbbb177a06fc0de8c4e982f351c1e08daa9827304c717841b1c25304e21284171c4130466d383bb1b59303e68e8c7303823382605cc9d0376341a602c3e900f92ffe2b48dc297f736ac6a383bb1b692fce17e936297e317ec2384bef87860efc6a84bed845e2be2214c04f085201f25f5c56b0a312fa60f6939897cf01345ed4be382664d8a5f0c105027d2f7e661856719891026803840909a70f442694bdd856605ea5edcb19005a087c9b14b39808e2ce25ecc2fd20d52f5633e8e7697a747d42944bd1905e423c1744bcf885a13c45e6c1670a51019601a80648f571c54395412588f248343d58124978f353c1df8d44978b364c12f8daa978702048584bc18ea22072137c26f25912efe21585a8977b332c68a81bb18bd2eee5dd81c50372070c6284bbb848a06dc0da8c5280130ac400442a5976e0a940da8c58976f34641528c6e976b3a2410b81710dc12ece9cf809e975f055c3a1445b975e116c62484591881116e22d845d1c152ebe7038c4708c238a25d6cc7d08f236f25d4c48b0ada203c40687e31dde4d0435c47f98a161fe48684ba78a8e419a1f2c3e500592e863069120973f128c7ef90d086e3151c22183708b1b1c9c2c64b9d8d1a15f4356911c89070ff4425934b09052e6e33b8ec2973305bc07e8838972f0a2c5cac57b0c012e4e2a3921897231a6438543d988460f625c6c6550cd2132a200c47924161eac200411581f210c408a42c385861eda152c1b705491466211851881e303c403e4b8b809601341a24b87999e06ec63142cf859e3e8c3004b858886151c2984b8388864cda5c0c5b316f71a449c4482586a20d741ad86b900fa141c9c9405380a631d23a2c4430a6517162ab8e8a857f062c8f442958c3e0a541ce8257057d00462cb85c5104a1f1c3a284010022091a192c27d05060c925bcd12d15922dde1f984b696eb172473b4b73815206ba5b8d335099d2dbe35786ad18192db613f827b055527fe0a9841913fd25762b3815d12b92dae0e2817a96d303a435c86b5091a40ba297c109038205fa08cc52f0bc903062f2870b0e1a200483e400d84de4b2a004c25f001a1d640608007001204625b1c1dd250123160f18f3e8fdb17943f687d907fa23122f2c5e510ca215c2a48f3896bf13a42ad45e590ca3c1c2f28e7910ca1c245568f5116bd179673c8865210617943868611155d1796432908310ae1524783870b0e1a18fc2f286fd155d2d7e996870c96b729641bf8a0c96b339e455b49919cf226425aac6af26e92d4e13892b884a309442e8930096a349cc14782ff0d1608e494b4b4f9b1e360c2cb8d7c969b182c76e4b4b8d3a1b824aac5d7068522f64258ee51f5d1c3e255870e90e321c473c895490e321c41c288bc90e321c45788f5496930e141c089dc968f04240e1817c968b45dc18b87950ece2ba213ac69b07fa183422284a31c8611f2093c12704e92d060939324967f049c9304b3d824e483a59dc1271ce92cde09393948b1b049c2c64b33824e3d0a598c127207d2cbe0939332965b049c9544b2b824e4ac2594c12725d1065e0938196964b049c9574b1d824e4a3258dc12724f12c660939244962b049c7a54b13824e40f21edc12707b514de093853680b3049c02c4b11824e4092587c127204512d609384b4961b049c7944b0b824e3ba2584c1271cdd2c160938f5e9033049c40c4b03824e391a4a5c127129523c609388f095ff049c7254afb824e3baa57cc1271e0113960938e92805b049c016407d824e01f2229c45309ca36fc22d8db889cb11842724453986a30cc22c8c308133026422948318de64c3a16cc295057f1bdc94482e105b2024404a88310cce0afa57bca171dca4d7a578c12726b924f6419893c95df049c21b8f3a95db3e140e381bf19c1262e0a8813a8f47011c3d1478182de262a1cac3950f011e4601987908fcb19c43f244d181de1342185c5f306152bae2c093b08f6b184c3da4ae9829a43c22a7c6210a9d2b96083917c824b10540924ae181b6492a223c4a7088d2a0e06c936e92fb1a3496d48db8d1a40c2460c68d223d0c8634683208083010c020488f8aa63e3a423c68d1fd9204e37492c287370e6c40946c588721b12403c03523710a06093843b05023d7a3d1c0e91675161e6bc8e05037e32a22a7c307075a0a4c12988db05c1044e1a7834702264a0a1b8c17906e23cd227cc6ab2581)) (q (ReplayFast.packedGroup 6 0xa3c4f78a090dee156c6ba8e390e560edc1e183c11c0237246f486290d9a1b0c74a8ed505da39dc04c83d306e527be0608b8d13de2f6a5c6c0c114123d3c67f8a5a956f3bc489b4a5b9c6235d42b583c31c4e18cc6e44a0994b62adc37d8b8d169a0e144fa8a091f4a283a5c6c0c114b62adc4f7c6f71e1a0a3c05a855b036206b40c481911e5e4a045c685f316520e1405a81ad031225b44f78ec2971b450c80d4ab78182296c7cc8ab715822b5c251869917b62a5c2218b4d14322aa498e886110be3bbc2998177035a06ac8748e67015204a417b8b8d005a0b4c1f38ad097b72adc56b86991582128c05a8aa9035a05dc22287fb26392de622287fb265d296e0608b7914b62fb41c28c9917b5296e5bc838514b62f6e2a68549169a27ca5bcc0c116f22acc2a38a8b13de30125bccc0517b62b343958a5b151e2a9c3088faf0916110443191230fae2de267fc55f1cde3c0a64cce6f1e492f6e5ed8c058ab62fb66bc85671c692f6e2a380c117b627bc5504bdb8e56151c0608a5b17b60e1c1c98ed313092f6e33f8699094617944008a89088a1fb42998a9d02ee12dc58790070995296e06089ef9e1a02d431982f305ea06c423a812f180910a67e188010bc9030606089ef14ca29642518429150a296c7a7872b17da28ec2218ff70c16184c3428f51137127be21480c114b627bc1bf8bda93df0dfc4f78b4d141927be1bf89ef169a28aa4f7c4a306fe0e342f28119100205dc7e181ad13de02d44fc4a5b818210a452d8a6514b2151c51d8a8509462fb605a81ad02ee4bac4dc8a4b072211142f288010a65296e060837f14b62f6e5098b4da0a604cc7388669096212bc0d89363011633fa52dc42901822d341bf854714b6151c1c685e5100227bc251837f13ea02d40d681770a6611145034b4d86fe2834559854720962a2a52dca2b20962a824f7d053026639c43348c9926c6061c5f640c188523c041c083851e9e1cac0608a4f14ce278c34c895514be19d43018eb7076e0ecc1af8d4c81833c041c08f4f0e560e140608a5b13de128c4aa8a790cea180c75c8a4c81830e145a689e112aa294c815884d1ca203047988391216e3d444d64b4d870a44dc77889df20a604cc73884b1193212bc0bb81870e762f6c5a68ba50d093d3e2ad8e389e0315241c08f01070a412c4f144298852442c9814429a60610a42af82fd0266414c4be81ab1a6a12c425791a703de061c5f3834e88531cac71c872b1af238d41e183c1076e3d3c6e68ded1c0a2adc13f835d066204cc9d684cd0362387c05784289e9f0e048258e4a9e9b292c2458a3a9e9731bc0e38cdc9e8717cc31d4f3b88e2189c3004afd8072118422c8afc819b00e41eb80b5019922be07988ae9e7325b479ac385132d392e7258a329e5305cc7934d119a0234442cb8ce49e23387c71e85971b453c06518854d14c933c606892ef1d61315e9948b0c837b315c0de81bb190d315e67881bf18ad3bfe68281bd1bf53bde21b92429ddb10ec21b863c9be710cc6f942c99c160b2470d4eeb8072108420a8bfc9dd3154c91f4ee584160e4c6ae4ee1841635d2178ce1b220e3682177c2ef05e201f276fc2f305ea01f268bc38d07222592685c6eb0d2e3fbc7984cd78f4a18e21b2c36500f933362a4856c93b7276c4a34ca3a43243745414c6b82e23cfa163c1b91c090af615e82c70c0131866ba8d0b0376328a200c41708012ede5db8c5598aa070c0e28c5a98ab31940e38cd0976f322c67a81c11a492e1e58e91aa905f1f1c20141b7836e31ac66b81c11a2d06de0db8c61037633320dbc1b7036a3152152c2a5170e2eda005c82f00161dca1ffc10907fd3b0e9c58d78822719a408940e581ca4eda152c17705492fae0ae8bea87ff053c1ff47db882a1f6a750c1e527352f860a68be09d371b6c8fe4e6b84ba43b22eec1631cd508de2ee82368b4b10dc2d2424f8c36093a423c693108d2c363348b0c8b3718342cd482181c22082592c68d16493a662b08c20849b09341a5403d871e00f2749cb4314062d825fdc085219907f60fc84ed03f92cae0f787038e062fea297c0850a5d0f362b491ce85bb0b745954267a3760f341334dd78d12441261ccc3908ba11846eb4e839bc60f046b64e77a4da0ec273ac0e901b6326a737c189032a157a736d31123d108de11b8faa9c9729742a58a6e9c8f292c1bf8a069c8719541a54e1981be03ac63e4e078db62fba5d7c0e301ca370a249c493175e33b26fcc155029e32b26f9c43708e90dce335837314a9371658c93629b7f33a40de8db49b73036c0708c269b6f33a46d6d17b1969302e6058d6e9b4f112c2ae4d4b9b9e36442cb8dbc9a3702d40d44cdf9b8636746f28d0719be3272004c0dd0011337e06e8d4a98e331c468d81c119bd367e3a3817e9b270ecc6da4d8f878237aa6c1cc17120a151c49a4c1791ee25042a5892697df2fbc60b4d7d9afa34940de8cd09afb06e47fe4d6b80da01a42944c0f8be647a24c9cc0f132631940dd8cd099234d646e74993836e06d462d4985932632444c48549130931266248d1e99b719d480245d58baa01f2636ccdb038e31b26a5c15100113506226809a88db17dc2364d1d95f60f9466c4cff845e00b267dc07b1dfd338e0b98ce299ef12b429e901d2675015e7e7805719d70ca41a5414b9c82052a673c8c122c5) (q (ReplayFast.packedGroup 6 0x1b401c83d70bee30545ae8bfd0642053c24f919508aa2c84403457b814e29b40278eeb009600dc026803f007200d45ab8bb117f230540a782630796165c41787308307060c0538a6d009e0134025857d182a2ec45fc875f1f6911b6053857b0afa240447f85b511f50c86024804f00720f5c23680a714da30245918459150e23b2093c0ff086e2c52053c5f9014e049c1908633054d049e9bf81268b03305c6c18f7f0a9a23ca053c5f7014e00e41eb858100ce01b419091948b0319ec093c0a7024e00e41eb846d0642017c0cf8f2d0b02360c7bf8afd11e51606053804f17ee012401c8bf9163e300c58083cb17850c862d28126824709ec15140a78bde029c0918127014e199c19093cf00bd029e05381270b0217be0938af50b4b069402f45818a4a2062093c127230e15fe02f81332306017c2c0857f025202a40164127971e029c32c86510db205cc36d827f00be45a42f7843701fe049c2d28b3d00720f5c2bd857d1192276a2f7c0a70db21b6c2f78634971f029c5c786d927752e3e5e48b8e97ef00e420a841d17ed2f261e18bc884fb09f41904fe99dda14a27efcea7063e0d1435692fc9f6b165c4904f858c0a24e42da893a94db01b40358a6c84ef09dc1a54e91895a40dc7c24751a4d21d44867464f88f2193a267caf9099d0cfe1d8833f21512f1637a8e9084d709ac5e24fb18c460232768c5612206158a2a1d31f05564164768823a81ab035430043498a860d2238bc7170ac136a66d48dfe9f5718ec31e86170bc53e9e357834a89ff12ac8d58b3d09fd3e8634891250d712ce61318b389f1f07d43814f539b722c4461741259b8636f463e8dbb024a347a765c6d91e512f5628080d109952e1e350851d1d952b6e2d18ada8d57159c9a745138a263d4c24b45d59612202a291c6ab170d1486291852100f9172e2e58bd48ba7174c2ea4f85895a133a764c48b13b9340e035806906d22e2a270c66909420ff434d87e91d9213822f3c4d91a05074e75a81d3107e179c9ab4f69a59e3ad27afc5b307e64b643424f51828a485a7a2c685097a4242208c40f08212da65b4856e8c9f105c3274b698fc62da2782c4d90ad9176e2ed83ed17a93c0e33c835319d51fee25187fa9e030d3c1a4916109c93bc6015840c941719bc33b8a0a9d9719fc37144119e8a1042759c60d07fa1f5c41184852642285a73fce7f1e0d342e2bc8d0a86cb1a341b246bd8cde1ad21b2c3650dc10f3e17c86bc81330f3c04c44e189c2285a32ec65d0dc13ab6257904c8a874a2c1a74197873e0c140cb85430d463dda2cdc3fd0b353a8e0fb90a89bcf185c35685cf0c7210ac9144de18dea12b45ce4d6f85fa0d3a3fdc4450ff52ef60b68bbc978f186c176863a837f06fc5e34c0d8be618d2269c8e1181a134a002cd6f000a35726d8c0d91d9509ae130826b1b212c466dc80d918e5004613180108f93021406f8de70a5e122c3e445438cfe44bc1828b1106f914de29b854297db2fb41c0838512d5350e6f08db1076e350a73bcb6d055639c618e8368972f2e5c1458eb2858f0b1c6bc4e6f810602146134e438be618e26a0c2971a8135be0028d6e9c63401c74b8472849b196c334824c9b5337f42b28e0299e71a8c72186e0999f0bf474f4c639e0a1a7c39541bf87860f046d441b9837e06e49d141bf9a4606fc631400599e600146674e29a63e18e2712c3c3076e36d2679c1b9036a33ca6f3c0d90a5e44e47f54c8995f241340164c6d991233cc0dd8d5c8e8b128c3a241bd837a31b49764d7b998a45ec6864d75862e4ad26b8ce331a1a136470d4d6f9a32070c66e4d698946111489a4397872e3ab21f2d0591e1611cc148828d07c935465ea823a9a9b1b2435f866a8d3f12b43c7430b8d3e0c2a69ec6a30f3d34de346911c99ff0c1c1a545eb8cde17aa675c691221a1ada64cc6710d6d296e08a84cc8183029c060437386e6296a607c19b15fd030673c80c097db26041bf897087470e8c712453597da38e2060c0c1162614d2602c67f20152d3614683b106cf186c176836720e114d629a8b4d26050d9e861928686cb0d9c1b246538ca6196c36e4a5b94b635d25fdcb410db9282624e849b00f91ede03c90d48d8744e4297453581822c4c29a80c10a561b0c0d98a090f6e38e40f781f503ee30142258e25035a25242158d771c6634c46868ca51c36083426c8bfa980b1bd40c581ad03564d440578543129602a425d84b90bea00b46028d771c6615ac71491431292407c8b092f6980b196c32992390dba43ec2ef8ea2941328243614bdb851a00b252dce270ad638c2361c5350d8638e406086290dea14e493883b10f6f35dc1db8e028d8714d42b18a5a8c5312b42d4c5630a7d14d631485630d8618a406086f5031606b40578a090746252408a8079087210ac607894b0c6e14d41508b4d20161edc8b0864d17b616a46bd8d691a6e35449ea83110702289a5edc567171b0f046f34a098182062c0d680af03561bd439584ad23d204bc2f987b68d034b14351868119d51ede33f8b410996045431c82ed0f6e2824512d0fd101528260fc91cd101527be4f783b5076634f24f7cda5077e34fa1d1c3a31ae615946b746c38c52158c9a880c08c5303045f6872b1e3a18a48e5437386e628946b846298a762c6c3c781a3253e088c9d743738ace15a471140c18182) (ReplayFast.packedGroup 6 0x1d345918740818b314c63e80c503ba3732062c0b71b6a00ec65a8163042e445406b80f51b8630dc0628d1f020e07146e5845d0456431c6e6852b175a13dc38f40c5810202dc6da8163021e372c90d83b30e9236ac3aa83351b220ae40628dcd243e2eb2085c2ab263e41645cb403b89e636ac01d83391b2500ee2798dab1796042c0b187bd03b63aa40d2803b067a30dc6e38dcb1b2209ac0af8045005e076c0b18bab222a035c0778dc318fa2c1c90d47bd9b6a13cc1d98daa89e72f2c08581630f7a4a047548dcd09e625147448af50cfe458a3dec1d918fa0cc46da819f1a3e0cd46c882b9034a2dac61b4753a3f231f224cc2b91b220cd438144239b86108c68f81a5186e2ebc041845d01421d4c3de84989667067c65a49ffa1de486a3edc1a1186d1e2626282e9196908ae5d7808308ba431405042119b9630dc0ae841d0ace0384108878913fe36ec11587db19d127fe20f91c28457057420e8c3701c208443c58f7513fe36f411584d7200d08ae0ae841d186e038410887891eda1e1c3b6822b0cc92c7e8618c36962707b46e647f583de373220ecb13186e2b9c0d982030fb631246278ce91b9a495c6e1841d0122033c0218dbf065a2c7c0b58dcb08ba241c12d8b331b9e44043fa813306d23a6c3588beb1b8d2c7e58f8dca9667098c1978d90963f1f6c6748cb5020a2c4c61b8203189e373462492571b8649ac3b3874f01c92c4e3ed820321c2313a20ec423082e1074577cdc71b7a36ec27490068fb7080c3ed4ae784062fba067c0d7019d0cb65e5815d02b6053c0aa8dc71b5633a465a9281066e0cb426384e70ccd1f6e5f783311c491c5e3328f5b17251c4e6528c8f0fb632722eecc35186230d461145d59c0a0ecc6f642239902378c23c8ddc831b2b9c62c412f96de0a3c75f8f0d04f202d437b8aef0baa063459990e90312009478686f71e5e0dd41478ebf04462c4c05a84750bba42e40d8812f0e2e13222eec5d5031a2ccc012828f21d2062478686f71e5e0dd475f821f04462c4c2ee92dd0ac1177605a8475025e067c2ee8c6b173d04be73c81b1025e13247fc8ec31e711756599828f1d7e088c96e8e791e1a02d437b872b0c660bd4317867f0d4611d403083e90ba906365898b3306ea43a40c48bb10f323c341478ebf043e02d4111818d04622c7c23a871306e6067c85c8b9f9a6a0d2a389cf0d1cf21bdc0308ecb098a1c4c5cf4bb196262ccc87481891e1a2c7c96e856109de38e47168c6b1753159471a4b1f96de0a3c75f8f0d04f202d437b8aef963e2bbc266812f14112bbe6f98aef02da2c140d8418d9cf2063437b85dd036204bc9408ea9148e0e8401d872b0ac214d25cfc28f1d7e3c3413c80570e552e3e61a890697130fa423a4b6f8be6406c3158f0c831b0c340c68e6696670a3c05a8b3321792a7e73c8a9e96cb11743a54b4786da2d1a568cbb501f62f5a2ddc3f70b76428a53ec04b1f2d120624087d714f92a2e7689140945f39e456849f19cf24be4358855909ae06cc0a488370e562d841878a0302662d0a477ca8b13e223bc5174a8b869a27c64f88e79070a2a2a5aec5490e7523be4778af0945f28bc1c08a8a81ab40a406a4a478d4219fc47ac4ab0ccd1d7630b88f5148e18da121c2b104861d745414b578d323b742518e3e967719cc1a98fa09647108c20b841d1b8e36f46dd8b6f00c129fe724818f14fe2c861488bda963f11a4300457d82a60414871457b8afa15ea58ad2b5198d0b1e1638d3296230ff45cf42bd857a18ea586c8c91f463d222cdc4ab25ad0b5634d859a859f3edc16a82ce806f00dc5e24b01806e3ec206ac03701a92bf601b8d4c95eb00dc69b4ab7806e451a15ec03705792a1e01b8f3a94db00dc8ec4a55806e339a14fc037053d0b3e01b82ce858700dc1614945806e251241bc037106d006601b8018853b00dc14e48af806e22ba512c03721f920c601b88308fdf00dc3f7403b806e00ea0a3c037028d276e01b91c4931f00dc9d74901806e2cea47dc03714a923ce01b8f1291e300dc7474097806e025a42ec03710b9236e01b8e8c919300dc93844c9806e1322460c03711b5023601b808c907700dc8e644f5806e13d21ccc037073120be01b90f2900700dc40147ed806e2302088c0370221018601b80608ebf00dc84a4731806e20ea368c03711e119ee01b8ea48cd700dc74a4601806e1802333c0370cd5118e01b84628b271a34119859288070f2c201465d8bea18d232ccadf07fa2af2328c61b269917e62e080548b7b1a4c1ab85bd0d6d15f63859079210615f22bdc57b0e1517de0b5831d1e4d05d617e834a826304c40ba45ef97ce08922d2c037144915fe19e90a9076115f634c89c68af71a4434c898e837315ec0dc8d19038a31ba2bdc1b91ab90d0601b83408a6f195432e4483806e1b444a2446d8a6e3c521acc549156d0c8604e8b1080bf054402f41138cb6044a16cc60d0905015e35180568307151c5d440cd8c360b62053c3031619017e13083588023106c00840398d361fb201bc03700be06949df4037814e15f42bf804d009e29b401b8b8916ca24ec8c089570a9a033447f4037819a060c2bf803700ce01b401c83d70bee11b4190919515f90c862bf818300be068c8c08f2d0b01060e2bf80a7030615ec26b8d6a806f029c2bf8a6d009e012c01b8067009a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec6748dcd03ae07840f18d1f18fa36d4042800b06721d5a005c1b3007633a46e681e103ae347c0f18db50016004c6c8805d1b8e05c463e82b905ae135c042805b231e2a0c06380d71c3230dc59e8dc31b7a10dc8e383fd23522e94450405d98fa0ae426b815309b242bc6de87750ee61e843ad918f00ba38641248dc30b2a497a009c04d00b62cfc00982ad001600ec6748dcd03ae347c08481e118fa06cc03b8dc702a613646de842b1b863864855918e80ef37340f080131066002c26b81d71a3e31f4042803b19d204240d98437085a370c6de920d0ab61d5c2958d9e802701346e681e31b6a078463e81d71a3e016c0098dc7024a09642ca8077086e10cc21680c2824b004c6e3804d0016135c01d8ce91b9a075c68f810903c231f4021805b036600ac10c821f1afe00cc12a88e11b7a2cfc04284370866370c6dd920d07963f42061cdbd1b8636ec1e58400802737340eb8d1f007633a408481b302a6004c3b9813a8027002c26b803b19d213646de80131b9e054c6e681d71a3e04240f181e118fa016c0d980c30856370c70c919d1afe087c09240c38212078c0d980c3024b24f409d810f8ede1d1c2ad852b0a5d030e01582550819004e2178adb0b463bc2005cdcd03ae347c0d9803b19d204240058dc70cca1dbc0098dc307b2078463e87730eb6021470c80c30916071203bc05b167d004e0d9803b19d237340eb8d1f0212002c6e386650ee61efc3ad876f0ec6078463e80850086016c03b8413087210c42158dbb1b7a00d41e58403002616546a5821904b20ab454183cd186d01de6e680fd036600ec67481d71a3e04240058dc70cca1dbc24f84550389002e6e681d71a3e078c6da81e118fa016c0d9817100ee002c07e807d183e364416b82b9113601bc1b68722801706cc6e681d703c201dc02d800b009e2cfa005cdcd03c2370c70c803b19d2075c63e81b31b7a04941358417001608aa03bc437086610b4092405b89ca33a402d8d1f036601dc0cf8dac80ef043c1a88bee80b70f24087807300f606cc02d842500ee351c01d8ce904ce06942448e97098a0c9a244c4e91b9901de212805b08aa05dc1e4810f00ee06cc0ad8489186e1d2c1018dcb03522ffc2628dcd26721b1431b426786a201dc039806b00f632d45e9867f0a3a099c26985d31801122605a805a884b043c1a8848919d200ec2124489821e371c02d845506a22fbc08481b3038a1dbc4c541c59eda1d8c1e68c37243207121e6c1a50b4232d2074c08f1969016e0748c37021e016c6a3815b00e601ec0d98dcb093e370c5ff8b6481d33734087805b1a8e056c1e4835104b601ec0d989491b8603a41e6878d0926000c9098cf11b75016e02d81c5838a31f202dc10f007633a40a880c504b601cc03d81b309e230dc4c58db10ede1dcc7b6805b093e48642448dc289e300ec67481b3083706941efccb506264ad21e4c10f07be347c1e48d47007633a4084841b0ede1d1c6e681e103c631f46da8085168d106e01d8ce90366262a1e4c3df021e056c68f83c91b7a01cc03d81b309e231f420d849f1b8513c608783bb1b9a07dc6da441b879a3dcc90643df87be106a1e4c3c909cb00ec0878351084b3e3c6e643c99b7a0f246e681b3021e0d4422a8dcb19d205446a3841b1a3e109463e849383ee1c0a212cce904b6036c21283ff1ee21dbc5ff8f6d100e1ddc6dd8115186d10966748109008e096c26c8dc7100e36ec3c484c50ec232d43aa849307ea42b220dc10f06a22cac6e643c98792347c1efc1d71b990f260e28c7d19d2043c0d98109010a37340f18db513161dbc19cc747168d09ae5d681c583c23732087c25b00ee01cc03d81b31b56139413d8283021e351c0e2826b06720f241ef8d4b1b8603a46bf80331b2201146e58bff240a05740aa8dc7196a13142638c91251e16442d68ace87bf370c074828304d609ec6bf803300e601ec03b84e51b22011412d8dcb17fe48140ae81551b8e32d426284c71b7632442c88a92879336ac0878d470672370c0748283038a09ac13d8d7f006601cc03d807709ca3644022825b03660f24791878d079b0f346e543c980e601ac03d814f02ba33a46e38b09179d0ce66d58283038a09ac0878d4704f635fc019807300f601dc2728d91008a096c08a8dbb1922252422a86371b9622ec30d916518fa036c19c923710920f2426b83df12ba1dec6e3873d09e2053c67443399b9e36f46a583cb0b86209c1ef426b9b9e10942108dc3022a36ea0e2cdab021e351c039807b00ee13946c880450506373c61b81c504d637340fa81ef19d2347c19c84270842106c577433984b601cc03d915d104249346e1426b9a8e053c1988ce8838b043c6a38c3704f635fc039807b00ee13946c8821b04b606cc6da81c518fa09ac67481f31b9909ae0d9825b00e601ec03b84e5050609ec6bf8d910436043c6a38c371b6a071463e80e11b9e053c1358dc7233a1dcc8578b131a3d09ae0a78135186e03841418dcf00e601ec03b84e51b2209ec12d8db71afe00cc02284c5191a36ea115c4c5196907160708d91010246cc3ac879d21f1043e01d8ce904f635fc0d9810f1aea32d2087c1a516d9031601d8ce9021204145998d1e807700ec65a803102c62f2c629800318fa03140ed8bab222a035c07a83311b8630dc6d581571b960cf419c921b04d6) (ReplayFast.packedGroup 6 0x4cc6268ae90ece1d8c018814f04060004641804f192e013463d8003167232ac01d8c750636014c39e825f0016016e15081b080a7013c64b806900d62c9c20a8419191e32842c5826500c100ee187804b18b604cc6268ae90ece1e54026909b18f500060258c5b0076014c000805b1899017620a8419191e131465040018266014c01d804d009631ec1308c5b02a20d440278c9700d2019c03588b7068a1abc255850109fe13146478ca5082a0174613800101c60c84462800a80bb06941e08c7280a70c4463a805305420efc005405380a60c4c626405380d2309c01d804b18b6054465283c118e6067c6328e6f021232a409f876f1eda1d1c0728b47193a322c0f19114807700ec02f830f0096316c0278c9709b2328426b8351003e35ac35886a31802017464784c524aa014a01dc04b18b6013c64b84d91942135c034803a80bf012c62d804f192e136465084d700d2017c01dc03b238d017e0258c5b009e325c26c8ca109ae01a40368c9d0a52013c64b804b009a0d441a28c5b195231ec13081510d621a8c02f834b0f5e0bf443480a080bb3274025804d06a20d1462d804f192e32a463d826102a200d402e805f0f5e02863d18c73011f078c562405d809e325c0258c5b09b232841a8804d06960c141bf87228077012c62d804f192e13646508351009a1a8c1a586550dbe019c404804f192e012c62d84d9194201a426b91c70d62013463d84550076320c0a8826100ba323c20a83cb100e0f743e187a10f62017c18788cb009a31ec7bc8c7518360b9c03fc6310015017603491c70d62013463d804b18b613141f78c4d05d21da43d8805f061e0c547bc8c7480b729cc5f0403b89ae136465086db238d002e03f800b00b6351c047803b00ba31440778169042d023e02d8d470076017403f8c511b9a023c9038c36811f32d402d8d470076017403f8d1f18a203bc0058bcb23c6372c6e385a10ece22bc3a791ef1b8501fe6e6805b1a8e00ec674819f034232d461b807f18fa020406c8bb280ff016c6a3800b033e32d46e5808f00fe36f401d8ce923ce495c6e38dc3083213642b287f0811f016c0628d4680ff016c6a380c500b6351c3ed8dcb00b6351c7e38c7d033e32d402d8d47007633a40a6811f13fe1d9c6e1874f01fa10ac926921880bb016c6a3803b19d201746e38153018a023c65a8dcd0186372c03f8d1f03423f1c61b80a1019d01fe02d8d47007633a402e8dc702a603140478cb5023e1d843bc80c309ae3734005855d0a5605fc297807f0ea5030e0478cb500b6351c02e8dc7007615f4674408f80b6351c0058169011e030a050c05b1a8e03f401d8ce909ae13646de842b200e3a5c8ca408f80b6351c0cf8dcb00ba371c2438565084501766e5805b1a8e05c400591150142016c6a3800b011e370c6e6845d00ba13a40748c7d175a431a074c05b1a8e002c8f3405d9b86016c6a380a100163a2422e805d1b9a016c6a3803b19d2002c03a80ef05be479463e867f0f92431c68f8bad033e1022050cdab00b6351c01d8ce907be016c6a380c51b5600ec674815100ba002c5e581a5033e30dc68f808301d2151c6e691e509ae04f43b78f6d1726028463e88af175d03a6005805b1a8e069461b819f1a3e020c062817102fe1dfc262874f1b7646bc06140cf9b8627fc63e405d80b6351c0b8800b00ba030e88a8dc280bb016c6a3803b19d201746d5841b090e002c61b845d255a261a02ec4870016016c6a3805d130e1174047c08f186d017602d8d47001601740478475098a06ba047c0f51d11017602d8d4703424ab202dc05b1b8e017468f841d1b9a46d46748dad00b6371c1018bcb1c4a2fbc26384bf1075022621b8077816a252202ec05d00b6371c03b8dcb001610740478bff086e0222047ce6102ee22044cb813312da0e0c4bd8aff1e1a2612044c05b1b8e01dc0bb84c51b7612fc6e5808918fa02140058bff1b9a023c9408ce923ca14bc3bf855d0e9e39cc8df8949186d023e6e58dcd00b6371c03b84c51b76022463e808500160cb420e84d709da13a46748dbd021204f486683cb082a1dbc2a38fd4811302246e1800b065a10746e58bff16ca2c7a044c00b179622ba03bccb5020e1074757808f0ec21db43bc8dcb00b6371c20e800b17962ffc6e688af18fa02140bf852b0aba13b4074405b80b60174005832d083a372c1088567129e1e2c7ba8f831b76045428c8dc280b72b9c03b8d1f00b6389203bc077196a068c108405b80ba0cc4674805b233501de02e80771c490176070805d186d01de20e8ae7066233a40828bd10a163aba02ec00b01b631f404480ce80b7159c6e5400b8016351c02d8c7d1b9a07dc712405b80b6347c3fa800b1c4a351a02dc05b0266030a02dc00b1a8e01dc02e8ce902ee02dc0fd805b021f06cc1d6810f0025016e00580770186016c5e58bef02d60da41958a4680bb017403bc07702ee02dc0058db5093207e2061c077010a06cc65a8107024a33a406187610ef237340be81f51d89049665a800b1a8e04949dc876e824b002c6a381b3002503a60098ce8818f1d9404740c3801603a46a340778016351c57081b30eb21dc40098ce90eaa1e1c3b280db00ee0e1c38180e90016351c0d98bcb13b6371c4a78dca80ef06cc0058d4715c21d643b8801319d236d402ec1f51b99004e0a790ae8017)) (q (ReplayFast.packedGroup 6 0xbb40fb40e796362d347724063824a4c0c135823717da082c35480630966154c7e2854501ce1edc88a8ee91e3e18cc0df8a5522c2127a073c553149635b48fc8c9b017e4c4c4dc4063824a29640318a3b046e2fb498186a904d6292c10586f5052a15cc283850b150212b433f872701ce240a14ac8110fae210c82e86850e6626e2031c12511d2018a135c48720763d32133c0c104cb067c34f4237824a4c0c0c588e913da292c0cc8a3b1e9a08dc2e28a84846f1844220927f14b2448c7d7868510c621843eb87e308fa39541f984b71501066622580b5207604144a54125870a0e04458826515ba099c0c59303024a181c2a689df0c2205ec31f866f0cea1c1c0678f6110c6176c11b87cf167e06642334125870a0492133c265070a04fc1328add17da0e4c1c083852606153483a873711be277a132c381070a277c1338b4904ca09ac5f693030c0e0e142a688df102220343e7873526aa416c1eb80cf0a3a3012135d27f04cb099c5a48381070a09944d09307070a0e041338b4913c2277c981860707020e142a6848b22e615c44278811101a3d843e787d70e6a4d54421905b07ae1a142e580ce84cf0e041c288b100c509961c2838113be4c0c2a682610b8a2fb2130c9e911bd096638a85d90651092630880bf0901042e0858f4882f7181c30886e90a9a3efc42a884d10ae1f3c3eb8e510e6e119c7bd8f0720661c1c0bd82b70c8620aa085c6f52186042c1758fc9198508ae56e93cc843f2b745154211851a0d9a0e2ca07145618444f6838d027e4c0c38688630fae44b40e285f30c2e150491a8a230aaa0ff450641c5940e28ac09f861113da0e3438688630fae44b41f98f7b016e219439b848b0dea03a40e28a0d096649fc5f6820b017e15cc4d3850705da0b740fbd0a9067e0cf428041c58c220e3438688630fae44b41f988650e6e1e9c2458f6b144612dc067850b1c8a429c2b989a7047a0f0c763417f82524c4209fc0e9024a27b450389f91456112c05a92eb20760e3430889a7020a4c0c4a5817703161c345f6886504161e0c743412581d22d24031c0b52076018c082c62b263d03be5a489f881d3231c1c088b081cf20ec37040e5881e354c36e40cf819e03947308a2681cb03bc0728fdb1349039630288c301ca28a41c88e4d144e039c4b780e91422476c09789f681d3230c60740e79452230c83c8e59025e05dc0ca8a8d10b5039641a80cf81d227ac76a88c301d227ac09789f701ca033c07340e5945203a496e89ea819f03a44f580e514223b6406740e98702039e73c8a2681cb181473c872b01ce27dc5028e79144e1534072896f01d2204446f40e981d2039c4fb8e79144e03944b788c30fae41744d286d101df0e044f540e99cf2289c07389f70a9a03944b78a050916389c3db91151dc1039e73c88c30e56186403140e59cf2171439540cf92de41e479889a5052a2882062c44d00462c840568a8681431abc05040c3835606bc052c0f5042d028e2558bd481430434480407f895a1fb202ece7900b9018e53f88da80bb265c02e838112f5017e0558d4080bb01744b68e791e6901764408af080a735441b4403b89ea140a001c1b3158900060018c7300760694626804b18b600041878ae90ece1f040278c97009a31ec010806d168a31d411c80b507e2323c3898053099900060018c73007606840d28c4d0002320c0268c7b0096316c5a28c751ef2398402e88f906f20cac733405d8076329473080b5070a231c459854d117100ee0018c73009e325c613803b033e31946528e6f00ba323c20a83cb08c20f743dd874d0145017601d81330096316c0018c730076067c63281090002320c0278c9700d201ac02e84c51942136419d403b984e013c64b804d18f6012c62d801f189a2d1463a803b00be3de492a87011956165c95388bf070a255a02fc04b18b6013463d8c4d168a31d4010806d164e0c3c57487670e9e017c1f88455014a30d40718469001618ac14e405f989a012c62d804d18f62d1463a800119060c6c345403b8096316c0268c7b168a000c639803b061e017a01dc04b18b6013463d8b4518ea00ec7bc405f809e325c64784150096316c0a68c2700022ba43b087670ed61f1c3a787c10f9a17740298ca109b21d4428a84030b122072029c04f192e012c62d814d020a439c22a91bc8077323c0258c5b029a04140278c970b062f0408f4003840600ec0298c7500fe309c6dc81b1005e3de42c1804b18b6053c0278c97009a31ec001805f191e162c2628cab194a328413184d90d55017e0278c9700ba00bc00183cb103a1dec39e805f00c501fe0298c75054201861e1800a80a7012c62d804d18f6014c647806100fe2d14626407f809e325c0258c5b034601742628ca518ca328426c8567114501860298c8f009a31ec12e80330096316c0a7804f192e000c6dc8b45189a01742628ca5194213642b3805480a7013463d825d0096316c0a7804f192e000c20a8053184e36e4483805f88c23292029c04d18f60974101804b18b6014c62681a3194a264c02f8c9d0ad22eea02fc2030096014c62681a3132631940278c97082a013463d825d0066316c0a7800300261dd43b987971e46464c073807f1955014e0268c7b00962d1462d403b809a31ec0258c5b0266313401d8db901ce002c1508b4518e900ee187804b18b6) (ReplayFast.packedGroup 6 0xad41d4889e8403033437c81210e5600e403480670482085c15282370402250c2a6931b121108de2c08137871604da100c06900ce085c0eb804f096e1ba42aa931b040224ec47b891d121e15e43058f310c0e11041fe886310be395c2cf87d7050a121411b82b5113d08062a688ff11da23bc8f486971e620ff421f886110be448c3f487350aca136c9d4864107020802152c039019a048437c872b054a0a5215bc3051eed0a960668121048201a40338217054a0adc1c08ed3119d0ade02780490f360e341c8804d1da64cc444b42a5807201a403380cd0242090410b85550a561be439581d7009e12dc026804900962564492891907fa1e6c6cb8cfd1926383c69482b901be1b0c02842958716156a120c24104950a2673288768483013c37c872b096e0904991818b03123d540bb824904b30e04475424987023cc45ae88d68483090402e9323031209161c088d8848306cc125423f916a0e0c46741218e4e00e438887150de62e2c034806b06d2048457a422989560432100c8d91f7e2332066c03904021ac473c872b0452250403480670e2a08fc10b888b0416222c027804d0092245c0668f57071e22aa11fc61d12ae25043588069009e01ac036855906ee14a44918917118e0da428583fd06a6376a114c8e9128208fc30e871512ae08a449a82410ab2248c48b850b094609d4245860d07fa488c4828851129a16cc77c424180d2019c024804b00d601b410b888b002a0912114c94100d2019c02780490aae085c4458229122d08fe358872a846f0134024861b05c108761c58923128201347e189350496062c48b91e910860c2c4ab42018072013c73c895b12821c9c25b896312ae3cc443187d70716248c09b89051086245a09bc24b2636156a05ec1f712a5021e7d386af0cd2043201cc0391cf201240258087122e243c100887b158a0a9405e88cf032a24342a48c60817b012c024887b054a243c00e801b06d60674447890b0092013c30e891310da0134025929d1132082c6b68cdd1a76359c6378241047e105c1fd80df017a04da100c0871cf2245c01c913d15e5063649a838111ad021e01c8087031a4a8c30e804f153221fc442888f10fa0ff4708848b203a21e20c6c61d009e0124493893b111e24741fe85c500ba325405f929d113d021e01c804f0092021c7d68e14810f39e401c818d010e0124027804b0a0e13f412c8922831b021c30e804f0092286c2a4895707fa3eb470885651c29021e4a086f1123a021c47b8fbb0e4e1812043c61d12760124027804b031a11141fe8c95010e44fc3ff8823109616cc1008ef91271080630e893b1096160c3938f84810f05dc0e0805d075a080201cce79009e01240258295046e1bb422280390492128c0c682b70c220d6477a8faf0d3223dc431885f10463bbc89f81090e5612dc465893b127215e41fe8a170c0619d472b864b192a0e041c282b5043a021c17d8288856f012402782591285092673c823700720a54124804f0092247412cc5492251092673c824880730a5401c8249124500e64a08963088a013c7d784a310be3bbc125853302ee08041c3872b007212dc4ab42379cf208dc1358934846f39e411b824987161caa11bce79046e09ac4934237852a013c024824b225206cc14a8049009e012c1358937123616040c68faf0d3221843f482370092013c025818d123601a4026806d1c2a14a436086d50db21ac42d782491df224b449582590b72136c6ee84a5022f0e1408b4295921e013c4368917123200fc00e801b003e012c135890d0a920a54485838b0a4629f48d589151226141c347866f1e62404c4308ed916d2333214ac549226e40b433a8677122a24444aa88b484d7472c0c5824a84b30134024859718f211e46cd4249809e012470e8ca708f238aa11bc4d90aca38420bac35f02e9084632686550d1a3c020fbc04f009a185c85341b7809e012402581b6838b0124025824513260a9439387aa83330e141c080cf1472295c4718a631f4a19d45988a7482ff26b44d78fbb135104fe3468b190ccd042e054922a81cf4c0c01bc12500c60dfc46381f717da082c07386191c8e00dc0cc91cb23d227e42a9813f134e41c4176810b218642a412c83e2827f12b446386ef050e185405f882d143a1a2459b4037918e05dc01b901d163627e4108813f134d00de0bb88c70dea14e401b88c914fe269c4fc813fa0ba1e1474340e780c60dfc0fb8bed024a231c37a8fa902fe04fc0e284871c8e115422087b7049244544d380e70a7223220fbc125031617140e2417f824a018c0bf818b06fe07120bfc1f7095a05fa0fbcbed024a3ea472382370a0e0e4c783938110c905fe5f681251f520e4c723823702fe07da11bc48b046d07de7118df703ee158a0bfc17f17da04947d483931c8e184411b848b212d08de031837f027d05fe5f681251f520e4c72380630ace1594125817f0ac607dc6ab810b2126321405f837f134d07de37a83b1178e2324176872b08a2113c72186c9014105fe6fd8b4d1635018e09286f513da23a411b8bed14964c0c105826b00c608ac30883930e1a218c43287d70e6e1e0c2b98507052a28ec82e89b9095a07dc5e384ad0dea318c464821102fd07de47487b7222a07dc060429594962a2c47881771d0a26e20fbca4b147641748968f7b13720fcc05b861b161a))) (q (q (ReplayFast.packedGroup 6 0x3c144924137928601a4036895f026e2494294939c826f01ac03681030bc6189427c4103809e013492e82f112b102f6006806700da127c98d891900920004034806700d601b444680bf11e222b2037c04f009a012c7108c2509b2344201cc6a907420ada006c039001a01bc05e813712320e4444c810311e60e3446741378d5223f2090c133197902f600680391bfa013c6fa84170092000406f804d1b2a012c67a80bd00de00fc0908cbd0062053409b84950c9e1f7c12f825d1eda002c6c09219054230fa09bc04f1bea105c024800101be04dc3f084970a9a380a09bc04b23e233d2090c00d007237f40278df5082e012400080df009633d40378137024237bc2628dff1b5213640a98512826f037c24a87dd0fbe1d547b68feb243234940d18c3e8243116470140bd80de00e405e4087871a23a2037c00d0242040c479803900920004027815f02ea071c0378087111623a4978838d026d04860278039001a0124000815f02420ae40378087115505d60248001009e012c0ba406f801a00e40278049009600040af806f038e05d69c88d0080df01bc09080490002013c0af82b9032e21cc4198174832f4bc409080490002013c0af82b9032e41ba10ec8ad071a225a0cbc06900d6156c0c58201115a0e3444b8b8b06ee065c1b442018316040c8f4406f82420124000804f02be0ae4920806f02eb01a4033806b00da2234439810311e60e3443b406f82420124000804f02be0ae45e3838100de225a0afcdfd08f237d2066c04d009605d2006c039019a003405ece61122d003600680cd026e00e404392f1017a222a09bc0391cc2258a066c00d00720124000806900ce01ac036813702be033448c415f826e00e40af8381040102f60348067042e02f2100cbc70092000441a8ff282bf00e41c08835119d04de01c92f1001a0e7c12c412180920004027804d1b3211e46ce40cd911a02fc5e388ac817b01240278ffb0002012c60581bb08f23402006c0391cc20032043c0391cc100360668039009200041c3806b00da04dc783886310be208c04380bd024200344a681f70bc608044ab400d903600e41c3806b00da057c00681f70bc5003630886eb00920004027804d18264a9c43889470aee180c006821d1c26367423d8e57056a48cc450421d80920004027804d007e012c06f847908ee34046cc8e5702a20ad4472415f904600e40248001009e013401f804b00d601b42ca85bb1fa6178c6888151040221bc0af821d1c26037c137873f0e9a1e5c01c80490002013c70980df009a366431e8e6b169e0a849d28c42843b11e42cb8d9c82bf057c85142018b6a4b340afc4791c5d048601c80cd010e057c05ec3871e0e219c39c885f0e6a21843f186110092000402782010242256c05e804900020e1c027804d009601ac03685950bc618f468882e307020f1c47181bb073e221a090c04900020e1c027804d00961a4410e866f19d616cc31e8c0d254e0b8c1e3832b070204847f28d1111ba06ec1cf88828243251c342902b262a406c090421d809e01344a68c991fca16cc9538956810f0e1c78388610fc6033401c808712b6089c10e8673118e013c02480010402256c8938957070e0ccc180804b0d7622f4283870f1245089e1a883531fae231a043c039224e033404389530cde08741a883531fae22fa10ec61100920004034804f19d608042d9863d06863c9a043c0cd007201240008087178e229405f8887073e0e04471415f819a00e40af8bc71149057e01c8049009e41bc00080bf110e078c1e08ffa810f0e1c78388610fc6218c066803900920004034804f00d62f1c04385b306860da4100815f06a62242100cde508f2377a0afc049000202fc027804d0b661acc612835310ea0e7c05dc3810e45021e01c8bc70b7619bc34b85791046184402480010d6e22f485186bd27420d447e9815f08f2141c04393890175021e026804b010e226a05dc03900920004026803f009602fc05d82b519be1e444098d87171e0a8462341378e0a0e1c48a89170cde420c348886310c2206c3f181371222080435b835127123f5c45a4201a24e244c027804d0b660bc4027804d0b663c4448b890f049615242a681ef121a392447641378d22013c02681370b6616d49538912826f19bc35b927b06a20c44113831f116903361c38039009e013402484b7019a41bc11b891310be3c4439a85d71222398448b8705121e4e0c135890c819b1c1409b804f096e1c141c38039046e218c42f87d71dde0334730821d12090486496854b11fd045e027902b1c36247c7ae8946819b1c1408b40398072033437c81210e56080408bc08f022e0a5211bcf311e0e244a08bc1172636092a08bc117070e013c25b86b10716092c0f791e9087e0904027823704c6256448c892507fa122c7074263a0ea012c39b87d10fb2098c48989210c22122c72f85e72259098e3038b9b035606b4099809d08ce22d211bc04f007e242447f88ed11de21ac77e88bd07fa2bdc8918d6504c6123c24885c6822f0e1c02784b70d621be411b824b0aaa062c0d9931b23d210fc120854d121223fc47688ef0e121a5c45e83fd15ee448c43088670b66098c2b285690fd21ce472184db09be0b8c2528117078d090621f83870dd2250c49d88f7123a243c2bc860b1e62181c1fe8af710c6217c72b87d7090a) (ReplayFast.packedGroup 6 0x23e0008b2e810f0004596407d80022ca203bc001164901be0008b3080db000458d406b80020f6a02cc00100b101a60008b0e80cf000425a40658002029a027c001161501360008b088097000458240498002206201fc001160500e60008afe805b000457d402180022be200fc00100590076000807c803731046e040158a1a08342b7400d8c321802001c03f1c69000673c80010006006c001800d03ee255c4a080690029006e463837f11d200741cf86a31a05005688a801b1115000e0008003002a0e1472c88b0803b0e7c15b401b8006003402680490096264c0db820b0c5a31c42cb8cd318ce07046894015803a000600d800d00060054382806f0e56007c17e80010d5e013c1144001801a000c00a870500de1cac00f888b12b625040108069238e019449180011a5d007e0348049009606cc88a89928037006c122801f00de006c00a806900720e042a491db11c617ac466860302663b9c46e403980360e0401c404f861e01a4025806d0a52135c0998e93073100e6391804e80030124000804b1f66142c0478d73021e3422010c01f002a0124382806f0e560c3c001804b176e33d495a8120803f0054382806f0e560bf400d80030092012c1c38c55010e3ddc3578391071a0874033887711c62354816820111ad006e93980038006006c00f834d004200e4786806791d21c8c46c8549009f444446b40398006006c00f834d004205dc006806900ce02d401c8469026606c4266821703121c8a01cc00d0c62013402792a70c5600541a6866b11d21c8c46c86852222092200fce790036000c01080a1016a003400f828f1e1a42f43188ef8804316040ca88e9119a153446c401b803639e400ec37f0702231a00dc38100060d341b58177002a013c026801d003600e4099806b0b02067405a81b100420754261892280d70034033806d203a127a01cc06b001a01b409980770361008601c838d070224d401089168073235c6b488ce80431fec9af4003800606240c58177002a39e450f818d004223a412481f70d0900861c685e510020082001c0390006005438280bb0ac101ae034806723b900e603480670366085c0d980150e0a013c024804b007206540de83870762391455a8015001a121c84b86110c16244a01cc003036641ec00a40038092012c01c8c61000600e60348067007201ac70081d5042d01ae00a80bd031606241c3804f009a0e3446b84c3119e26d446a4039802a00e403580bd870e0e34144406b807201ac43f80bb832a21dc1c0888b06fe0d3443a406b807205dc00a805d02321914831855080730054027804b03fe062c0c4838700721c8c46b84fd11aa1a6425192fb119d00e60c5817703fe005473c8039070224d2010c93f004100e61c08387128204641d487b5115500861c08916802b0054010800d00ce01b401c86330e52258c24f8f0d04b100e600a937b0041005601c8021002a1c940504015802a013402586a9075a35ba00ac00d0c661c9431386f300d2019c026804b042e1aa43f682fd069600540e2888b070221da00ac06900ce01ac0368015252614ec9b1829f0361028607480a106fe23a2050c38501d101be35180cc807f4eb470f4021807e0082032c9411246142c4ad403f807e01240009263122e4bc444580bf106622aa01fc049000201a4033804b00d601b401f806f111e1a9c48788fd1052017405f889f074a085c032406f8c3a00fc49d804900020034243891d121e01bc2838fad04ea249c2ab805d017e0282037c04f007e247430e893b121e0ff40268d9900ce0034036849f00920004037863100160ac4050c833113d01be30e893b00de187477c8f850d3a3f8201fc61d00920004006848700ce013c026804b00da00fc44786a7071612ac24f810d1052141c0508da11a1a386c2b6880f101a1f8c7778735205602ec05e8913122a16642cb86bc817b11ec79b85310c8219140e08885110e165c35a40bb80d2019c035806d125a24bc49485990cde4032050c6f9009200040348067009601ac0368549152a243405f889d1df6445c032c015132500fe050861d001a01a40368921017614a405e890b007e152448d9109222223541c188b6807f11540248001009e013401f804b00d636846868e1b05e238cc1fc83f70c6210d40a9800b1c16037412f8064817b0034033806d093d02ee006806700da127c05080490002003448580bb0a92246c2e2887d017e4bac44d40bb9196247c301861d1242242c30685790dd20124000804f009a368470d82f1017a11ec31888550fee0a1415a82db1135028600680bb009634340278e1b090e13642b6880d0e6a135c03480a1238e1874033806d093e02f646581168177135c006806700da02f424f8fad01764bc42ae40bba21202ea05ec5490c3a0034033806d017a127c0819109222208fc1fe8f86820724b41fe890c817b013c0258e170ace142c70f8ff109ae0034033806d093e000c05e855703c6240c49740bd9b4e21fc443826523d10286027804b1ae100864a180bd126e39844b1854918320034243801b004204dc344815f124a12ac08185070141040e492838b12be19bc2a481030b66013c343856d1212203c40683ef0fc63bbc16486b50c8a3cda0afc0bd126e39844b189430a92135c7a74137928615240278e1b0096343424389512056215c39b81370716)) (q (ReplayFast.packedGroup 6 0x16c493785aa864301d403980fd01f63eaa18fc68d1076333a181c4b907a9097e07c80e883ff1a340ff417b8dea05ea121c25f0485071605a81c4836f0c0c0db42c387520b0a11bc2fd046d04e63388138836b0e4c68b4013836a004a03ec07d025d0c6e37783ce8633182c7a243158cb61382189c16b1ced0c460b187ee86171494293801c86030db415c803685f712ac08942f18a3a1bcc523872712060cac29b414b8e564c34353814a85df0ba48df42eb878a002a174c74d0f764842173c0f900390b86139804a85bb3ffc7588eda8587187c12b8e4504960b8420380cb010d08de5ce84bd1c8a092c1e8926e845712ec00f421f8456087a107c24111b5019673c883300ca1c9c16141999bc21a120bece7914dd01960be80650de6294437c8837260505f694e817d0aa6066437982dd070a20dc4ef419982fa4b4c41987270a9a181c37c897f20b621543e7929d0aa625d44bc84ab09161bfc232850707ae41845f6417d80ca05f40cc930712ed0666419872700ca295c82d88570e6e153446f8a3e82fb4a740328a4f088620cc3938a5720b6215c39b884d1e12214c3f188550f9e234c468854d0c0e3ee47c485310942129c254855d147e06cc24586ff08ce11942b885070a1e144404183d7041e05f4830877d13c21eec3a093890b820f820bdc4b30a8a0002032c2e7046e01940bd82e909ae11547dd819885d3153453189790a16400c82d42e790661c9c310823705ce135c22a817b03310b9e82d82db109a3c247e192f5148108de032860502f63eec52e41ff846e01e40ff42dd8a9a082c46f8a61101a0e1427189e300de297a16dc66f26c90b5e250933e858705ec5328a8114de0b5c52c92d31302292c22a8f4d0a8e110c47386f311be2044407880d0fae1eb43f18eef0a5a19043228649095220dc4f682c306a64e24288850f0b6612f4342860d0b7a3f9405c8a770e861a2418c858e85af11547a68a4b0593151c3fc417b88aa17140bd929d0aa6019473c8a6f13022a0452c8f4d0d2a142c03f89ed0587082c72990470ae50a562d985cd26a61a120bdc4ad0fda049637c812480cb0eac4814037806e26b40bd89b100ca26ec14a89a11caa20f47288faf13550a564d88037135a01944dd80630dea05ec256834d137219bc5ce8685049216cc2da83431365019673c89b900ca01fc031417f99f61fb475e4063806e26b44d889af094605ec73c89b90cde05fc2a481d30b663be44d986031d7226aa01bc2dd136212ac03189af052a4e0c42b8737109a3c2442987e310aa1f5c2a480371376186435386f302f619bc16b82c91fca1a144d584451e6e191429885710d6e05dc243848b0b6626a496c92a1080e18e41618385134248b400042c9806e0b244dd42d7859205ec44a88931fca1a144d584451e6e191429886b90d6e1234287856b0b66170496c83f308fe2b8406d905e80c700dc03189ba859305ec1a987ed1341018e25986f90fda018a14ac17b13660a5442987e310ae1cdc16489a905ae143c28885070c0e213478488550f9e15243378895112612ac4d5935509163cdc23383d70ae2191425380e11f9641841f085b313421dec1aa86b685af1bfc4d542c9852a214c3f1817b0cde12ac9ad86850d26403214ac17b20b626a47348065870a268201bc17b0cde1a4401b89af2032128403289b3052a218476c87e3201a26a2032c037135e180c7c089aa806f05ec37a829510be1cd482d89a9203a39240c980370d1a4444032867a806f1be401b429582f618244d5417b852a05ec4d682d7136e4dfc4dc82db109a394478489b1059226ec2a487b913550b6e4d889b705ce26cc46582db13510b9e4d8817b135a0a549c182d7a4fe26ba0bdce79137226c44db82c913760b5c89b89af13620a544db82c913764c6c4d4817b13550b5e33b867505ad0a564db937f13560b244dd829513723c1c42f8735076226c416d89a905ce158c2b0851d222200da173c9b1203a38042a489ae85bb39e44dc42db9f7e102c33b82d7936625544d042c9859226aa15ac4ab05690b264d882c9135e1bcc481923f0e4e02844d993731372180c33a82d70ab23f9c4d642d78cfe1574255883b1f250b262e2923f13622594105890305921c544d58ee9135a1a7433f85850d0a039489942c9a47e240c38c87150d3a0ade33f8ad0856b19fc1a08b54854b128c685429f8c9a48ba14ac03d1a2d016614692948047009c01180a900b10a260b48f3e850b058c79f42818f6e4452138cb6d055609c41a2426f9d3a2d4c154426b85fa1a3494091f714d9099e1d88fde84cb1abc57a42639d02237a12cc163222901de03b829e849705248404225844a019a114cbb904520a6a124ceb5213a3cc20e9c5490cde074a09fcfc31fc63952000c001027d09160008266818b0004062412f800204ba120c00114fd08fe0008b20824f0004093423780020d92114c0011731089e00084ce843b0004290420d800211b2100c001191107fe0008bfa8183000406041f7800228220e2c00107c906f600082ee836f000462b419780023b7a0c6c0011cd905d6000928482bf00046e2413780023362090c0011a3904660008824822f0004578410f80020c8a086c0010501040e000865e81d3000441c40dd80022e8a066c0010d9d02f60008b408177000459f40a780022cda050c0010b19) (ReplayFast.packedGroup 6 0xe2e73c8aa886fb39e44e8437b9cf22ab21bbce7913890d9e73c8aba869339e4542433f9cf22a8219bce79154d0c9673c8acc863f39e451543119cf225c2186ce7914190c2673c8a12860f39e451143039cf22a22180ce79137d0b3e73c8988858739e4547429d9cf227e214cce7914750a2673c8a9c84cf39e4563425f9cf22662127ce7913ad08e673c8aaa845f39e454d42299cf2287210dce791571083673c8a7682f739e456c414b81c63df20a2c30700d900fe01f8299041a0df42278451061a007a096ce79262e039a06ec1e31d11013e73c868d221608bc01e8ccf06ba04b40a281b3061e037402741459cf20cc40a28b1703ba052c0bd85fb144a2dcc010417b9842180414e8228825b39e4667803d1daa08bc88582fd0d1a17c430d86170c324a2c395812d066e0cc44178b1718a60c447028da31a660c04654412d8c3217cc096855b03ae47a2096c1b300eb0c3c027cb151a1d00f673c8239221601d4027856302f6333c395803d06423a2201ece790e56186c09683b1007a38120bdc22f009e186c03a85f522160c749408fdf02260ec4096ce790e56005a089c169034a2d9a027ce7900ea08bc88582fd02261bdc1479035025a0dec335872b009e3d0c00b8289063d044e73c8075045e08e488582fd0e56086c0898ccf2502099c12782ed0b4e2f1c12f843902f5097e32b82cf067d044e73c821b00ea442c395822f061e0d7418e8231076200f40898cbd17ca0cdc67a825f0c7642e442e82c32569097e67a8cbd16fa358495a8aed1afa495c7024231a0e2169c12f8bc682270bf434683b1007a4a2c1a48be50226289210dce7900ea442c39586ad04360d7418e8231032e173c5df8634846339e410d835d0d5a442c395868d061e18ec6f38b7d023a03e4079856320e230841d8803d14da33d457692b51979086e35682fd199e4a049528ea680eb1fb403a86a90de608bc346897d14da3a9c18e8303036208bc79f8023004101d630c87ed0d5208bc11c8235221625f41818309222a3cfc10b8e29046201d4667821b0bc50c2611786a90fda4adc379861906061a3409984ad11f6069a181c6190de60234010407987a612ec03c423f8d1a04cc74881aa846304a435483ad25020694155831304664164379823123c2270a119c307257508c61188b95052208fc344802107ce4154265415f8a7a12b4346815f16e208cc67b4005902a3f6400242ffa12631fa16ec2ad0366082c1c78d5b2126321c3cc8ca4857b1a8c7ac80bd04f9094e1298cfe852f0644733427f8a161a543f588451ed2136a08fc107146e047a06fc18502523d42020c0df008109f66008f33009909de0aa81591ab109ae0c580e4836b3b244ef403d836a00f212ec72b0d4e4c320c6c507200903964c78309060e0632053c6a911fa3c7c78d92f10cea180c32a8669060e0cac05385850dbe039403585390b6644ac181425794ee3f6c4eb424b8292092c16e424782920b72116c6af11e905ee8db82770bc501c603880f902f5086e197832307a216c2031c38d0722018a0f5c61b057906ee61c8c3d1bb1017e0c380cb00bd00ee17e8237173a391412b803b022505ee83f92810351058634d8b10827739e44ce413786161e3a032c065006d04c6353853d02f503de379883681e3346c80d80b508ea1134224836681db284c1bf8a6481bf0d441e089ee81170d4c509404193de0edc6d240339cea35b406f8c6e802705cc36d91fa800f35b40768e8307860edc6e08dfb1c5a09fc36c85f706620cbc6c280411b36086c12e8013188a038484d80330f26001c87a40139a0a05b40d1808b1a56007459e8013087638443ba8e2b0b2e467a076cd6d061e3a0c1e18dc11d9638b206ed2a30e55022e682814f01ee03b46e08c9b0012366c19783bd1bf501060458960806709fc6038173065e0ccc6cd80331c5610ec74d86db003a446c57a403384360974682814f006601048d08e11085a03c464d81bb02761dd43b987a10f2e3c8c12385b70459022e6828eff037607ac64d401b8036351203dc14704d501e6228801e80e7406c05a92be80b719fc55b86a315fa1b8a00bc12d04fa005c038807900b62ee40b0811d0261005e17f812d00b618f4039827d052e0bfc0968bb906f618f47a18b510c7629ec98f901f0c2e47fc04585e3002e10bc09b407380f601cc06e832484fb04cc1bb40dd803a037413e437780b63bb414b82ff025a2ee4755863d0d1a1bdc74f832502e6007488d883a806305340184297825a016c31e8e070c8d016e09982ff00b64d8a096c12d256e0ddc14b80c0825b49d407e91151d1204b21bbc6f7106d0b0e3958aec82c33aac1988161208904b60969044852f10dc17f81331d3e05cc9b1827b003a03e40939326823b0d6c1ae801c8063010c018811c852702f431e424b8586092c7228293052e0c2458e437582660fbc77c8dd70b2618b4994802086cf021c2644365895620c21acc4ab0ebd0d564298861202100f601e896913050d361ba8542868337241df8de8867b0a3c7c8926c867706240d6433980160efc6f6432d8cfe199c25f86e28257393c5488ac315410036379800c8167065c31b40ad8b6619c475a408f8d1a3ab4346901f011e0a4411f812b044d023e80f82a3054e08d405680b30042023a194c0a1019d048e1b48f2702450c9e3ec85ec8647)))) (q (q (q (ReplayFast.packedGroup 6 0x342075c66f274e213478488550f9e152c22183810c0e029c40b92e5147e4d5416b8f3681a3166c06886e6814318641c0850701d6110c2a580a10cde4e9c4268f0902261bfc40b92e5147d044e52192e521a22942050c38101d6044c3028727014220a45348f8b14a1044e28386ff02261c9c0508829148a3e2c51f41138a0e1bfc52440eb8b8a141c30c80eb14ba298c0508a4119b6297a075d2e50b8a297452082db149d029e1c0838501d6029c10f84510a92044c4ee80b525d600dc73e885f0e761cd40bb9383035a06bc7b0812902d21a241f581b5832e0712089c0a7043e0e041c280eb1dea277a053c381070a27941c0838513be0e041c280eb0c32029c3018f610142033c0e989e125ca0e141c080a70c0e277405a86031ec203ac4b591730686121c9b340a787020e1407584450a923bcc16e8add101a029c7f386fd13c221343538f090a624e1c0bb896b22e606d446f857113ba121c05a938521ae044c0d740a7814e19bc19442dd8a923bbc39a93711e6d06d61c0838501d61524073896b22e618643908343036a4bac01b80bf05b90d0e2a48571102220343eb84e320ae27749758036818f031c3a643418db2446c52a937a846b08d418542498ce216d4124432d8ca2045483841898312295c1c083f083134b741a0860503120fc455885490abe4dec71c418986822ac430283f103120e9c939832c86834b740ca8605068221347288abf1cfa421c4e3434187e249cc5058fbf025e23ba196ca0b019e0cb44268fbf11de0e0c0978a56865b2afc2a48f091ca21ee45514299a04e2db41a641258fda04920ccc56f202a141c8888a4e824b0e142a680cf20b6215c39b88df019e3d1c28589fc81d704944f140a78cee19d44f34015867200548858a38802b0a6400a8a3d065a25cc0538339028e23bc78c82fd01d628d4423819881d7029c19c814711de03ac1a1432d814e0a645a4818b2216029c0a3823e81d716cc2e48685002a28f445e8a2c814f029c0758a30814f0a6400a8a3d014e28e4348866f06aa1f145a4806f26f628d4919860300c63ada053c0a7053103ae14c85491465029e8858b48802b1aa4516801514720d144778a330532074c51880e70532005451c8a33068a23bc0e98a31095a1bcc57a40159466005451886190e4e1a7433f8731014e0cb479985270165029e0508a35145a1c9c1a288ef053216cc2e686851096207c40280a6802b0d044b9820b068a23bc34e82990a921c9c48180a10cfe0e1c51a902b109e2154426885710b2206c4118f090e6e1ce440b80151e8e17a42838509169611ac36e83510d0a16cc1e3869b0b3a49ec1c280eb0f210d1625587ed06710d061a085c514610d0614c938711de128c5168a330a923cdc400885703a628e4050902b1469074e2a484a31e6e1ff43f481d321661ea47af433985320e144ee432d8dc611dc36e432594d61212173c32503760e0453341bb8376045c50a42938cfa175c40541bb870a0c92081d10b26f50396081827105be039414981bb098a03d407e84750db203ec0998341086a0e141bf833d0531039608182df033e0854072855c8377040c13882df0db2131407d80f501fa114c1df81ba8527067c8e54271820603f410a80fb1772044a0e0cd331a1e07046544103852605a4081852919f604cc1b481a523f6499c8f1827126f640049518b631c520bb462e427182d2040c8fd8293026633ec1b49267033e303432e91e9001a156c2ea410382061c9c08186d9061614940d2829305ce2d8c13882e106890b9e0d290710526067c25f81330a4a040c17386d9065a14fc1bc8063043d0cb66d983bf1ba50b9e0b48196820705a426381a5065a0c2c29282e70d46040a196c169052606942638133065a04b42ad432d8a4a1a7438e8103263d0a4e099832d0526478c0ea81df03c604340b481a5098a065c21b842d1be614949bd8fcb08b641bc85f8b4906050cb61d691e28527478c1d691e302d206940ea81df098a12fc19c85f10bea17cc99c861701362024207829307aa4dec36086d90c460cb219cc169098a069419c9267086e46548de80bd0bf6113422486370d821b64196c08706590ce6149937b017a18e2173cb6d067109f6351827c85270a4c7f441b7a4920aac53d90fb0c6e10e4173410f826641ac0878663036e02ac3138097812e06ba0b9c43b02e60072115c1491a1900a60838a372565000637a822b0001009601280290bdd11de09686d92221097673c825c84af39e412b446d9cf22d6a076ce7901d9022e73c808a81df39e4077421f9cf2087a073ce7901cd11a673c865888cf39e47b744659cf23d3222cce7917d9114673c9302889f39e4725444b9cf2391a095ce79025510d673c89f4886739e44c240cd9cf20332217ce79265910ae73c906c884b39e47cc44239cf2222220ece79114d106e73c8932882b39e449844139cf222a2206ce791399102e73c89a6881339e44e444079cf2292a201ce791549100673c898c87f739e450343f99cf2259a1fbce79155d0fc673c8abc87df39e454043e79cf22b021f2ce7914b10f8e73c89ec87c339e456543df9cf226521eece7914c90f6e73c8ab287b339e456443d39cf228621e8ce7915a50f3e73c8ad6879b39e44cf43cb9cf226021e4ce7913350f1673c8ade875739e44ec43a59cf22b8a1cfce79152d) (ReplayFast.packedGroup 6 0x4406e8bab042e06cc020827100e901060b88011042e07545d580dd001213441ad811d06662cf40b984370a0a198431a85f30216030a008c215001203ec34684d106be0cac199832f20aa446c460839906ca17c42fe81e680130114004801101f6002a008c0dd008a3a6c268832f00821ac40268437085a41bc6d18e3d0022387a020c171042e2eac06e80451e520102022c6d90682478c1d6937a80130b8c268800901ea458c36986c706560cbc10a804510063e44034404581ce4c7c85483b10de61c6c33d855c80130b8c268817101ba2eac10b81b3008a09c41978cc71952343c6d1814d0011011606e8bab02e2085c28e8041836605c4671836909ae09ec15581a5198e343c6c68317140500ce077837f067100c600383cc805f09ec738400f801e0f0c007800b002e4124020802f041600c46d785671a8500c636c8ce326f609742ac8032805f0a64228401985060d040b9400f9a7e3584020808f0dae357c13686d91ab211dc61680e3005e003c5bf8b6d0556011466a804302a6052c04180811a2a31a400c8031069a2fa46ae4031801e0c3c18e80311961011602086cd08ee1b6436b835f00820aac5b68d3f1abe09b4616802f001e2dfc1a683351a72169402280531962069c13b8ea102960204634405382ca0cd469c8c2d09820bec0d680530366079410c824318d1023e0d88313008101de12285a880c320dc1884033a5ba1bcc41b8060800f00cc00392dd0c3204cc03b4061811e0f2a019c31125ba0dfc1e5400780c2001c30c820e800f001c8888458800f017403e80a113220b3c2458441095a186400380330e4e149c29280b30b66173416a83c880670174167807d09161bcc09d82df20aa05fc40486a915ea0c441a993450e2a30446e882ed0855001e02e807d13220b3c24584ad084648fc29e8f1d02760b7c82a817f23aa20247cf8d6d000e3844111803302b632fc1fa835706a630ca050c3cb0aa604c4047c37f062101f600b840080cf18448964061832a0e8401f4017802e023c030838500fa019c08b843480cf0e14030808f00ce005c053807d0142033c4f989fb0cde1a4472d8e5c81871a3441d832f044901f60308117014e005c04783850186019c1c280cf0cde3ef44268e51011e018403e81bb0d224c147ed89a280fb019c1c280cf0cde3ef44268f0900c239640bb8f2a802f019c030810300fa18641478f0b24ea4dec4be8f3f002d040e0978060818710d42a5854d141d019e0308ed50186018414780d100ce478c744821702c60cf43178e5903420aa4149868080cf030c08186cb0d821b64030828f01a2029c04786f71cb206440898667020a0874273824d00cd041636c855f020a06fa089c30500c10416179830a8207029c0608061011e029c2b086f7056a3992061c061014e030c081828f01a20c2c23180c082070bcc87d8bee81ef117c06040d185ea3d92061d1e1067a0bb414290b918d6396437281a10b9a09bc67940a7a5ba0182050c11700c1023e98b8061814e0184099868d095a2dc488882fd12fa051c4c7852880c302841c08a5d014e01bc52f8675011e04cc03080c31f7e005405a92eb036229040318f0710c21f8c7e78ccf26f6298c19086910231030e1c080a700de028452f808f0266018442a884d1036394473e80371f9e4dec91940a1814e018408180c3014201847a740c38702023c05080a7026615242278a51016a4bac34c84a3035e290c031817716f102861c080a700c2023c099868d0956414422f8b710a0e147c9bd819700160ed41df80c30df60282061cc19106d02862a48605089e3e8497589c0811f01841c08a7107020184053806f14f2028481588570e6e023a050c54d0a92005417380b51ec6090408288da811f0e0403080a700de29e433a8603026640ac42a881b0142005405a81b101863c3c810808f20d60fa402440c38406141c6f981710aea065c2439059263e4cf2050c38100c2029c0378a79205621543e78a4d0cea180c9aa83d7031a408204bcd8f1aed01ee37a897d00f501de379868d0d5225f447d80c280c3028430c80610de6029c1c08097002a442c068860514a219bc0998fa514ba4444256823f20aa05fc0c781b100ee2fca068c0a700c20e0404b8015221601942a680d112fe098452440eb826612bc25885ef0041034605380610702025c00a910b0cde416c42987e3026603444bb86950a161ae41a88cce81a3416c42b8737109a3c242a680a70702082c09284a11f120662050c0f7014d016602c87ec80c30e040308015012f186437980a700b21fb4053404f835e06c40eb804e80b302d402c8133012e0082030c0a70702028403080d10b8a290452e905b10aa1f3c2a686070d1a0b6c9aa8a4f07ae04cc37340d180c20e040688a5d26f21812068c0610702034405080a70d1a03ac2e28a6281d71a7439393790dba20a414a8a4e81a329249bc8a4080c302841c08619014e034407580610ab248fc524844300ca181c16e848b0c2a1f4c23e83f30b3501861c080a70142186406880eb0226062434e87271f3a07fc5298a3f05ea018453041138a960194303868d09c63e943e9867502262924522869d0e4e3e72089cfc30ffe1f3c221848b0c2a273c9aa847d0d0a0f5c1f98b75096e29d2075c6050e4e191a068c455014e1a341c080eb026601bc7dd8a510ab2)) (q (ReplayFast.packedGroup 6 0x960158024815b02b41d840b9861a0ff418340ad8c360bb42bf8f488153128c2a38f891d024052032c0650de620dc01ec2fd026600f49b1406580ca0dac228806500f6000405480170136082c1bf840b072a0fea054c00100ca01ec00b809b02f20dfc1fd80ad25d60a72032c07b002e02a4032805502f90196054805500c902ce41b829c815b151c1318b8480cb000410580a90de602b4059803700ca4bac00a40b38002082c1f78407055a02fc05983e3106e15741f2850b193e415416f930a8167000405f838f055a0c3c1a980b301721e048b180d318d102e617f8d488167000405f82ad0f3202cc94c90931a9d02ce3c09163261502b6354840707de186437980011e3e20cc2ae8037017e20dc1f1835301aa320c3c08c72815301ec91f82f10ab9026e1bf8308813304a4113409180421fb2045c6730ce208a203fc5d10b9e007203ec2ed215101ee03f812c80f34dec702406b82124dec0048dd502a2433409e80830ede30fc3b181a515ca32f2030cfa31e85016e0aa814d19a900c60188c6c80af0154393828f00ae016c15381a301ee016c02b819500aa1c9c36c80610abe06fa030c51d00a9016e1798055051e0344185805b00aa1b3402b872706b2030202dc6f700aa18bc88792c500b5015e14780d100aa47840cf8f9103423a248f1828505520a4c02b405d9b46381415c8ca880ab045c1479265002e01ac0308691051e3b040009017025e4c5c1828e6702ee3f6c42f8eef01c604bc035931700c20a3c76083051cce184c42f8eef0d2205dc1478e63070e00047ed805500f2017418187450805017642f8eef10c61f5c222913f00b901e6432878310c21f8c43187d705860c2419b83db0882394c05f832480ab184c42f8eef10c21f8c0bb828f1cc60e1c18286910dee135c76786af045a19b403c80552462022c20a841b04ce082c104820519d63e842df85f880ab05dc02a893e80f30fec11c835316f6427c2d9837b0c2e48a404c866a80c3005c035806110be3bbc72c8177262e0f840978a9f170a1812035c017074a0c7c097835300d64dec03c828f1bd605bc0914079802e0f3c097937b00d60a3c04b8d77024605940b5820b1af501ae98b812a80c30c1481a83871fb60a3c760857b025e0c1481a83872106399c0bb8fdb051e3b0400093151d9e41e40724055870e39fc26b844502ee0e1c7ed83050dee111c299864509524cbc431886110ca1f5c3f1878300aa0a741808ecf148e48c483480bf20ae08bc54f8205082e073c1a98fe5240101563088387088a05dc2998645265e218c3eb80b9170a21943c186af09ae3f6c18286f706d60184209841d08163b3c523825707562cec78184270b8201540598153039101861c3844502ee14cc322932f10ca1e0c43187d709421c1483480bf07e6073c09a913b0a090176000840911de415c2458b5880a7024478e819c80632b547a54007816a0a9c0e2828d0522435c0948227035e06c40c291168003005c018800102761a4402e800702063b5a003c053000e0f2c37b8061000204ec18788610fc600c41a98b7b0b66001c1e5830510c21f8c02986af000204ec0979315052e3b3c12f8fe50792185c91492e70cd5001e07e8053095600040038311028e09949bd8e9880bb017401840538062014c02ec61100f9014e018899100fa3ebc42f8eef10c21f8c3f4800102760174285805307be128c79b8b570f5210cc1f983c90d5a4d6c91480ad04bd014e0298177000e18a2029c99100a6217c777806b00f2264403d809b1bc20c4204dc99100a601e403d83cb10be1ecc43087e30062000409d82f9072e0fe45c084bc80f70f2402e80310796000409d824904be0dfc037831080f34c5c4c8805310be3bbc035c3df01ea44fa029c03113223ebc03e400180a60dac07786f50d46001c082831106be0bf457a807b20e60d2c25c8ea7046601ac000807907620b4416580a9013501de2568076820b014c07ec36b061e1162029c3cb0d46014c077c0ef01fa442c1b58458820700c41c3838d1cca0f2a07ec463079503d6222807c81df0f7c018899101de26d403e40ef886603bc1e5910b025d03be1ef8991094600c434c838d0e162184077910b062103be01889910d321bac17c82d31196097a002c005073503961d589cb13aa413c4de40e386fa10345c2830080e303f4038403b8d1a00ea06ec017089500be0b5802e818b070c63b40c383662f42059c15d0d55009e01380c4814f1abc73d40a1832a18a2047c67309461bb434a864b06361f9c2d9900f216501d62518695069e0d1c09a835109ba42d41664005a1260012034c4a31fb9014e1828730809f05f41c683ce809b005c14e83090a8e0f4a022c63508624dda01fc605151a0f842a38a9e8027066c01f40119c0a32a40e38d0e8013004407e8437009a004c008843700121cb4022937b0c4e4b8a022c011086e03f40b88127003a09ec0db4013a22e00460b880451e7e004c008863c808b004c022804f00221cba027c0130022013c794863c809f011410a851b023901160228ce301ca004c0088bf30c7a0a8402740458d8e004c0088f33042a0132020c467006e0e441a44013801205c436c937b0682186410b92e301ca338c396900105fa1aa472081dd03c20d3c7a48b5317e5004600c8013021a3a6c41b85f10c750026022800902e2) (ReplayFast.packedGroup 6 0xa8c0688235044d00ce351867f0a3a092a010c00d00420154006803d002e00cc02c937b1d32011a019c00d0c0a00cc75d817d009e27c41d4807880b300f437a803325fe011e41b8450807b00343028017008e00041c98f3d10be3bbc02c80a102fa0dfc01e83d280b300345ac83e70abe01e402c8445071501660008033271a0e740be4047801a005c30280331d76013c1d4908300f2218c2ad803307522d6430d818b057e49f41c5843f0bfe3acc1e8403b801a4dec6454033801a00649bd860500ae274c00b83cf02fa0df43488613211a218c43087a70fc604140378133199e28bc1a8909f19320f442d986ad0eb9009e03180b28033006400b805702f900661b580188043005c1e74019a2161142006c00d00320354302401980ca00640998025012218643798187011a06ba00cc00d0d620154228400d80ae019430c92e501aa003400c807b002e0fbc1ee83e5027a101a00fc54d0a8e0f7200cc065001e006430c83ad25e61aa4971800f002e0354006807b00ae0fbc1ee840707ca0f8c2858e5500d220f434287cb01ca42cc1f98f4125b24524317862d00e5006630c86f300b1003600b836b00f600cc06a8065001a06241f083f70226006423483c5139e003c424805f07560e2406780650c3239040d98133197245ec67781e903ba06aa00cc6190066044c97980650d521bcc128802701aa00341b580ce801b003403f8019004201ec01d840d027a003c9ad801f049d00ee399800c803f0034128811300fe142c00c80210d4a01ec37985770ce2011c01d87ed05fa2f6420684b1095e0d7409e8075001e09540fb9329003d011e006801900fe1ccc28586a50c3201ec206808f081500863998376803301fc00686a50066186403d8019066e0944054868d0fda04c425884af04722f64191867106ba095409780211dde3f0c00781f7015605d200cc28700fe01ec00686a500661bbc30a801924520fcc8038fcb008e003c09e912d064e099a023c6a5245202d408c4019801a174403285cf017601fc1bf85c90712142c03d86a500661864379811325e618b400c83090116111409e812f001e3bbc89f817701e1006630c811325e618b431785cf0d4a04cc3f68bd9095e006408e832324de37dc6f88cbb1b5e035c19a848f008e016c1728c3280ff0034352806500661864379811325e609441bf830d004f04cc3f684af17b20c8c1ae82550042009c96c85cf0c5e18b403f8b01017603240804027a00e4754266400d8066003428580fd00660034285840306ce1fb425086930af201ec28583db088a1bbc037821b0ce22f641a88fe5107e3bbc1b7864a801b00cc006802708060dec1bb81130c1e02a4065813900de08e2065c2fd0c324bcc354869500f60cdc41f883d1dde1f2c7e18f21001e04d41ba834f047208f47cd40a986d60372013c03300f6009c1ed83d902261f94133809b0c324bcc3f68375062a003c3ea8842804f00cc0068027015204f400786190d52044c97987ed06ea032c13a8487265203aa065c2fd02f619c403a8b5317c502a6034837f060d01a609e800f09461a543f287a917421f2c2d9883d1df2394c1144027806618641b3811325e61a4c054800f004e1fb407e402781fa1bcc01380ea801b0194006806908060d9c02f8693001e02a62458547030615b41a9880d061a3bbc3f684a11f8101a606f8695001a01941d7854f00be003c034813f015204d41fd82030fda00840c380cb03f1017e2a7805e81bf0034032854f027a003c02fc84900be048401080de827b122c164400d80ca0ebc30c807b07b60cdc1ec869507fa0a2c006843f1d661fac42284db1ca612843f68308827715342a383da826317245ba9007245104be28586950fce20fc85986b507e616cc9144031800200c48d681b8825b1314086c475021904962f886348247126c5c44119a00e38c424d8474822f12741d14113875a0192086c45b001d015e14780d100aa3b541828e6700ae033615e80cd04f9042e07383dc820b0f4c1bf817c82070b0485c8c6b050a33ca067c0cf06fe0fba07ec37f0619026604c820080c73b5403140f7828a1cc207ac4091f861032077cfc310860f62071c37f07f500ce9c38064802b11042218336801f00cc00b833f00ca00cc00b833f001e4e1c477400f802e00cc19f8065002e00cc19f800f074e0052007c01700660cfc03d82c309460e7c30c84d7060611140718727153e142c007828924461ea41fe827502c218345d0822f0fd61f9c24385690b661f5c77786390d12491c7e58485227e09e420883ed016e05dc05d92e1179a358a007c01700660cfc26b800f045e03962e492d9200e3f2a007c033002e0cfc352839f01c61c9c54f850b00f60b0c18184a30c321bcc2bb8671011e09fc14e87a705fa08dc1d6825100ea0c0411e8389050e185415d82e31bce25f405d801d015e003a071c01700664bc419f408f85f2023a06ac72725e20192059c393000100ce00b80b30066035418280e300020e4c1cf820b20f221943c18e6702ee072c05f830281c7038c76a801481c702cc1bf829c81670bf4187870522164dec08b8015071a038c26b897d016604cc8358be516860cc41188b6101860ec2071d10b022e005417e88ef073e2a7c1c6908310c21f8c037906b045e0d4433882cc81ab3f6c18040d388c60152015cea32661))) (q (q (ReplayFast.packedGroup 6 0x11747d993431c59007e006800f003204ac1c6801e80530034010801300224dec25584d7184202740a480a71a1e030c66384c50252131c7068aeb1c721184007802d08e50086006801326f6312c006937b0042004c71c8029034a006466780091c6a15947168115204100a6006803900430034009937b003214d4006802109ae4dec0088013005206cc00c802f09de45ec9eb8cc680530034009937b1af10086006937b004200a4617800d0032004c9bd8535011213ba014c00d00264dec014803b1895010e09481b48077003401cc01326f6068401c4029801a00a4009801103664dec1878c4b1a1e06945018cc68053004c00881b30076076c0ec81d100860c3c006937b189634cc7028ca9034a0214663836d0052055c0ac8ded001238d2021c00d002200ec0e8801326f6312c01cc0391c7100ee006801300224dec00c84ef0a6a059c01d4021804200ba01dc149238d00be0068203002600449bd801909de14d421b8d0f02922f32010c00d00264dec010802f0346312a017c00d0406004c9bd801909de14d404481b0804304d41018013002207ec006820300264dec00c802109de3bdc29a402184063c92009c00d0042004c00881b326f60064017803b0086156c022851b0a3e2f4c66285691982011c34682c5022a06c2023c00d002206cc5e9937b008e32dc6658f2722c6472414d8ecd093d011e0cb82ea808b0034021855b09ae00ec0178021002206cc9bd801917a22f7a021c02f002600440c581aa807700340178021002600440d9937b22f632ca017c013002200bc099800d26f635dc01d800d26f606b419d818b03de07b410f8f49004e358201dc1a3007300e402a8019016a00d6007804d06fe007a017c02f006a0114006801326f6006405a80af10120f049a240398072039a017c035007604cc25f8ce309d600ba01dc1331d3500be006802f02da4dec01d8127036d00ee092863d15ea3ca201ac00d008a00ec0108013002206cc9bd80190746030408a80f909ae011c0b5802f01d200d406d804f0462459201ac14f008601446978e091b1238dc084803504d210847e64051829e010c2b38d311c16362c71d83ff083e1a0c3b94047971a159c04b40458076004c0d6403da7ae04b201dc00d0042004c00881b326f6062c0f781ed0346156c7a984d7076e00ec61f8081029e027c3a6877102810086006801300224dec010803d03d201146708cad034630a46868081008d00f6006801326f6006401e8ce100a234342b485671a0e02246844051801a00849bd803d195a33440098ce11852020c686804781c200642b38d09177a13146808cf908c20bba01ec00d26f6004400981f303ea011c006814901810086006801126f600f40228021001a4dec00881f3002631cc00c81f5008e013e650856719490086006937b002200f4022801319c20084006937b002200f40098ce1008a334461480c7001a00f49bd801319c20044022917519a101160f481ed18b500f6006801300224dec01e81ef03d2338467a83bd00163434006937b0026338400c85690ace341c6848127077633b201ec00d016e046c009801126f6006401e8045008e296c1d14047801a07e40fe81670ab647ec8e38c0d057d011608d8013035100f6006811b002600449bd81f519c206a4010c00d19a2041c08d8df9003234342b485671a0e342408a80f9101210dc67c845521ce34045af84e909a9004e006801103ba07840f181b326f6004c2ad84d70042011401e8cf517a232f2022cc5b0186313201ec00d26f6084c0eb81dd09ae00f40d98045195a011c684800919da0ee428d81970015011e042815906da047a022c00d26f6075c0ee84d7007a06cc027403d99a2030c6574021801a004c2ad84d726f600440f081dd03ae078c10a821303660694010803d008a011c697800907663482023c00d034a4dec00c808506da013c6848d0d1852131402380d917ba04343ab91b3001610dc1708ce4809f02145a3810902861df2022cc6518b632847378b4700121df46418771018900f600684d726f600440d9804518ca316c737803c808b003426b801103664dec00c804f1a6230ac6688565010203645ee81531a5a002c315863100a23db490c91bf08aa011469340518ede0502027c4d7036602141b6803d045630a406c8bdd0016011c3ab91b300a233941568c5f04e6101413740479eda1d1c5c98180807b2d1c0a9877d0ee22cd2010c00d034a135c9bd80190076349467a8e03187e021408480211bfe1c5c9d54021801a06949bd8c3f09ae006403584e9098a151c5c98df505d237ba009c01103ba078c00880130266004493f8213042a084474840138026039a008c00d002200842b18147002201540734021804200448e581950326067c036815f01cd0086006801100024dec01085871d8600f40ca80ac807b472c0084021801a00449bd8021231201848f48195031e014a010c001058e3c5c0c78fc900c2014a008c021001a1584000937b009e00f4023801104b20a145dc82a6808f011c00692eb00aa0ec2027c00d26f61584610909323f2024c30d80950c01011e006937b0ac2308400782811c5a011c849918900c207aa023c00d26f600f4625845d1c7100f6006800126f602940d0816303810086006937b0ac2000428b801980320082012c61b00f9008e33f8023004a) (ReplayFast.packedGroup 5 0x82c0e6813504a608ec8618bf4803700647988863104621043f983f310ca1e0c02b8017004e00dc00d80010042082c3cf8135039a02fc203401b847a0064798886310461f5c05d802f05ee3d9c771801b07ca0ac416c8406805f19e479888610d2e00bc16982a5094200c41f2402b9e62218c2eb85e10c5e00ac1bf840b04522e0c00780b5044100ae1c685b300323cc44318823108208f43f988650f0617342ef86d50c5e188c01280b706fe00ac000820b207100ae9988025005607c41fd8f8d0171010602b803b802e03b2005c057004600ea001c00b000500b64c7826b005a051201fc0b50d1a04cc9488007024603ec1798049009604dc0879238804704cc7e78012803f04cc176828b0045005600a8337091618440778b7708f900761b183610cfe07dc994804108ee1b6401f801f008600741f4843d1ffe2122021d3291d5a021c0588bf119ae08b407d800b06e50106066863501621e92006c36306c21a8c36b86db017a010436b846f0bae173436d86a30cfe000c006826b048e002a006c6db0cfe120c051800d0011010633f81f7022e02c43d2821515a100fe33f8098801b003403b403d801a010201dc00d043d00e600680c08063003427d402f801a1092016c00d0ac500a6006937a804300341d8400b801a156a004c00d0abd000e0058001002611bc00c800309de14d4457800900623b0c03883310579002600980190042000e0058013000600245be8259222e3e52004c0130006006428e8d54800700a4005801308de00640018259226218f40888d548007004c35180f7001600a40098019005a0d8c0048b7d014a18f471c8f430b9a354c238800f000604ea016c05700261a8c00591e1005a186c15b402d801a1a8c1d88d3d053e173436f4029801a002c00986a30052015c07d828521722ed414f8103076100a600c853509de049c07f82bc8043147429a401f84aa2e92005c0130016006400f849d0199002e00980190016007e2778213042a02f413e400b802619fc00585df0a4a10c432984ca801700347458425001e06cc00980191292127c10a80ff01e614d428e80571c7204ac2a3854d0276007c19b935f183a002c6258ca90c22218c157845680270034010809d002600449bd8019005200b409181191c7200bc2778e2d0e5a2ea2017c00d26f6027409184550366006424e802f1c6a14d410980bb04b600e401d8c531a1e000c2be8043198d00ee7028ca919460acc02e8c5f001500e670f8e35083206cc0ed81d503be343c0018d331952054c1038b34805f00349bd809d036600f45e68c3a805b0034014801100263a2c010937b0032003c71c813b007e)) (q (ReplayFast.packedGroup 4 0x5c0068001072600941ed8b9110ca1cdc00c820b000a186c00180290cfe006c003c01d1016141c29385250ae606f49a44005804a0034004800100ae005c00580210022001c2068005066d00460008037000a101a003c0250016006400b8057001a00041c980030022003c004842f0e1a218c01488cb004219fc0bc8d231992004c00380b5217a18cc86b4011802e015c005800d00020e4c012801900220dc400c800b004a005c02b800d00020e4c008837f00460c22006c025000600a400d800d003e00e4838832d1401007e02b8017007a00340118025001600640018029003610bc386886310be1f5c777801f001e004407e84290029007e33f801d1015003600180290a4a149c2838023004a006c006865125d63bdc1d48f48801b000c014867f001a00940058019002e015c01e842f0e1a219439b800f006a004472f80e280271794400803f00de007c00780f5002210a45c1821a80230f7421483e4801b065c003400380220064001800d002500460088025805a004a008c01924fe0044006c72f001a3e4a00dc00b2216173402b801700360c1c1bf8684803700642e685b30c4618bc36a85d70d7e177c0208057002e1b5c2f0862d1e62218c43288230f06210411e802b07c6083400d9331004a0ea40004025a6620e1c01280b70366) (q (ReplayFast.packedGroup 3 0x1c00080050292000c014801b0d4214745c38edb003a0fcc007806701b90036073803a8013006400b80e70016002400b8007000200140018029006600f2004c0030052006c0038001000a05241ee85e50fb21a8420383190a3a2e1c76d8445003a0fcc232847c800f005c003800901ce026a004c10b000f005c00c800b0726179439b8801000600a4295801b000a2e1c00e800f0a8e2e9c46f8406800b002c00180290032009400d867f002e015c00680010726001430d80090bca1cdc105802308da10a4003800e8013009400c801700160034000839307b62e4443187d7000600a442f8eef0012005400740098016) (ReplayFast.packedGroup 0 0x140698023001600241c68019001600342f287d901ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30020 : (runProg 6 (evenMask 217) (s30020,get4 s30020 0) p30020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h47 h64 h78 h86 h91 h96 h103 h106 h110 h112 h120
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30020 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z757,(R Z5367 u103 103),Z757,Z757⟩,⟨Z1788,(R Z6652 u64 64),Z1788,Z1788⟩,⟨(R (R u117 Z2752 117) u118 118),(R (R Z7791 u47 47) u110 110),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4096 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1015 68),Z5584,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2001 u47 47),(R Z6989 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2976 121)⟩,⟨⟨Z384,Z4504,Z384,Z384⟩,⟨(R u121 Z1270 121),(R Z6014 u110 110),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,(R Z7277 u64 64),Z2239,Z2239⟩,(R (R Z3206 u94 94) u118 118)⟩,⟨⟨(R Z622 u14 14),Z4977,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z6318,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7538 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z5409,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1834 4),(R (R Z6708 u47 47) u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2847 117),(R Z7832 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4236,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u86 Z1114 86),Z5707,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2083,(R Z7030 u64 64),Z2083,Z2083⟩,(R u121 Z3028 121)⟩,⟨⟨(R Z464 u42 42),Z4604,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1336 u94 94),(R Z6090 u47 47),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2276,(R Z7352 u64 64),Z2276,Z2276⟩,Z3263⟩,⟨⟨(R u78 Z680 78),Z5194,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1592 91),Z6394,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2647,(R (R Z7629 u64 64) u110 110),Z2647,Z2647⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3860,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z930,(R Z5534 u103 103),Z930,Z930⟩,⟨(R u53 Z1874 53),(R Z6862 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2917 57)⟩,⟨⟨Z302,Z4303,Z302,Z302⟩,⟨Z1160,(R Z5821 u112 112),Z1160,Z1160⟩,⟨(R u106 Z2171 106),(R Z7162 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3084⟩,⟨⟨(R Z518 u27 27),(R Z4668 u112 112),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1386 91),(R Z6166 u64 64),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2345 u110 110),Z7428,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3353⟩,⟨⟨Z716,(R (R Z5261 u103 103) u112 112),Z716,Z716⟩,⟨(R u32 (R u30 Z1618 30) 32),Z6470,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2681,(R Z7675 u47 47),Z2681,Z2681⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3883,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z978 4),Z5561,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1942,Z6925,Z1942,Z1942⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z345 4),Z4404,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1181,Z5868,Z1181,Z1181⟩,⟨(R Z2215 u47 47),(R Z7201 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3101⟩,⟨⟨(R u68 Z574 68),Z4730,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1429 91),(R Z6232 u64 64),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z7460 u64 64),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,Z3412⟩,⟨⟨Z740,Z5331,Z740,Z740⟩,⟨(R Z1736 u42 42),(R Z6590 u47 47),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2710 120),(R Z7719 u110 110),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z766 32),(R Z5383 u112 112),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R Z1813 u103 103),Z6666,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2806,(R Z7811 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z202 65),Z4115,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1044 u22 22),(R Z5661 u103 103),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2031,(R Z7006 u47 47),Z2031,Z2031⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u1 Z398 1),Z4512,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6030,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2247,(R Z7286 u64 64),Z2247,Z2247⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z628 78),Z5000,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1555 32),(R Z6334 u110 110),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2582,(R Z7560 u64 64),Z2582,Z2582⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u22 22),Z5416,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1848 68),(R Z6763 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2894 120),(R (R Z7839 u64 64) u110 110),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4247,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R Z5736 u103 103) u112 112),(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R u57 Z2102 57),(R (R Z7035 u47 47) u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4626,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1340 u94 94),Z6102,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2293 u112 112),(R Z7379 u110 110),(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R u120 Z3301 120)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5223,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u91 Z1596 91),Z6414,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2660,(R Z7640 u47 47),Z2660,Z2660⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3866,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z942 u27 27),(R Z5539 u103 103),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1903 117),(R (R Z6880 u64 64) u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2928 57)⟩,⟨⟨Z309,Z4312,Z309,Z309⟩,⟨Z1165,Z5830,Z1165,Z1165⟩,⟨(R u106 Z2182 106),Z7173,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3089⟩,⟨⟨(R u91 Z538 91),Z4683,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1390 91),Z6178,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2351,Z7435,Z2351,Z2351⟩,Z3372⟩,⟨⟨(R Z728 u47 47),Z5283,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1659,(R Z6490 u64 64),Z1659,Z1659⟩,⟨(R u120 Z2693 120),(R (R Z7682 u47 47) u110 110),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3910,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z986 4),(R Z5566 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1951,Z6937,Z1951,Z1951⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z352 4),Z4416,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1205 u22 22) u56 56),Z5962,(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2220,(R Z7237 u64 64),Z2220,Z2220⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z583 68),Z4936,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1446 u96 96),Z6262,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2469,(R Z7473 u64 64),Z2469,Z2469⟩,Z3418⟩,⟨⟨Z744,Z5335,Z744,Z744⟩,⟨(R u106 Z1749 106),Z6606,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2728 53),(R (R Z7727 u47 47) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3761,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z780 u14 14),Z5394,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1817 u103 103),(R Z6688 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2820 53),(R Z7820 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4192,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5686,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2039,Z7016,Z2039,Z2039⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z427 65),(R Z4532 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1299 30),Z6050,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2261,(R Z7292 u64 64),Z2261,Z2261⟩,Z3243⟩,⟨⟨(R u78 Z633 78),Z5027,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1562 32),(R Z6348 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2610,(R Z7577 u64 64),Z2610,Z2610⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3808,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z897 86),Z5524,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1857 68),Z6821,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2904 120),(R (R Z7843 u47 47) u110 110),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u78 Z269 78),Z4260,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1135,Z5793,Z1135,Z1135⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7073,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3052⟩,⟨⟨(R u106 Z482 106),Z4641,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1373 91),Z6122,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2319 u47 47),(R (R Z7394 u64 64) u110 110),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3323⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z5228 u112 112),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R Z1603 u96 96),(R Z6434 u110 110),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2665,(R Z7656 u110 110),Z2665,Z2665⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3875,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u91 Z952 91),(R Z5552 u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1917 117),Z6902,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z330 u103 103),Z4385,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1172,(R Z5841 u112 112),Z1172,Z1172⟩,⟨(R u106 Z2186 106),(R Z7187 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3093⟩,⟨⟨(R u4 Z554 4),Z4692,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z6202,Z1394,Z1394⟩,⟨(R (R Z2373 u14 14) u42 42),(R Z7443 u64 64),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,Z3378⟩,⟨⟨Z732,(R Z5296 u112 112),Z732,Z732⟩,⟨(R u65 Z1700 65),Z6506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2699 120),Z7699,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3954,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z999 68),(R Z5571 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6944,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z366 68),Z4482,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u120 Z1218 120),Z5978,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2224,(R Z7261 u110 110),Z2224,Z2224⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z590 68),Z4950,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1473,(R Z6282 u47 47),Z1473,Z1473⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7480 u47 47),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3425⟩,⟨⟨Z748,Z5354,Z748,Z748⟩,⟨Z1761,Z6622,Z1761,Z1761⟩,⟨(R u117 Z2743 117),Z7777,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R Z5401 u112 112),Z811,Z811⟩,⟨(R u4 Z1827 4),(R (R Z6700 u64 64) u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7827 u47 47) u110 110),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4212 u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1067 117),(R Z5692 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2056 u56 56),(R Z7023 u110 110),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 Z3011 57)⟩,⟨⟨Z436,(R Z4552 u103 103),Z436,Z436⟩,⟨Z1312,Z6074,Z1312,Z1312⟩,⟨(R Z2268 u42 42),(R Z7304 u47 47),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3257⟩,⟨⟨Z639,Z5045,Z639,Z639⟩,⟨Z1569,Z6370,Z1569,Z1569⟩,⟨Z2633,(R Z7617 u64 64),Z2633,Z2633⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3837,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z908 86),Z5529,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1863 68),Z6831,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 (R Z2908 u118 118) 120),(R (R (R Z7850 u47 47) u64 64) u110 110),(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨Z290,(R Z4288 u112 112),Z290,Z290⟩,⟨Z1146,Z5805,Z1146,Z1146⟩,⟨(R u121 Z2126 121),Z7138,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3075 u64 64)⟩,⟨⟨Z506,(R Z4652 u112 112),Z506,Z506⟩,⟨(R u91 Z1379 91),Z6146,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2336,Z7414,Z2336,Z2336⟩,Z3339⟩,⟨⟨Z708,Z5233,Z708,Z708⟩,⟨(R u32 Z1611 32),(R Z6448 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2670,(R Z7663 u110 110),Z2670,Z2670⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3879,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z966,Z5557,Z966,Z966⟩,⟨Z1935,(R Z6914 u47 47),Z1935,Z1935⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z335 4),(R Z4396 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1177,Z5855,Z1177,Z1177⟩,⟨Z2198,Z7196,Z2198,Z2198⟩,Z3097⟩,⟨⟨(R u4 Z561 4),Z4708,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1418 u27 27),(R Z6222 u47 47),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2446,Z7456,Z2446,Z2446⟩,Z3385⟩,⟨⟨Z736,Z5310,Z736,Z736⟩,⟨Z1715,(R Z6530 u64 64),Z1715,Z1715⟩,⟨(R u120 Z2704 120),(R Z7708 u110 110),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4076,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1008 68),Z5576,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1984,(R Z6968 u47 47),Z1984,Z1984⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z373 68),Z4490,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),Z5998,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,(R Z7271 u64 64),Z2235,Z2235⟩,Z3158⟩,⟨⟨Z615,Z4971,Z615,Z615⟩,⟨(R Z1497 u94 94),Z6302,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7487 u47 47) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3441⟩,⟨⟨Z752,Z5361,Z752,Z752⟩,⟨Z1777,(R Z6638 u110 110),Z1777,Z1777⟩,⟨(R u117 Z2748 117),(R Z7783 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z758,(R Z5368 u103 103),Z758,Z758⟩,⟨Z1789,(R Z6658 u110 110),Z1789,Z1789⟩,⟨(R u53 Z2758 53),(R (R Z7793 u64 64) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4100,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1016 68),Z5585,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2002 u47 47),(R Z6991 u64 64),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u121 Z2977 121)⟩,⟨⟨Z387,Z4506,Z387,Z387⟩,⟨(R u121 Z1271 121),(R Z6018 u47 47),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2240,(R Z7279 u110 110),Z2240,Z2240⟩,(R (R (R Z3209 u94 94) u110 110) u118 118)⟩,⟨⟨(R Z623 u14 14),Z4978,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u30 Z1507 30),Z6322,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2560,(R Z7551 u64 64),Z2560,Z2560⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z5410,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1836 4),(R Z6710 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2890 120),(R Z7834 u47 47),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4243,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R (R (R u86 Z1124 86) u94 94) u118 118),(R Z5722 u103 103),(R (R (R u86 Z1124 86) u94 94) u118 118),(R (R (R u86 Z1124 86) u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R (R Z7031 u47 47) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4616,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1337 u94 94),Z6094,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2278,(R Z7367 u47 47),Z2278,Z2278⟩,Z3291⟩,⟨⟨(R u78 Z683 78),Z5200,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1593,(R Z6398 u64 64),Z1593,Z1593⟩,⟨Z2649,(R (R Z7631 u47 47) u64 64),Z2649,Z2649⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3861,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z938 u27 27),(R (R Z5535 u103 103) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1879 53),(R Z6868 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2920 57)⟩,⟨⟨Z303,Z4304,Z303,Z303⟩,⟨Z1161,(R Z5822 u112 112),Z1161,Z1161⟩,⟨(R u106 Z2176 106),(R Z7166 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3085⟩,⟨⟨(R Z519 u27 27),(R Z4672 u112 112),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1387 91),(R Z6168 u64 64),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2346 u110 110),(R Z7430 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3355⟩,⟨⟨Z717,(R Z5263 u103 103),Z717,Z717⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z6478 u110 110),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R Z2689 u56 56),(R Z7677 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3884,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z980 4),Z5563,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1944,(R Z6929 u47 47),Z1944,Z1944⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z346 4),Z4412,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,Z5872,Z1182,Z1182⟩,⟨Z2216,(R Z7224 u47 47),Z2216,Z2216⟩,Z3102⟩,⟨⟨(R u68 Z577 68),Z4732,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1430 91),Z6234,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2452 u103 103) u112 112),Z7469,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,Z3413⟩,⟨⟨Z741,Z5332,Z741,Z741⟩,⟨(R Z1737 u42 42),Z6594,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2716,(R Z7720 u47 47),Z2716,Z2716⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z768 32),Z5387,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R Z1814 u103 103),(R Z6670 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2817 53),(R (R Z7814 u64 64) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4116,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5678,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2032,(R Z7008 u64 64),Z2032,Z2032⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z415 65),(R Z4520 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z6034,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,(R (R Z7287 u47 47) u110 110),Z2248,Z2248⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u78 Z629 78),(R Z5007 u103 103),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1556 32),(R Z6338 u47 47),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2602,(R (R Z7563 u64 64) u110 110),Z2602,Z2602⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u22 22),Z5417,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1851 68),(R Z6778 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2895 120),(R Z7840 u47 47),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u78 Z263 78),Z4248,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R (R u86 Z1128 86) u94 94) u118 118),(R Z5741 u103 103),(R (R (R u86 Z1128 86) u94 94) u118 118),(R (R (R u86 Z1128 86) u94 94) u118 118)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7036 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u106 Z476 106),Z4628,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1368 91),Z6110,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2295,(R Z7385 u47 47),Z2295,Z2295⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z5224 u103 103),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u91 Z1597 91),Z6418,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2661,(R Z7642 u64 64),Z2661,Z2661⟩,Z3557⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3868,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z943 u27 27),(R Z5540 u103 103),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 Z1905 117),(R (R Z6882 u47 47) u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2929 57)⟩,⟨⟨Z321,Z4374,Z321,Z321⟩,⟨Z1166,Z5835,Z1166,Z1166⟩,⟨(R (R u106 Z2183 106) u110 110),Z7179,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3090⟩,⟨⟨Z541,Z4686,Z541,Z541⟩,⟨(R u91 Z1391 91),Z6182,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2356,Z7438,Z2356,Z2356⟩,Z3373⟩,⟨⟨(R Z729 u47 47),Z5289,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u1 Z1663 1),(R Z6492 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2694,(R (R Z7684 u64 64) u110 110),Z2694,Z2694⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3926,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z987 4),(R Z5567 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1963,Z6939,Z1963,Z1963⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z353 4),Z4420,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u86 Z1211 86),Z5966,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2221,(R Z7245 u47 47),Z2221,Z2221⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z586 68),Z4938,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,Z6266,Z1447,Z1447⟩,⟨Z2472,(R Z7475 u110 110),Z2472,Z2472⟩,Z3420⟩,⟨⟨Z745,Z5337,Z745,Z745⟩,⟨Z1750,Z6610,Z1750,Z1750⟩,⟨(R u53 Z2729 53),(R (R Z7729 u64 64) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z785 78),Z5395,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1818,(R (R Z6690 u47 47) u110 110),Z1818,Z1818⟩,⟨(R u53 Z2821 53),(R Z7822 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4197,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1062 117),(R Z5687 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2052,(R Z7018 u110 110),Z2052,Z2052⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z428 65),(R Z4536 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1300 30),Z6054,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2264 u42 42),Z7294,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3244⟩,⟨⟨(R u78 Z634 78),(R Z5029 u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1563 32),Z6350,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2611 u118 118),(R Z7587 u64 64),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z899,(R Z5525 u112 112),Z899,Z899⟩,⟨(R u68 Z1859 68),Z6823,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2905 120),(R (R Z7845 u64 64) u110 110),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u86 Z270 86),Z4268,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1137,Z5794,Z1137,Z1137⟩,⟨(R u121 Z2121 121),(R Z7081 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3072⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4643,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1374 91),Z6126,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2321 u47 47),(R (R Z7396 u47 47) u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3325⟩,⟨⟨Z705,Z5229,Z705,Z705⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z6438 u47 47),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2666,(R Z7657 u47 47),Z2666,Z2666⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3876,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u91 Z954 91),Z5553,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1919 u103 103),Z6908,(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z332 u103 103),Z4387,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1174,(R Z5845 u112 112),Z1174,Z1174⟩,⟨(R (R u106 Z2187 106) u110 110),Z7189,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3094⟩,⟨⟨(R u4 Z555 4),Z4700,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1407 32),Z6206,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2439,Z7453,Z2439,Z2439⟩,Z3380⟩,⟨⟨Z733,(R Z5297 u112 112),Z733,Z733⟩,⟨(R u65 Z1703 65),Z6510,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2700,(R Z7702 u47 47),Z2700,Z2700⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4056,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1002 68),Z5572,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6945 u64 64),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z367 68),Z4484,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u120 (R u86 Z1221 86) 120),Z5982,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,⟨Z2228,(R Z7262 u47 47),Z2228,Z2228⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z592 68),Z4967,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1485,Z6286,Z1485,Z1485⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7482 u64 64),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3427⟩,⟨⟨Z749,Z5355,Z749,Z749⟩,⟨Z1765,(R Z6626 u64 64),Z1765,Z1765⟩,⟨(R u117 Z2744 117),(R Z7778 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3780,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z5403,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),(R Z6702 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7829 u64 64) u110 110),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z225,Z4220,Z225,Z225⟩,⟨(R u117 Z1069 117),Z5696,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u120 Z2068 120),(R Z7024 u47 47),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z3013 57)⟩,⟨⟨Z440,Z4592,Z440,Z440⟩,⟨Z1316,Z6077,Z1316,Z1316⟩,⟨(R u106 Z2270 106),Z7305,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3258⟩,⟨⟨Z641,Z5049,Z641,Z641⟩,⟨Z1573,Z6374,Z1573,Z1573⟩,⟨Z2634,(R Z7620 u47 47),Z2634,Z2634⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3854,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z914,Z5530,Z914,Z914⟩,⟨(R u68 Z1864 68),Z6833,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R Z2909 u118 118) 120),(R (R Z7851 u64 64) u110 110),(R u120 (R Z2909 u118 118) 120),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨Z291,Z4291,Z291,Z291⟩,⟨Z1151,Z5809,Z1151,Z1151⟩,⟨(R u121 Z2128 121),Z7140,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z514 u27 27),(R Z4656 u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1381 91),(R Z6154 u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2339,(R Z7420 u47 47),Z2339,Z2339⟩,Z3341⟩,⟨⟨Z710,Z5234,Z710,Z710⟩,⟨(R u32 Z1612 32),Z6450,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2674,(R Z7666 u64 64),Z2674,Z2674⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3880,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z970,Z5558,Z970,Z970⟩,⟨Z1937,(R Z6916 u64 64),Z1937,Z1937⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z339 4),Z4398,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1178,Z5856,Z1178,Z1178⟩,⟨(R Z2210 u47 47),(R Z7198 u110 110),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3098⟩,⟨⟨(R u4 Z563 4),Z4724,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1422 91),(R Z6224 u47 47),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z7457 u110 110),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3386⟩,⟨⟨Z737,Z5312,Z737,Z737⟩,⟨Z1724,(R Z6532 u64 64),Z1724,Z1724⟩,⟨Z2706,Z7713,Z2706,Z2706⟩,Z3688⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4080 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1010 68),Z5578,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1990,(R Z6970 u64 64),Z1990,Z1990⟩,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z377 68),Z4492,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1256 u27 27),Z6002,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2236,Z7272,Z2236,Z2236⟩,(R u30 Z3177 30)⟩,⟨⟨Z619,(R Z4972 u112 112),Z619,Z619⟩,⟨(R Z1498 u94 94),Z6306,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7488 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3443⟩,⟨⟨Z753,Z5362,Z753,Z753⟩,⟨Z1779,(R Z6642 u47 47),Z1779,Z1779⟩,⟨(R u117 Z2749 117),(R Z7784 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3743,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u32 Z764 32),(R Z5370 u103 103),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1799,(R Z6662 u47 47),Z1799,Z1799⟩,⟨(R u53 Z2759 53),(R (R Z7795 u47 47) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4104,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1023,Z5586,Z1023,Z1023⟩,⟨(R Z2003 u47 47),Z7003,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u1 Z389 1),Z4508,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6022,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2241,(R Z7280 u47 47),Z2241,Z2241⟩,Z3211⟩,⟨⟨(R u78 Z626 78),Z4994,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z6326,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2576,(R Z7554 u47 47),Z2576,Z2576⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,Z5411,Z859,Z859⟩,⟨(R u4 Z1837 4),(R Z6712 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2891 120),(R Z7836 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4244,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R (R u86 Z1125 86) u118 118),(R Z5723 u103 103),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R u57 Z2099 57),(R (R Z7033 u64 64) u110 110),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u106 Z470 106),Z4620,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1338,(R Z6098 u64 64),Z1338,Z1338⟩,⟨(R u106 Z2282 106),(R Z7369 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u78 Z689 78),Z5205,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1594,(R Z6400 u64 64),Z1594,Z1594⟩,⟨Z2658,Z7634,Z2658,Z2658⟩,Z3521⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3862,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z940,(R Z5536 u103 103),Z940,Z940⟩,⟨(R u53 Z1885 53),(R Z6871 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2921 57)⟩,⟨⟨Z304,Z4306,Z304,Z304⟩,⟨Z1163,Z5823,Z1163,Z1163⟩,⟨(R u106 Z2177 106),(R (R Z7169 u64 64) u110 110),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3086⟩,⟨⟨(R u91 Z531 91),Z4674,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1388 91),Z6170,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2347,(R Z7431 u47 47),Z2347,Z2347⟩,Z3357⟩,⟨⟨Z719,(R Z5266 u103 103),Z719,Z719⟩,⟨(R u32 Z1623 32),(R Z6482 u47 47),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2691 u56 56),(R Z7679 u47 47),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3885,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z982 4),Z5564,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1945,(R Z6931 u64 64),Z1945,Z1945⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z347 4),Z4414,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1187 32),Z5954,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2217,(R Z7226 u64 64),Z2217,Z2217⟩,Z3103⟩,⟨⟨(R u68 Z580 68),Z4923,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1435,Z6246,Z1435,Z1435⟩,⟨Z2465,(R Z7470 u110 110),Z2465,Z2465⟩,Z3415⟩,⟨⟨Z742,(R Z5333 u112 112),Z742,Z742⟩,⟨(R u106 Z1743 106),(R Z6600 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2721 53),(R Z7722 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u32 Z777 32),Z5388,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1815,(R Z6672 u64 64),Z1815,Z1815⟩,⟨(R u53 Z2818 53),(R (R Z7816 u47 47) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4118,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5684,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2034,Z7010,Z2034,Z2034⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u65 Z418 65),(R Z4524 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z6042,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2249,(R (R Z7289 u64 64) u110 110),Z2249,Z2249⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u78 Z631 78),(R Z5010 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1557 32),Z6342,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2607 u118 118),(R (R Z7565 u47 47) u64 64),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z888,(R Z5521 u103 103),Z888,Z888⟩,⟨(R u68 Z1853 68),Z6784,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2902 120),(R (R Z7841 u47 47) u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u86 Z264 86),Z4252,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1129,(R Z5745 u103 103),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7052 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u78 Z478 78),Z4632,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1370 91),Z6114,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2316 u47 47),(R Z7387 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3317⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z5226,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u91 Z1598 91),Z6422,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2662,Z7654,Z2662,Z2662⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3873,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z945 91),(R Z5541 u103 103),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u117 Z1907 117),(R Z6900 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2930 121)⟩,⟨⟨Z328,Z4376,Z328,Z328⟩,⟨Z1167,Z5837,Z1167,Z1167⟩,⟨(R (R u106 Z2184 106) u110 110),Z7181,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,Z3091⟩,⟨⟨(R u4 Z548 4),Z4688,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1392 91),Z6190,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2362,(R Z7440 u110 110),Z2362,Z2362⟩,Z3375⟩,⟨⟨(R Z730 u47 47),Z5290,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u65 Z1689 65),Z6498,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2697 120),(R (R Z7686 u47 47) u64 64),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3930 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z989 4),(R Z5569 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6942 u110 110),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2946⟩,⟨⟨(R u68 Z361 68),(R Z4472 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 (R u86 Z1212 86) 120),Z5970,(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,⟨Z2222,(R Z7247 u64 64),Z2222,Z2222⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z587 68),(R Z4945 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u30 Z1450 30),Z6270,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z7476 u47 47),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3422⟩,⟨⟨Z746,Z5338,Z746,Z746⟩,⟨(R u106 Z1752 106),(R Z6614 u110 110),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2736 53),(R (R Z7731 u47 47) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z786 78),Z5396,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1822 4),(R Z6694 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2822 53),(R Z7824 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4199,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1064 117),(R Z5688 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2053 u56 56),(R Z7019 u47 47),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z430 65),(R Z4544 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1302,Z6058,Z1302,Z1302⟩,⟨(R Z2266 u42 42),Z7298,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3247⟩,⟨⟨(R u78 Z635 78),Z5034,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1567,Z6358,Z1567,Z1567⟩,⟨Z2613,(R Z7604 u64 64),Z2613,Z2613⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z901 86),Z5526,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1860 68),(R Z6825 u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R Z2906 u118 118) 120),(R (R Z7847 u47 47) u64 64),(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4272 u103 103),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1141,(R Z5797 u112 112),Z1141,Z1141⟩,⟨(R u121 Z2123 121),(R Z7117 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3073 u64 64)⟩,⟨⟨Z493,Z4644,Z493,Z493⟩,⟨(R u91 Z1375 91),Z6138,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2332,Z7402,Z2332,Z2332⟩,Z3331⟩,⟨⟨Z706,Z5230,Z706,Z706⟩,⟨(R u32 (R u30 Z1608 30) 32),Z6442,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2668,(R Z7659 u64 64),Z2668,Z2668⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3877,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u91 Z958 91),Z5554,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1924,Z6910,Z1924,Z1924⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z333 u103 103),Z4388,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1175,(R Z5850 u112 112),Z1175,Z1175⟩,⟨(R (R u106 Z2188 106) u110 110),Z7193,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3095⟩,⟨⟨(R u4 Z557 4),Z4701,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1409,Z6210,Z1409,Z1409⟩,⟨Z2440,Z7454,Z2440,Z2440⟩,Z3382⟩,⟨⟨Z734,Z5300,Z734,Z734⟩,⟨Z1706,(R Z6518 u110 110),Z1706,Z1706⟩,⟨Z2701,(R Z7704 u64 64),Z2701,Z2701⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4060,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1004 68),Z5574,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6958 u64 64),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z371 68),(R Z4486 u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u120 (R u86 Z1224 86) 120),Z5986,(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨Z2230,(R Z7264 u64 64),Z2230,Z2230⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z595,(R Z4968 u103 103),Z595,Z595⟩,⟨(R Z1495 u94 94),Z6294,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2480 u64 64),(R (R Z7483 u47 47) u110 110),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3428⟩,⟨⟨Z750,(R Z5356 u112 112),Z750,Z750⟩,⟨Z1770,(R Z6628 u64 64),Z1770,Z1770⟩,⟨(R u117 Z2745 117),(R Z7781 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z5406,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1831 4),(R (R Z6705 u47 47) u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2843 117),(R Z7830 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z228,Z4224,Z228,Z228⟩,⟨(R u86 Z1103 86),Z5700,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u120 Z2072 120),(R Z7026 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z3026 121)⟩,⟨⟨(R Z461 u14 14),(R Z4596 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1328,Z6078,Z1328,Z1328⟩,⟨(R u106 Z2271 106),(R Z7306 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3259⟩,⟨⟨Z651,Z5054,Z651,Z651⟩,⟨(R u91 Z1590 91),Z6378,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2635,(R Z7622 u64 64),Z2635,Z2635⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3858,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z917,Z5531,Z917,Z917⟩,⟨Z1865,(R Z6835 u110 110),Z1865,Z1865⟩,⟨(R u120 (R Z2911 u118 118) 120),(R (R Z7852 u47 47) u64 64),(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨Z295,Z4293,Z295,Z295⟩,⟨Z1157,Z5814,Z1157,Z1157⟩,⟨(R u106 Z2164 106),(R Z7144 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3078 u64 64)⟩,⟨⟨Z515,(R Z4662 u112 112),Z515,Z515⟩,⟨(R u91 Z1384 91),(R Z6158 u47 47),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2342 u110 110),Z7423,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3351⟩,⟨⟨Z711,Z5255,Z711,Z711⟩,⟨(R u32 Z1614 32),Z6462,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2675,(R Z7672 u64 64),Z2675,Z2675⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3881,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z973 4),(R Z5559 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1939,Z6917,Z1939,Z1939⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z340 4),Z4400,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1179,Z5862,Z1179,Z1179⟩,⟨(R Z2212 u47 47),(R Z7199 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3099⟩,⟨⟨(R u4 Z564 4),Z4727,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1423 91),Z6226,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z7458 u47 47),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,Z3388⟩,⟨⟨Z738,Z5328,Z738,Z738⟩,⟨(R Z1734 u42 42),Z6570,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2707,(R Z7715 u47 47),Z2707,Z2707⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4088,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1012 68),Z5579,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1998 u47 47),(R Z6981 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z378 68),Z4494,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6006,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2237,(R Z7274 u110 110),Z2237,Z2237⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z620 u14 14),Z4974,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1499,Z6314,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7500 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3445⟩,⟨⟨Z755,(R Z5364 u103 103),Z755,Z755⟩,⟨Z1782,Z6646,Z1782,Z1782⟩,⟨(R u117 Z2750 117),(R Z7786 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3745,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z765,(R Z5371 u103 103),Z765,Z765⟩,⟨Z1805,(R Z6664 u47 47),Z1805,Z1805⟩,⟨(R u53 Z2761 53),(R Z7807 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z187 1),Z4112,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u53 Z1038 53),(R Z5655 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2030,(R Z7005 u110 110),Z2030,Z2030⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z392 1),Z4510,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6028 u64 64),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2242,(R Z7282 u64 64),Z2242,Z2242⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u78 Z627 78),(R Z4995 u112 112),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1553,Z6330,Z1553,Z1553⟩,⟨Z2581,(R Z7556 u64 64),Z2581,Z2581⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,Z5415,Z864,Z864⟩,⟨(R u4 Z1838 4),(R Z6730 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2893 120),(R (R Z7837 u47 47) u110 110),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u86 Z257 86),Z4245,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R (R (R u86 Z1126 86) u94 94) u118 118),(R Z5730 u103 103),(R (R (R u86 Z1126 86) u94 94) u118 118),(R (R (R u86 Z1126 86) u94 94) u118 118)⟩,⟨(R u57 Z2100 57),(R Z7034 u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z472 78),(R Z4624 u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1339 u94 94),(R Z6100 u64 64),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u106 Z2284 106),(R Z7376 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u120 Z3295 120)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5206,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1595,Z6402,Z1595,Z1595⟩,⟨Z2659,Z7637,Z2659,Z2659⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3863,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z941 u27 27),(R Z5537 u103 103),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1888 53),(R Z6873 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z2922 57)⟩,⟨⟨Z307,Z4308,Z307,Z307⟩,⟨Z1164,Z5826,Z1164,Z1164⟩,⟨(R u106 Z2178 106),(R (R Z7171 u47 47) u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3088⟩,⟨⟨Z532,Z4676,Z532,Z532⟩,⟨(R u91 Z1389 91),Z6174,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2350,(R Z7433 u64 64),Z2350,Z2350⟩,Z3359⟩,⟨⟨Z722,Z5282,Z722,Z722⟩,⟨(R (R u32 Z1631 32) u64 64),Z6486,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2692 u56 56),(R Z7681 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3886,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z984 4),Z5565,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1948,Z6933,Z1948,Z1948⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z351 4),Z4415,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1190 32),Z5958,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2219,(R Z7235 u47 47),Z2219,Z2219⟩,Z3104⟩,⟨⟨(R u68 Z581 68),Z4935,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1436,Z6250,Z1436,Z1436⟩,⟨Z2467,(R Z7471 u47 47),Z2467,Z2467⟩,Z3417⟩,⟨⟨Z743,Z5334,Z743,Z743⟩,⟨(R u106 Z1746 106),Z6602,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2724 53),(R Z7726 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u32 Z778 32),(R Z5390 u112 112),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1816 u103 103),(R Z6674 u110 110),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2819 53),(R Z7819 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4120,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5685,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2035,(R Z7015 u64 64),Z2035,Z2035⟩,Z2999⟩,⟨⟨(R u65 Z424 65),(R (R Z4528 u103 103) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z6046,Z1288,Z1288⟩,⟨Z2259,(R (R Z7291 u47 47) u64 64),Z2259,Z2259⟩,(R Z3237 u47 47)⟩,⟨⟨(R u78 Z632 78),Z5026,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1561 32),(R Z6346 u64 64),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2608 u118 118),(R Z7566 u64 64),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3806,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z895 86),Z5523,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1854 68),(R Z6792 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2903 120),(R Z7842 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4258,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1132,(R Z5750 u103 103),Z1132,Z1132⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7067 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4640,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1372 91),Z6118,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2318 u47 47),(R Z7391 u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3319⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z5227,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1599,Z6426,Z1599,Z1599⟩,⟨Z2663,Z7655,Z2663,Z2663⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3874,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z948 91),Z5551,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1914 117),Z6901,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z329 u103 103),(R Z4380 u103 103),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1169,(R Z5838 u112 112),Z1169,Z1169⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z7185 u47 47),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3092⟩,⟨⟨(R u4 Z551 4),Z4690,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1393 91),Z6198,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2372 u14 14),(R Z7441 u47 47),(R Z2372 u14 14),(R Z2372 u14 14)⟩,Z3376⟩,⟨⟨(R Z731 u47 47),(R Z5293 u112 112),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u65 Z1698 65),Z6502,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2698 120),(R Z7687 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3950,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z990 4),(R Z5570 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1973 u118 118),(R Z6943 u47 47),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z365 68),Z4480,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u120 Z1215 120),Z5974,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2223,Z7258,Z2223,Z2223⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z589 68),Z4949,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u30 Z1453 30),(R Z6278 u110 110),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7478 u64 64),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3424⟩,⟨⟨Z747,Z5339,Z747,Z747⟩,⟨(R u106 Z1755 106),(R Z6618 u47 47),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2742 117),(R Z7775 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5400 u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1825 4),(R (R Z6698 u64 64) u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7826 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z218 65),Z4200,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1065 117),(R Z5691 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2055 u56 56),(R Z7021 u64 64),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z431 65),(R Z4548 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1305 30),Z6070,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2267,Z7300,Z2267,Z2267⟩,Z3256⟩,⟨⟨Z637,(R Z5040 u112 112),Z637,Z637⟩,⟨Z1568,Z6366,Z1568,Z1568⟩,⟨Z2623,(R Z7614 u110 110),Z2623,Z2623⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3835,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z903 86),Z5527,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1862 68),(R Z6828 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R Z2907 u118 118) 120),(R Z7848 u64 64),(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨Z281,Z4280,Z281,Z281⟩,⟨Z1143,(R Z5800 u112 112),Z1143,Z1143⟩,⟨(R u121 Z2125 121),(R Z7127 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3074 u64 64)⟩,⟨⟨Z500,Z4648,Z500,Z500⟩,⟨(R u91 Z1377 91),Z6142,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2334,(R Z7410 u64 64),Z2334,Z2334⟩,Z3337⟩,⟨⟨Z707,Z5232,Z707,Z707⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z6446 u64 64),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2669,Z7661,Z2669,Z2669⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3878,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u91 Z961 91),Z5556,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1933,(R Z6913 u110 110),Z1933,Z1933⟩,(R u121 Z2935 121)⟩,⟨⟨Z334,Z4392,Z334,Z334⟩,⟨Z1176,(R Z5852 u112 112),Z1176,Z1176⟩,⟨Z2189,Z7195,Z2189,Z2189⟩,Z3096⟩,⟨⟨(R u4 Z560 4),Z4704,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1412 32),(R Z6218 u110 110),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2443,Z7455,Z2443,Z2443⟩,Z3384⟩,⟨⟨Z735,Z5301,Z735,Z735⟩,⟨Z1712,Z6526,Z1712,Z1712⟩,⟨(R u120 Z2703 120),Z7706,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4068,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1006 68),Z5575,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1981,Z6965,Z1981,Z1981⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z372 68),(R Z4488 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1235,Z5994,Z1235,Z1235⟩,⟨Z2233,Z7266,Z2233,Z2233⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z599,Z4970,Z599,Z599⟩,⟨(R Z1496 u94 94),Z6298,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7485 u64 64) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3430⟩,⟨⟨Z751,Z5360,Z751,Z751⟩,⟨Z1771,Z6630,Z1771,Z1771⟩,⟨(R u117 Z2747 117),Z7782,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z5407,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1833 4),(R (R Z6706 u47 47) u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2845 117),(R (R Z7831 u47 47) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4228 u112 112),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1108 86),Z5705,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z7028 u47 47),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u121 Z3027 121)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4600,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1335 u94 94),(R Z6086 u110 110),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u106 Z2272 106),(R Z7342 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3260⟩,⟨⟨(R u78 Z679 78),Z5056,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1591 91),(R Z6386 u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2639,(R Z7626 u64 64),Z2639,Z2639⟩,Z3503⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨Z924,(R Z5533 u103 103),Z924,Z924⟩,⟨Z1871,(R Z6855 u64 64),Z1871,Z1871⟩,(R u57 Z2914 57)⟩,⟨⟨Z301,Z4296,Z301,Z301⟩,⟨Z1158,Z5815,Z1158,Z1158⟩,⟨(R u106 Z2166 106),(R Z7160 u47 47),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3083⟩,⟨⟨(R Z517 u27 27),(R Z4664 u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1385 91),Z6162,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2344 u110 110),Z7425,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3352⟩,⟨⟨Z713,Z5256,Z713,Z713⟩,⟨(R u32 (R u30 Z1617 30) 32),Z6466,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2680,(R Z7674 u110 110),Z2680,Z2680⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3882,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z976 4),Z5560,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1941,Z6923,Z1941,Z1941⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z341 4),Z4402,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1180,Z5866,Z1180,Z1180⟩,⟨(R Z2214 u47 47),Z7200,(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3100⟩,⟨⟨(R u4 Z566 4),Z4728,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1424 91),(R Z6230 u64 64),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2450 u112 112),Z7459,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3390⟩,⟨⟨Z739,(R Z5329 u103 103),Z739,Z739⟩,⟨Z1735,Z6578,Z1735,Z1735⟩,⟨(R u120 Z2709 120),(R Z7717 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3690⟩⟩,⟨⟨⟨Z175,Z4092,Z175,Z175⟩,⟨(R u68 Z1013 68),Z5580,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1999 u47 47),Z6983,(R Z1999 u47 47),(R Z1999 u47 47)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u68 Z379 68),Z4496,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),Z6010,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2238,(R Z7275 u47 47),Z2238,Z2238⟩,(R (R Z3205 u110 110) u118 118)⟩,⟨⟨(R Z621 u14 14),Z4976,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z6316,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7511 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3446⟩,⟨⟨Z756,(R Z5365 u103 103),Z756,Z756⟩,⟨Z1787,(R Z6650 u64 64),Z1787,Z1787⟩,⟨(R u117 Z2751 117),(R Z7790 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30020 ok30020)
