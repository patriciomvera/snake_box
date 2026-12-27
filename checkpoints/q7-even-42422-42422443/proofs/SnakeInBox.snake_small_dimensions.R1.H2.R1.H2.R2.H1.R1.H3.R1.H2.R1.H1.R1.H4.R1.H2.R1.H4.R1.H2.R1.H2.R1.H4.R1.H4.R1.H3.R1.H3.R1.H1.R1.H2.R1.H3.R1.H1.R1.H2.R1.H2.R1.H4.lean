import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s27118 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135026961925505114) (lf 90117) (lf 90117)) (node (lf 88253503491431971867082756) (lf 9298167918430513791028) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6510223433) (lf 1022435876628267088) (lf 6510223433) (lf 6510223433)) (node (lf 2056403) (lf 891797393312579610) (lf 2056403) (lf 2056403))) (node (node (lf 1646761) (lf 1135019264605519900) (lf 1646761) (lf 1646761)) (node (lf 1062944631225090188) (lf 9298140900131284402234) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804250415255) (lf 120955674755084) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293461) (lf 118753161871392) (lf 3293461) (lf 3293461))) (node (node (lf 3422773267) (lf 8265060166213724373022) (lf 3422773267) (lf 3422773267)) (node (lf 270248416591036442) (lf 1022398488668962828) (lf 270248416591036442) (lf 270248416591036442)) (node (lf 1135028616763703500) (lf 999906878945787918) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3624108037) (lf 1044943972181000240) (lf 3624108037) (lf 3624108037))) (node (node (lf 50031738707979) (lf 810743595673223214) (lf 50031738707979) (lf 50031738707979)) (node (lf 5973352521) (lf 124805710135328) (lf 5973352521) (lf 5973352521)) (node (lf 7047258153) (lf 8560226080294565445652) (lf 7047258153) (lf 7047258153)) (lf 954862085975212084))) (node (node (node (lf 1597573) (lf 86868129726492) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 1135019264605519926) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107586579) (lf 666609712812425228) (lf 6107586579) (lf 6107586579)) (node (lf 16980549845) (lf 936833390257602586) (lf 16980549845) (lf 16980549845))) (node (node (lf 7453250302387237781643) (lf 1135024762163740700) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719377) (lf 9298113888429124780108) (lf 3288719377) (lf 3288719377)) (node (lf 5973401685) (lf 666610814203101198) (lf 5973401685) (lf 5973401685)) (node (lf 3162407) (lf 120960775290912) (lf 3162407) (lf 3162407))) (node (node (lf 83418980840614172431630340) (lf 8265123216608507674654) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11658900734477227950124) (lf 1022407284896333838) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 53332220182560) (lf 6051225691885624573972) (lf 53332220182560) (lf 53332220182560)) (node (lf 123154362794012) (lf 122058944577596) (lf 123154362794012) (lf 123154362794012))) (node (node (lf 33537319477275) (lf 8265060175009817395246) (lf 33537319477275) (lf 33537319477275)) (node (lf 5302214723) (lf 124805576097828) (lf 5302214723) (lf 5302214723)) (node (lf 1958125) (lf 747680004065984534) (lf 1958125) (lf 1958125)) (lf 981886982408585274))) (node (node (node (lf 1155205) (lf 95664222879772) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 119853479051318) (lf 7046897705) (lf 7046897705)) (node (lf 522465940991524884) (lf 693631311650439180) (lf 522465940991524884) (lf 522465940991524884)) (node (lf 8389558332) (lf 122060555894810) (lf 8389558332) (lf 8389558332))) (node (node (lf 43432789811215) (lf 7895981169550786134046) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638579237) (lf 981902372551442510) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008925627905638552) (lf 693632411162066958) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178821) (lf 972867685371576356) (lf 3178821) (lf 3178821))) (node (node (lf 118207768879251) (lf 981879282806997036) (lf 118207768879251) (lf 118207768879251)) (node (lf 55531042054213) (lf 1022424877485293588) (lf 55531042054213) (lf 55531042054213)) (node (lf 811043) (lf 120956211429396) (lf 811043) (lf 811043)) (node (lf 86870478929950) (lf 8560262135479863541828) (lf 86870478929950) (lf 86870478929950))) (node (node (lf 17044175241230) (lf 1135002771931299886) (lf 17044175241230) (lf 17044175241230)) (node (lf 114912724082829) (lf 16844816432) (lf 114912724082829) (lf 114912724082829)) (node (lf 892973) (lf 999890386807996438) (lf 892973) (lf 892973)) (lf 1135019265344110668))) (node (node (node (lf 335897) (lf 138546787041308) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 1008908577555464250) (lf 12550758539) (lf 12550758539)) (node (lf 9002984002601856041108) (lf 122055186186252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326217) (lf 4026925088) (lf 3326217) (lf 3326217))) (node (node (lf 2214731789) (lf 954849988058726430) (lf 2214731789) (lf 2214731789)) (node (lf 134152566636692) (lf 8486511196778003169364) (lf 134152566636692) (lf 134152566636692)) (node (lf 9224371956933029609626) (lf 747675607495917582) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227993) (lf 1044956070969933862) (lf 3227993) (lf 3227993))) (node (node (lf 3825475609) (lf 94564711514156) (lf 3825475609) (lf 3825475609)) (node (lf 98531217785703672605851654) (lf 124809469149206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288167) (lf 972858889278521364) (lf 135805324288167) (lf 135805324288167)) (lf 954857684640038919)) (node (node (lf 87046200935750735069642768) (lf 954862082686828596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8707854107422429315212) (lf 124809065988156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7248412720) (lf 1044917583901851670) (lf 7248412720) (lf 7248412720)) (lf 1135023663256404052)))) (node (node (node (node (lf 90119) (lf 1135030260326170720) (lf 90119) (lf 90119)) (node (lf 99517413531813) (lf 102259816349750) (lf 99517413531813) (lf 99517413531813)) (node (lf 123159329734856) (lf 124809335472216) (lf 123159329734856) (lf 123159329734856)) (node (lf 9224480056518695862450) (lf 122056125710362) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812045835) (lf 123151745400860) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 1035930175722520634) (lf 1433647) (lf 1433647)) (node (lf 135804653068487) (lf 120955674787852) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227927) (lf 891820483057057824) (lf 3227927) (lf 3227927))) (node (node (lf 14161191059) (lf 963857187447881758) (lf 14161191059) (lf 14161191059)) (node (lf 12550758555) (lf 124803965386764) (lf 12550758555) (lf 12550758555)) (node (lf 123710025162911) (lf 990906276760911886) (lf 123710025162911) (lf 123710025162911)) (node (lf 102263641554972) (lf 127558113624112) (lf 102263641554972) (lf 102263641554972))) (node (node (lf 120407194820747) (lf 810743597149618222) (lf 120407194820747) (lf 120407194820747)) (node (lf 14027399367) (lf 15234203680) (lf 14027399367) (lf 14027399367)) (node (lf 15638249640) (lf 122060555845652) (lf 15638249640) (lf 15638249640)) (lf 116557158711350))) (node (node (node (lf 1597575) (lf 837764092583575580) (lf 1597575) (lf 1597575)) (node (lf 1035923583082487942) (lf 138546787237942) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14295916691) (lf 7231790286609372577804) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 1044919782925107226) (lf 16577781975) (lf 16577781975))) (node (node (lf 81000833945388945089052676) (lf 1135026961187029020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 9298122895628379537484) (lf 3959857203) (lf 3959857203)) (node (lf 5973385289) (lf 990873291411587086) (lf 5973385289) (lf 5973385289)) (node (lf 3211569) (lf 127558113624096) (lf 3211569) (lf 3211569))) (node (node (lf 117110136316053) (lf 8486511167091189219358) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433759) (lf 1022425976594284558) (lf 1433759) (lf 1433759)) (node (lf 123710025179345) (lf 7674539170375017906196) (lf 123710025179345) (lf 123710025179345)) (node (lf 126450682527751) (lf 122059749982268) (lf 126450682527751) (lf 126450682527751))) (node (node (lf 18143888187405) (lf 1008901980485697582) (lf 18143888187405) (lf 18143888187405)) (node (lf 6107521035) (lf 1022435873675477028) (lf 6107521035) (lf 6107521035)) (node (lf 1958115) (lf 891795194289324054) (lf 1958115) (lf 1958115)) (lf 1135009369000722437))) (node (node (node (lf 1105927) (lf 981883680853491740) (lf 1105927) (lf 1105927)) (node (lf 127554691580068) (lf 1135033558256894006) (lf 127554691580068) (lf 127554691580068)) (node (lf 121510330785989) (lf 7969687071156861091852) (lf 121510330785989) (lf 121510330785989)) (node (lf 1139548161054703836) (lf 90163980304416) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 81605370723245044590043142) (lf 8264925058224903012382) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 31339638464533) (lf 119853479051342) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 7674539167076483022862) (lf 1794139) (lf 1794139)) (node (lf 3342661) (lf 1044957170347343908) (lf 3342661) (lf 3342661))) (node (node (lf 7895918115861830975622) (lf 837764093925867564) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97926681115941660810297348) (lf 124809469132820) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731139018789) (lf 7231862348601457147924) (lf 57731139018789) (lf 57731139018789)) (node (lf 86870479110174) (lf 990910678565584966) (lf 86870479110174) (lf 86870479110174))) (node (node (lf 122606218076303) (lf 1008905279020384308) (lf 122606218076303) (lf 122606218076303)) (node (lf 130306155323589) (lf 15235514416) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 936831191234248726) (lf 8389501005) (lf 8389501005)) (lf 123154228576334))) (node (node (node (lf 1187975) (lf 981886979388424220) (lf 1187975) (lf 1187975)) (node (lf 33538124898317) (lf 7896161328929044070458) (lf 33538124898317) (lf 33538124898317)) (node (lf 48934106587159) (lf 7969732107153134878732) (lf 48934106587159) (lf 48934106587159)) (node (lf 3260685) (lf 14764343328) (lf 3260685) (lf 3260685))) (node (node (lf 5436088337) (lf 86868129923102) (lf 5436088337) (lf 5436088337)) (node (lf 30790016974886) (lf 9298194957620464107604) (lf 30790016974886) (lf 30790016974886)) (node (lf 123709890977997) (lf 78069352497166) (lf 123709890977997) (lf 123709890977997)) (node (lf 3285391) (lf 14898626608) (lf 3285391) (lf 3285391))) (node (node (lf 14563877015) (lf 954857685714108460) (lf 14563877015) (lf 14563877015)) (node (lf 963880284776317062) (lf 1022407285701640218) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266394310) (lf 936830091722719252) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 94564711235591)) (node (node (lf 10625756950164750401552) (lf 98962758025268) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 43985767317518) (lf 127558583386172) (lf 43985767317518) (lf 43985767317518)) (node (lf 811059) (lf 7969930271034297679894) (lf 811059) (lf 811059)) (lf 981902375571374166)))) (node (node (node (node (lf 286731) (lf 138547391594596) (lf 286731) (lf 286731)) (node (lf 810742502000967812) (lf 102261292744758) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 123159329702032) (lf 127558584336488) (lf 123159329702032) (lf 123159329702032)) (node (lf 958549) (lf 7674593216869081333786) (lf 958549) (lf 958549))) (node (node (lf 10403029131) (lf 963886874261880860) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 963882476215320652) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571270) (lf 8560172032700990390284) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178785) (lf 122058944577568) (lf 3178785) (lf 3178785))) (node (node (lf 12013756563) (lf 1134993975838097438) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860085) (lf 1022425976460066828) (lf 68723570860085) (lf 68723570860085)) (node (lf 123160269373598) (lf 1044956069359321102) (lf 123160269373598) (lf 123160269373598)) (node (lf 116553869918213) (lf 14898659384) (lf 116553869918213) (lf 116553869918213))) (node (node (lf 837756402512576650) (lf 1135002771930923054) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14564270277) (lf 124809065988128) (lf 14564270277) (lf 14564270277)) (node (lf 15638003880) (lf 6125012669280108625942) (lf 15638003880) (lf 15638003880)) (lf 138547391594550))) (node (node (node (lf 1335443) (lf 963864884028997660) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 116554944118838) (lf 3288670247) (lf 3288670247)) (node (lf 14698569923) (lf 8559955859918876213260) (lf 14698569923) (lf 14698569923)) (node (lf 7785480248) (lf 990900780007997466) (lf 7785480248) (lf 7785480248))) (node (node (lf 112711552835723) (lf 126450683117596) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959840787) (lf 1008918473428697164) (lf 3959840787) (lf 3959840787)) (node (lf 103971162662587912732344344) (lf 675618013189423118) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227961) (lf 972867685371478052) (lf 3227961) (lf 3227961))) (node (node (lf 954862087250813060) (lf 783720899873718316) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 5570601027) (lf 1044959917650018318) (lf 5570601027) (lf 5570601027)) (node (lf 15101305049) (lf 738671705165398036) (lf 15101305049) (lf 15101305049)) (node (lf 138546786828295) (lf 127558113624124) (lf 138546786828295) (lf 138546786828295))) (node (node (lf 1302559) (lf 954858785225736238) (lf 1302559) (lf 1302559)) (node (lf 14698504387) (lf 124805710315558) (lf 14698504387) (lf 14698504387)) (node (lf 1859755) (lf 122055857274902) (lf 1859755) (lf 1859755)) (lf 112159112151116))) (node (node (node (lf 581639) (lf 1135006070465789980) (lf 581639) (lf 581639)) (node (lf 3959808043) (lf 8043699252721969889338) (lf 3959808043) (lf 3959808043)) (node (lf 134704738771141) (lf 747674506507845644) (lf 134704738771141) (lf 134704738771141)) (node (lf 3227907) (lf 91263223513120) (lf 3227907) (lf 3227907))) (node (node (lf 783705509597364358) (lf 6862999530218191224862) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4279896855820162596884) (lf 8043744303011894837332) (lf 4279896855820162596884) (lf 4279896855820162596884)) (node (lf 50033282596890) (lf 78068547059726) (lf 50033282596890) (lf 50033282596890)) (node (lf 3260743) (lf 120957419585574) (lf 3260743) (lf 3260743))) (node (node (lf 1253401) (lf 8486340038001930223660) (lf 1253401) (lf 1253401)) (node (lf 918844288368394372) (lf 1022408384944848918) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 747678905762365460) (lf 1892455) (lf 1892455)) (node (lf 810742499852582956) (lf 990910679236673616) (lf 810742499852582956) (lf 810742499852582956))) (node (node (lf 14966579351) (lf 8043618184630142189620) (lf 14966579351) (lf 14966579351)) (node (lf 130306155323533) (lf 124807857881144) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 972859988790149142) (lf 16980484269) (lf 16980484269)) (lf 138546787237895))) (node (node (node (lf 1187973) (lf 1135009369000722460) (lf 1187973) (lf 1187973)) (node (lf 59927477755949) (lf 8486457139288823463994) (lf 59927477755949) (lf 59927477755949)) (node (lf 122610110882003) (lf 76969840869388) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211535) (lf 114354578456608) (lf 3211535) (lf 3211535))) (node (node (lf 14026940557) (lf 7822257243650597011486) (lf 14026940557) (lf 14026940557)) (node (lf 3825655849) (lf 1008923970986836054) (lf 3825655849) (lf 3825655849)) (node (lf 139103053766861) (lf 936826793187803150) (lf 139103053766861) (lf 139103053766861)) (node (lf 9059926021) (lf 114354578489392) (lf 9059926021) (lf 9059926021))) (node (node (lf 32437673631771) (lf 8265123224305089069100) (lf 32437673631771) (lf 32437673631771)) (node (lf 1646665) (lf 1022424877887946778) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 1044916484390223892) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 810743599364210734)) (node (node (lf 2886000675) (lf 8265096207105371308084) (lf 2886000675) (lf 2886000675)) (node (lf 5436465229) (lf 124809335308356) (lf 5436465229) (lf 5436465229)) (node (lf 2007267) (lf 999917874599100438) (lf 2007267) (lf 2007267)) (lf 1035945571099918422)))) (node (node (node (node (lf 548899) (lf 86866653331484) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 963882476215304246) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107603027) (lf 639588116927201292) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 84666422329370) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476787339) (lf 1135023662652096540) (lf 11476787339) (lf 11476787339)) (node (lf 16040452239) (lf 7896161338824648720460) (lf 16040452239) (lf 16040452239)) (node (lf 9076798002144061472918) (lf 1044956069225103372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178789) (lf 972891874627551264) (lf 3178789) (lf 3178789))) (node (node (lf 46731190542357) (lf 8486457123895660675102) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661785629) (lf 1044959917515800588) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332287299617) (lf 675621311992741908) (lf 53332287299617) (lf 53332287299617)) (node (lf 117656804573212) (lf 127558113624120) (lf 117656804573212) (lf 117656804573212))) (node (node (lf 981886983751221386) (lf 9297996778346138517550) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15638143177) (lf 127558583386144) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 7305604289999667413014) (lf 811083) (lf 811083)) (lf 954865384510095418))) (node (node (node (lf 106501) (lf 1135001672419213340) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 1008923970718318646) (lf 3825541157) (lf 3825541157)) (node (lf 48933972369429) (lf 7969669056758351577100) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056379) (lf 999913476820959258) (lf 2056379) (lf 2056379))) (node (node (lf 918828891447050372) (lf 774706000950558750) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824099) (lf 981901273039798350) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509721) (lf 990874390923231246) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244349) (lf 972867685371543588) (lf 3244349) (lf 3244349))) (node (node (lf 84023517438318590189256710) (lf 810742497637990444) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161600707) (lf 1022408384810631188) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 882786895388737556) (lf 1859683) (lf 1859683)) (node (lf 810734803405406238) (lf 8560181070686570725444) (lf 810734803405406238) (lf 810734803405406238))) (node (node (lf 17044242358287) (lf 8265123225404600696878) (lf 17044242358287) (lf 17044242358287)) (node (lf 44535388872717) (lf 124809335062566) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 747680005273993238) (lf 1941613) (lf 1941613)) (lf 981896874993221639))) (node (node (node (lf 1630343) (lf 116553870131228) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 9298077849736501100602) (lf 11611234467) (lf 11611234467)) (node (lf 134704470204565) (lf 891789696731185164) (lf 134704470204565) (lf 134704470204565)) (node (lf 3211529) (lf 120957419438112) (lf 3211529) (lf 3211529))) (node (node (lf 1140973581) (lf 9297969747952281223198) (lf 1140973581) (lf 1140973581)) (node (lf 134152566751396) (lf 8265123246295321624660) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610245066907) (lf 936826793187606542) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260753) (lf 120957419618342) (lf 3260753) (lf 3260753))) (node (node (lf 5972893719) (lf 8265060173910305767468) (lf 5972893719) (lf 5972893719)) (node (lf 1630279) (lf 1022425977131155478) (lf 1630279) (lf 1630279)) (node (lf 56631426072614) (lf 120956211560468) (lf 56631426072614) (lf 56631426072614)) (node (lf 837764097616855084) (lf 1044956073788506192) (lf 837764097616855084) (lf 837764097616855084))) (node (node (lf 53328528793629) (lf 7822338320538517733428) (lf 53328528793629) (lf 53328528793629)) (node (lf 8707854109071898132676) (lf 15235530808) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315529777) (lf 936831191234347030) (lf 7315529777) (lf 7315529777)) (lf 981901273039798279))) (node (node (node (lf 1384593) (lf 981896874993221660) (lf 1384593) (lf 1384593)) (node (lf 95119232770189) (lf 9298122885732774887482) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804653084887) (lf 120955674689548) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178773) (lf 127550328602656) (lf 3178773) (lf 3178773))) (node (node (lf 1812111379) (lf 8486340030305348829214) (lf 1812111379) (lf 1812111379)) (node (lf 33539064487979) (lf 1135026961187111002) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053717709) (lf 936826793187835918) (lf 139103053717709) (lf 139103053717709)) (node (lf 94560953008135) (lf 127550328635440) (lf 94560953008135) (lf 94560953008135))) (node (node (lf 50029859659795) (lf 9298167914032467279916) (lf 50029859659795) (lf 50029859659795)) (node (lf 7047028807) (lf 124809334964250) (lf 7047028807) (lf 7047028807)) (node (lf 860263) (lf 7674737328758622568468) (lf 860263) (lf 860263)) (lf 1008901983103090734)) (node (node (lf 11476983971) (lf 8265123228703135580212) (lf 11476983971) (lf 11476983971)) (node (lf 5436465169) (lf 1022435875957178438) (lf 5436465169) (lf 5436465169)) (node (lf 2023651) (lf 747682203089240090) (lf 2023651) (lf 2023651)) (lf 1135024762902249558))))) (node (node (node (node (node (lf 155653) (lf 123154228609120) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1035926877187637300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6510223377) (lf 124809335406672) (lf 6510223377) (lf 6510223377)) (node (lf 1859795) (lf 936833390257373210) (lf 1859795) (lf 1859795))) (node (node (lf 7379454317793767374980) (lf 116553870327836) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 129753983303820) (lf 1008908577824047162) (lf 129753983303820) (lf 129753983303820)) (node (lf 122609976631495) (lf 882782497342455820) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326229) (lf 14764441632) (lf 3326229) (lf 3326229))) (node (node (lf 10134659219) (lf 918821192113684510) (lf 10134659219) (lf 10134659219)) (node (lf 32438948806682) (lf 1022401787203895308) (lf 32438948806682) (lf 32438948806682)) (node (lf 1135030266232471756) (lf 7969885230639977381902) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3624108039) (lf 120960238354480) (lf 3624108039) (lf 3624108039))) (node (node (lf 102815008776339) (lf 7822230230848925761582) (lf 102815008776339) (lf 102815008776339)) (node (lf 7047094345) (lf 6644170784) (lf 7047094345) (lf 7047094345)) (node (lf 860233) (lf 990910675210141716) (lf 860233) (lf 860233)) (lf 98964972798004))) (node (node (node (lf 1138823) (lf 1134993975837704220) (lf 1138823) (lf 1138823)) (node (lf 783718705347707014) (lf 116553870327862) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14430150867) (lf 6051198665889813790732) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 972862187813437466) (lf 16980549813) (lf 16980549813))) (node (node (lf 1155085) (lf 1008926169741606940) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 8043744298613848326220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510288983) (lf 7231790287708884205582) (lf 6510288983) (lf 6510288983)) (node (lf 3227943) (lf 122060286918688) (lf 3227943) (lf 3227943))) (node (node (lf 83418980840616371656237060) (lf 981871586896986142) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11658900734476825231388) (lf 1022408384407977998) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 123710025212121) (lf 693635709696950292) (lf 123710025212121) (lf 123710025212121)) (node (lf 6711115781) (lf 122059078811708) (lf 6711115781) (lf 6711115781))) (node (node (lf 15944730714125) (lf 918829988206706734) (lf 15944730714125) (lf 15944730714125)) (node (lf 6107553867) (lf 1022424878559035428) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 82466593570838) (lf 1941731) (lf 1941731)) (lf 1008908580172857402))) (node (node (node (lf 1220741) (lf 1135002771930857500) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 1135026961187029046) (lf 11342766245) (lf 11342766245)) (node (lf 522464291522641940) (lf 693631312187310092) (lf 522464291522641940) (lf 522464291522641940)) (node (lf 8389492796) (lf 1044957169676255258) (lf 8389492796) (lf 8389492796))) (node (node (lf 43433863667727) (lf 8264916051025648255006) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638579221) (lf 117654455763022) (lf 31339638579221) (lf 31339638579221)) (node (lf 977398781112287384) (lf 693632411698937870) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3195205) (lf 120957285400612) (lf 3195205) (lf 3195205))) (node (node (lf 118208171548823) (lf 1008900880973873196) (lf 118208171548823) (lf 118208171548823)) (node (lf 55531042086981) (lf 1022431474555158548) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 122055723057172) (lf 1892579) (lf 1892579)) (node (lf 954849991481524254) (lf 122060556238916) (lf 954849991481524254) (lf 954849991481524254))) (node (node (lf 10671579287) (lf 837768490630168628) (lf 10671579287) (lf 10671579287)) (node (lf 112713566560397) (lf 124807723647024) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501029) (lf 8560036930209727168534) (lf 8389501029) (lf 8389501029)) (lf 116553870327815))) (node (node (node (lf 598041) (lf 918836583665713180) (lf 598041) (lf 598041)) (node (lf 6862972516324592599178) (lf 102261292908602) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9003002017000365523092) (lf 1044912086343483404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178765) (lf 107756703318048) (lf 3178765) (lf 3178765))) (node (node (lf 3288473613) (lf 963857187447685150) (lf 3288473613) (lf 3288473613)) (node (lf 31339772796967) (lf 9298167936022699835476) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224362949183415074970) (lf 7305658328797149446158) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277145) (lf 1044957170481561638) (lf 3277145) (lf 3277145))) (node (node (lf 5972959257) (lf 1135001672419491884) (lf 5972959257) (lf 5972959257)) (node (lf 98531217821732469624815622) (lf 138003608682518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 120956211626004) (lf 128108608413863) (lf 128108608413863)) (lf 981879285692973100)) (node (node (lf 10625756950164884652056) (lf 963869282075787316) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8707854109071898083468) (lf 15235514428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958547) (lf 999906879482658838) (lf 958547) (lf 958547)) (lf 1135023662652096519)))) (node (node (node (node (lf 155655) (lf 126450683117573) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 954865381221548086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1008921229187940496) (lf 124809469689944) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007157) (lf 1044919782924877850) (lf 2007157) (lf 2007157))) (node (node (lf 1812062219) (lf 6711525404) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 1135009369001066554) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609976533143) (lf 122055186415628) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277079) (lf 936856480001851424) (lf 3277079) (lf 3277079))) (node (node (lf 10403111059) (lf 981871586225799198) (lf 10403111059) (lf 10403111059)) (node (lf 1126002723126591642) (lf 124803965452300) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245099679) (lf 999913476015652878) (lf 122610245099679) (lf 122610245099679)) (node (lf 112155286536199) (lf 114354578489400) (lf 112155286536199) (lf 112155286536199))) (node (node (lf 120409073901723) (lf 9297969756748374245422) (lf 120409073901723) (lf 120409073901723)) (node (lf 14564270279) (lf 124807723647008) (lf 14564270279) (lf 14564270279)) (node (lf 128108541313192) (lf 1044956069761974292) (lf 128108541313192) (lf 128108541313192)) (lf 119855827861558))) (node (node (node (lf 1204363) (lf 918828887084204060) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 963886874261880886) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698602707) (lf 7674512144379207122956) (lf 14698602707) (lf 14698602707)) (node (lf 16577773782) (lf 7674728324857902694426) (lf 16577773782) (lf 16577773782))) (node (node (lf 81000834017446539126980612) (lf 123152013983772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 8265123241897275113548) (lf 3959873587) (lf 3959873587)) (node (lf 5973385241) (lf 999880490666328078) (lf 5973385241) (lf 5973385241)) (node (lf 3244337) (lf 127558247841824) (lf 3244337) (lf 3244337))) (node (node (lf 810731505810817156) (lf 1035914782559731742) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550791327) (lf 1022435872199081998) (lf 12550791327) (lf 12550791327)) (node (lf 15101321433) (lf 990876590349172756) (lf 15101321433) (lf 15101321433)) (node (lf 126452897726492) (lf 120960775290940) (lf 126452897726492) (lf 126452897726492))) (node (node (lf 33537319477269) (lf 1135002771931119662) (lf 33537319477269) (lf 33537319477269)) (node (lf 13758980291) (lf 124809335046180) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 936831191234117654) (lf 1958091) (lf 1958091)) (lf 1135009369605242938))) (node (node (node (lf 122887) (lf 1008905279020367900) (lf 122887) (lf 122887)) (node (lf 1400875) (lf 918836583800078394) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 990876589812301836) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072801) (lf 936838887815544864) (lf 2072801) (lf 2072801))) (node (node (lf 96217938911371) (lf 783713203292323870) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538661720085) (lf 1135026961187029070) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107578442) (lf 990876589946519566) (lf 6107578442) (lf 6107578442)) (node (lf 3162439) (lf 91263223595046) (lf 3162439) (lf 3162439))) (node (node (lf 963853893275631750) (lf 7822257251347178405932) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 117111747289283) (lf 1044959918052671508) (lf 117111747289283) (lf 117111747289283)) (node (lf 4280131071041755430980) (lf 7674584206371291693076) (lf 4280131071041755430980) (lf 4280131071041755430980)) (node (lf 1035914784774340638) (lf 999917877820325958) (lf 1035914784774340638) (lf 1035914784774340638))) (node (node (lf 14966579355) (lf 98962757828660) (lf 14966579355) (lf 14966579355)) (node (lf 114912724033677) (lf 127558583386160) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 120956345778198) (lf 8389500973) (lf 8389500973)) (lf 123154362794062))) (node (node (node (lf 1253511) (lf 1008908577555300380) (lf 1253511) (lf 1253511)) (node (lf 33538393350181) (lf 8043735281518988918842) (lf 33538393350181) (lf 33538393350181)) (node (lf 48934106488855) (lf 999889286625263628) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 14898561056) (lf 3293453) (lf 3293453))) (node (node (lf 5436219409) (lf 1134993975837900830) (lf 5436219409) (lf 5436219409)) (node (lf 30790016974870) (lf 8265123247394833252438) (lf 30790016974870) (lf 30790016974870)) (node (lf 139103322218715) (lf 936826793187737614) (lf 139103322218715) (lf 139103322218715)) (node (lf 3252619) (lf 127550328602672) (lf 3252619) (lf 3252619))) (node (node (lf 14563877013) (lf 9298113870836938735660) (lf 14563877013) (lf 14563877013)) (node (lf 1035937878814244998) (lf 124804904910874) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266394278) (lf 972858889278554132) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 94567060504620)) (node (node (lf 1335331) (lf 1135006070466002996) (lf 1335331) (lf 1335331)) (node (lf 43435675926542) (lf 1022425980218163268) (lf 43435675926542) (lf 43435675926542)) (node (lf 679987) (lf 990906277297782806) (lf 679987) (lf 679987)) (lf 1008923973201428566)))) (node (node (node (node (lf 548875) (lf 138546787418119) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 1135009369000722486) (lf 1368103) (lf 1368103)) (node (lf 1008921229187940496) (lf 127558584352872) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958517) (lf 84666422263834) (lf 958517) (lf 958517))) (node (node (lf 11476770955) (lf 981901273039798300) (lf 11476770955) (lf 11476770955)) (node (lf 11745452175) (lf 981896874993238092) (lf 11745452175) (lf 11745452175)) (node (lf 8191327264458147414166) (lf 990906276626694156) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211553) (lf 936857579513495584) (lf 3211553) (lf 3211553))) (node (node (lf 14161240211) (lf 7896161313535881281566) (lf 14161240211) (lf 14161240211)) (node (lf 33539064438813) (lf 1022435872064864268) (lf 33539064438813) (lf 33539064438813)) (node (lf 123160269340830) (lf 1044957168870948878) (lf 123160269340830) (lf 123160269340830)) (node (lf 116557158711324) (lf 120960238354488) (lf 116557158711324) (lf 116557158711324))) (node (node (lf 981871590588432522) (lf 837765193437495342) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15638012101) (lf 15235514400) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 693636809208578070) (lf 893027) (lf 893027)) (lf 138546787041287))) (node (node (node (lf 1597587) (lf 981879282806915100) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 1035944469373550646) (lf 3825541159) (lf 3825541159)) (node (lf 14698569875) (lf 5682272791614206427148) (lf 14698569875) (lf 14698569875)) (node (lf 7785349176) (lf 999907979262738458) (lf 7785349176) (lf 7785349176))) (node (node (lf 112711552868493) (lf 138546787418140) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550840499) (lf 1035940071327170636) (lf 12550840499) (lf 12550840499)) (node (lf 123709622509781) (lf 675618013457858574) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277113) (lf 122056796930084) (lf 3277113) (lf 3277113))) (node (node (lf 1237015) (lf 6862999537914772619308) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 1022401787740766228) (lf 13356277955) (lf 13356277955)) (node (lf 15101305041) (lf 81367081943060) (lf 15101305041) (lf 15101305041)) (node (lf 138547525812252) (lf 127558247841852) (lf 138547525812252) (lf 138547525812252))) (node (node (lf 18144022454295) (lf 9298113871936450363438) (lf 18144022454295) (lf 18144022454295)) (node (lf 14698504331) (lf 1022424878693253158) (lf 14698504331) (lf 14698504331)) (node (lf 2056363) (lf 1044917583901622294) (lf 2056363) (lf 2056363)) (lf 112159246368844))) (node (node (node (lf 1171591) (lf 102258474139676) (lf 1171591) (lf 1171591)) (node (lf 3959775267) (lf 8265060181606887161914) (lf 3959775267) (lf 3959775267)) (node (lf 119311307415701) (lf 76969035431948) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260675) (lf 91263491948576) (lf 3260675) (lf 3260675))) (node (node (lf 783713206245908614) (lf 8043591150937750011934) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 99517816152213) (lf 8265105231896812109908) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610379350171) (lf 78069083930638) (lf 122610379350171) (lf 122610379350171)) (node (lf 3342663) (lf 1044926379994841126) (lf 3342663) (lf 3342663))) (node (node (lf 1677910037) (lf 9297996777246626889772) (lf 1677910037) (lf 1677910037)) (node (lf 954873085387358340) (lf 124804636540950) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273252903) (lf 7674593213570546450452) (lf 57731273252903) (lf 57731273252903)) (node (lf 810742494416699399) (lf 999917878491414608) (lf 810742494416699399) (lf 810742494416699399))) (node (node (lf 14966579343) (lf 8264979113515059462196) (lf 14966579343) (lf 14966579343)) (node (lf 121509793800333) (lf 124808529051704) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 120956345843734) (lf 15906480301) (lf 15906480301)) (lf 138547525812302))) (node (node (node (lf 1253509) (lf 112155421147164) (lf 1253509) (lf 1253509)) (node (lf 33538124849165) (lf 9298113878533520130106) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311441748167) (lf 882782497342357516) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244303) (lf 118753161838624) (lf 3244303) (lf 3244303))) (node (node (lf 114358941237388) (lf 7896044219945569435678) (lf 114358941237388) (lf 114358941237388)) (node (lf 3825655833) (lf 1135024762163855446) (lf 3825655833) (lf 3825655833)) (node (lf 123709890928845) (lf 120955808972814) (lf 123709890928845) (lf 123709890928845)) (node (lf 9060139013) (lf 118753161871408) (lf 9060139013) (lf 9060139013))) (node (node (lf 50029859676187) (lf 981879283478380588) (lf 50029859676187) (lf 50029859676187)) (node (lf 4899528773) (lf 1022425977399590938) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 7305793440084505690132) (lf 1908841) (lf 1908841)) (lf 95666437537838)) (node (node (lf 11208532131) (lf 954862083760619572) (lf 11208532131) (lf 11208532131)) (node (lf 5436465225) (lf 124809469526084) (lf 5436465225) (lf 5436465225)) (node (lf 2007251) (lf 122060555862038) (lf 2007251) (lf 2007251)) (lf 1135024762163740677)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963857187447488540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 981896874993221686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107619411) (lf 7674485122781442850828) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 936833390257569818) (lf 7852564565) (lf 7852564565))) (node (node (lf 13624270987) (lf 981902372551442460) (lf 13624270987) (lf 13624270987)) (node (lf 1071952929991475342) (lf 8043735291414593568844) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798001593970114710) (lf 1044957168736731148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195173) (lf 120960238354464) (lf 3195173) (lf 3195173))) (node (node (lf 46732801187861) (lf 9298113863140357341214) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570810925) (lf 1022399588314824718) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510280784) (lf 990874391325884436) (lf 6510280784) (lf 6510280784)) (node (lf 119855827861532) (lf 127558247841848) (lf 119855827861532) (lf 119855827861532))) (node (node (lf 8043618172539877081226) (lf 918829986730311726) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8560262142083443769540) (lf 1022408385884373028) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811051) (lf 7674539171474529533974) (lf 811051) (lf 811051)) (lf 954865384644313146))) (node (node (node (lf 172037) (lf 918829986595848220) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 117654455762998) (lf 7046766629) (lf 7046766629)) (node (lf 48933972254741) (lf 990874390789013516) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072701) (lf 8560226083593100328986) (lf 2072701) (lf 2072701))) (node (node (lf 918828891648401540) (lf 6862963501421172195358) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 1008922871206674510) (lf 12550824083) (lf 12550824083)) (node (lf 123709622493385) (lf 999881590177972238) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277117) (lf 120957285367844) (lf 3277117) (lf 3277117))) (node (node (lf 84023517546404981246148614) (lf 9297969755648862617644) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8338874188302428700867) (lf 124804502257684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 891794094777696276) (lf 827491) (lf 827491)) (node (lf 86870478733342) (lf 990906280384790596) (lf 86870478733342) (lf 86870478733342))) (node (node (lf 17594266632214) (lf 981880382990008366) (lf 17594266632214) (lf 17594266632214)) (node (lf 486432745389113412) (lf 1044959919260631078) (lf 486432745389113412) (lf 486432745389113412)) (node (lf 893029) (lf 7674593214670058078230) (lf 893029) (lf 893029)) (lf 112159112331340))) (node (node (node (lf 204817) (lf 119852807667740) (lf 204817) (lf 204817)) (node (lf 12550774955) (lf 954865381221711930) (lf 12550774955) (lf 12550774955)) (node (lf 9003002018649834406084) (lf 936825693675978764) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227913) (lf 122056931065888) (lf 3227913) (lf 3227913))) (node (node (lf 2214731791) (lf 837756396002263070) (lf 2214731791) (lf 2214731791)) (node (lf 134152566751380) (lf 981901273710936148) (lf 134152566751380) (lf 134152566751380)) (node (lf 122610245001371) (lf 120955808776206) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342673) (lf 122056931246118) (lf 3342673) (lf 3342673))) (node (node (lf 2214797333) (lf 918828888695078956) (lf 2214797333) (lf 2214797333)) (node (lf 47834058006599) (lf 1022435872735952918) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726957799) (lf 122055723188244) (lf 135805726957799) (lf 135805726957799)) (node (lf 837764097751072812) (lf 1044957173300133968) (lf 837764097751072812) (lf 837764097751072812))) (node (node (lf 53328528777241) (lf 8265060178308352278580) (lf 53328528777241) (lf 53328528777241)) (node (lf 8117504253868195217548) (lf 127558583386168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047094321) (lf 972859988790181910) (lf 7047094321) (lf 7047094321)) (lf 116557158842452))) (node (node (node (lf 1646737) (lf 1008918473160097820) (lf 1646737) (lf 1646737)) (node (lf 130303739076749) (lf 8265123232001670463546) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110881943) (lf 122055186317324) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195157) (lf 107756703416352) (lf 3195157) (lf 3195157))) (node (node (lf 3422724115) (lf 9297996769550045495326) (lf 3422724115) (lf 3422724115)) (node (lf 32989308665898) (lf 9298194960918998990938) (lf 32989308665898) (lf 32989308665898)) (node (lf 1008927827197329612) (lf 972855590743670798) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 95666571690012) (lf 891820483057057840) (lf 95666571690012) (lf 95666571690012))) (node (node (lf 50029859659787) (lf 1135001672419672108) (lf 50029859659787) (lf 50029859659787)) (node (lf 5436416069) (lf 138003474497562) (lf 5436416069) (lf 5436416069)) (node (lf 7047274537) (lf 990900779605344276) (lf 7047274537) (lf 7047274537)) (lf 95666437914670)) (node (node (lf 12013887651) (lf 981883681524891700) (lf 12013887651) (lf 12013887651)) (node (lf 5436448841) (lf 124809335324742) (lf 5436448841) (lf 5436448841)) (node (lf 2023635) (lf 84665616826394) (lf 2023635) (lf 2023635)) (lf 1008926172224684122))))) (node (node (node (node (node (lf 286725) (lf 123154362826848) (lf 286725) (lf 286725)) (node (lf 88255274414891845003001860) (lf 1135006070466183220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 101553310987325458780586000) (lf 124809469624400) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 972862187813208090) (lf 1859763) (lf 1859763))) (node (node (lf 1138699) (lf 117653516173340) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 8486511182484352008250) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122609976631447) (lf 936825693676208140) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162391) (lf 14898659360) (lf 3162391) (lf 3162391))) (node (node (lf 10403094675) (lf 9298077834343338311710) (lf 10403094675) (lf 10403094675)) (node (lf 12550824107) (lf 124803965255692) (lf 12550824107) (lf 12550824107)) (node (lf 123710025195735) (lf 999907978457432078) (lf 123710025195735) (lf 123710025195735)) (node (lf 9060139036) (lf 122059749982256) (lf 9060139036) (lf 9060139036))) (node (node (lf 120407194820755) (lf 8043591159733843034158) (lf 120407194820755) (lf 120407194820755)) (node (lf 7047159881) (lf 15234105376) (lf 7047159881) (lf 7047159881)) (node (lf 860201) (lf 999917874464882708) (lf 860201) (lf 860201)) (lf 1135006071070359604))) (node (node (node (lf 1204359) (lf 810742494416699420) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 123151745400886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698586323) (lf 666609713886167052) (lf 14698586323) (lf 14698586323)) (node (lf 16443416757) (lf 120956614311962) (lf 16443416757) (lf 16443416757))) (node (node (lf 42334217805837) (lf 119853479051292) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 8265105227498765598796) (lf 1466419) (lf 1466419)) (node (lf 5973401673) (lf 7674512145478718750734) (lf 5973401673) (lf 5973401673)) (node (lf 3260711) (lf 1044953867785797664) (lf 3260711) (lf 3260711))) (node (node (lf 99516071190675) (lf 9298140884738121613342) (lf 99516071190675) (lf 99516071190675)) (node (lf 1532079) (lf 124804099604494) (lf 1532079) (lf 1532079)) (node (lf 123710025212113) (lf 693635710233821204) (lf 123710025212113) (lf 123710025212113)) (node (lf 6711115783) (lf 972891874627551292) (lf 6711115783) (lf 6711115783))) (node (node (lf 33537051025429) (lf 9298077843139431333934) (lf 33537051025429) (lf 33537051025429)) (node (lf 5302214667) (lf 1022425978070679588) (lf 5302214667) (lf 5302214667)) (node (lf 1941707) (lf 82467130441750) (lf 1941707) (lf 1941707)) (lf 102263507681338))) (node (node (node (lf 1351813) (lf 837768490630152220) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 123152013983798) (lf 15637749927) (lf 15637749927)) (node (lf 522465940991410196) (lf 693631312455745548) (lf 522465940991410196) (lf 522465940991410196)) (node (lf 16980549853) (lf 90163174998048) (lf 16980549853) (lf 16980549853))) (node (node (lf 81604190059559036492267526) (lf 774706004037566494) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538930286629) (lf 1035945568885194830) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008925627905540248) (lf 693632411967373326) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227973) (lf 122056797028388) (lf 3227973) (lf 3227973))) (node (node (lf 118208171532435) (lf 94564711317548) (lf 118208171532435) (lf 118208171532435)) (node (lf 97926090784102505085681668) (lf 1022435872601735188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 1044916484389994516) (lf 1859779) (lf 1859779)) (node (lf 963857190736281630) (lf 999913479773749318) (lf 963857190736281630) (lf 963857190736281630))) (node (node (lf 122606218076311) (lf 98961281433652) (lf 122606218076311) (lf 122606218076311)) (node (lf 121509793849485) (lf 124808529051696) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693645) (lf 82467130572822) (lf 7315693645) (lf 7315693645)) (lf 117656670355534))) (node (node (node (lf 598057) (lf 102259816349724) (lf 598057) (lf 598057)) (node (lf 1417261) (lf 1035930175722340410) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834291348) (lf 738667308461096972) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195149) (lf 114354578391072) (lf 3195149) (lf 3195149))) (node (node (lf 5435957261) (lf 981871586225602590) (lf 5435957261) (lf 5435957261)) (node (lf 31339772796951) (lf 1035944469373681748) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956382669815962) (lf 7969741115451901263886) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3342681) (lf 4026990640) (lf 3342681) (lf 3342681))) (node (node (lf 5973155865) (lf 8043735273822407524396) (lf 5973155865) (lf 5973155865)) (node (lf 127008023060679) (lf 1044959918186889238) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726941383) (lf 882786895388966932) (lf 135805726941383) (lf 135805726941383)) (lf 981879282806915079)) (node (node (lf 10625756950164884652048) (lf 981883680853704756) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535523106831) (lf 16846127164) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 990900779739562006) (lf 958515) (lf 958515)) (lf 1135023663390621780)))) (node (node (node (node (lf 548871) (lf 126452897726564) (lf 548871) (lf 548871)) (node (lf 774711505958748292) (lf 981886979388424246) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912656949392) (lf 1044959922616074328) (lf 114912656949392) (lf 114912656949392)) (node (lf 1024117) (lf 747682204297248794) (lf 1024117) (lf 1024117))) (node (node (lf 5033385995) (lf 126450682937372) (lf 5033385995) (lf 5033385995)) (node (lf 26391433527310) (lf 9298194943326812946490) (lf 26391433527310) (lf 26391433527310)) (node (lf 135804653068439) (lf 1044912086343712780) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293463) (lf 972885277557686304) (lf 3293463) (lf 3293463))) (node (node (lf 12013723795) (lf 1008893184392675358) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504365) (lf 124803965485068) (lf 33539064504365) (lf 33539064504365)) (node (lf 123160269373654) (lf 999917874062229518) (lf 123160269373654) (lf 123160269373654)) (node (lf 112159246352412) (lf 118753161871416) (lf 112159246352412) (lf 112159246352412))) (node (node (lf 120409073868947) (lf 981880382318624814) (lf 120409073868947) (lf 120409073868947)) (node (lf 15638012103) (lf 124807857881120) (lf 15638012103) (lf 15638012103)) (node (lf 128108541313192) (lf 1044957169273602068) (lf 128108541313192) (lf 128108541313192)) (lf 123154362794038))) (node (node (node (lf 1335435) (lf 94563234840604) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 981901273039798326) (lf 1384489) (lf 1384489)) (node (lf 14430134467) (lf 990873291277369356) (lf 14430134467) (lf 14430134467)) (node (lf 7047159865) (lf 7969876230037792391194) (lf 7047159865) (lf 7047159865))) (node (node (lf 81000834017453136398098436) (lf 1035951066443415580) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3691405347) (lf 981896875664425036) (lf 3691405347) (lf 3691405347)) (node (lf 6510288969) (lf 6124994650483552600078) (lf 6510288969) (lf 6510288969)) (node (lf 3260721) (lf 90163711967268) (lf 3260721) (lf 3260721))) (node (node (lf 954846693886673028) (lf 1134993975838277662) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12483674270) (lf 124809334865934) (lf 12483674270) (lf 12483674270)) (node (lf 15101321425) (lf 999883789603913748) (lf 15101321425) (lf 15101321425)) (node (lf 138546786828293) (lf 122060286918716) (lf 138546786828293) (lf 138546786828293))) (node (node (lf 33537319477261) (lf 8043735274921919152174) (lf 33537319477261) (lf 33537319477261)) (node (lf 14698520779) (lf 1044959919126413348) (lf 14698520779) (lf 14698520779)) (node (lf 1958059) (lf 972859988789952534) (lf 1958059) (lf 1958059)) (lf 1135009369000722439))) (node (node (node (lf 188423) (lf 98962757812252) (lf 188423) (lf 188423)) (node (lf 3154485291) (lf 7822338323837052616762) (lf 3154485291) (lf 3154485291)) (node (lf 121510599237829) (lf 999883789067042828) (lf 121510599237829) (lf 121510599237829)) (node (lf 2064608) (lf 972867685371379744) (lf 2064608) (lf 2064608))) (node (node (lf 6420178585566483398790) (lf 9297942726354516951070) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4279914871868140961828) (lf 123152013983822) (lf 4279914871868140961828) (lf 4279914871868140961828)) (node (lf 6107578394) (lf 999883789201260558) (lf 6107578394) (lf 6107578394)) (node (lf 3211591) (lf 91263492030502) (lf 3211591) (lf 3211591))) (node (node (lf 963857191877664902) (lf 8264979109117012951084) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 117111747322053) (lf 1022401787874983958) (lf 117111747322053) (lf 117111747322053)) (node (lf 4280131071041755430948) (lf 7969732111551181389844) (lf 4280131071041755430948) (lf 4280131071041755430948)) (node (lf 1134993976576671774) (lf 122060556255302) (lf 1134993976576671774) (lf 1134993976576671774))) (node (node (lf 10671546511) (lf 1135006070465806388) (lf 10671546511) (lf 10671546511)) (node (lf 130306960662733) (lf 15234203704) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315497005) (lf 122055857405974) (lf 7315497005) (lf 7315497005)) (lf 8926298190))) (node (node (node (lf 1384583) (lf 102261292744732) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 8265096210403906191418) (lf 26941055082509) (lf 26941055082509)) (node (lf 48384350765126) (lf 7969741114352389636108) (lf 48384350765126) (lf 48384350765126)) (node (lf 3326221) (lf 127550328537120) (lf 3326221) (lf 3326221))) (node (node (lf 9731956877) (lf 7527109338470707314718) (lf 9731956877) (lf 9731956877)) (node (lf 30239925518358) (lf 981902373222563926) (lf 30239925518358) (lf 30239925518358)) (node (lf 121510733455565) (lf 120955808907278) (lf 121510733455565) (lf 121510733455565)) (node (lf 3187075) (lf 107756703416368) (lf 3187075) (lf 3187075))) (node (node (lf 118757524684948) (lf 8265105209906579554348) (lf 118757524684948) (lf 118757524684948)) (node (lf 8486466154191170060422) (lf 124804904976410) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8781695141208057757862) (lf 120956211658772) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1035922479140667399)) (node (node (lf 2617548835) (lf 7896161325630509187124) (lf 2617548835) (lf 2617548835)) (node (lf 1712209) (lf 1022431477776384068) (lf 1712209) (lf 1712209)) (node (lf 63778251751474) (lf 999913476552523798) (lf 63778251751474) (lf 63778251751474)) (lf 1008923973335646294)))) (node (node (node (node (lf 286739) (lf 138547525812324) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 112155421147190) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 639588115048153100) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 936833390257504282) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624254603) (lf 1008922871206674460) (lf 13624254603) (lf 13624254603)) (node (lf 11745419407) (lf 112156897558604) (lf 11745419407) (lf 11745419407)) (node (lf 9076798002144061571222) (lf 999913475881435148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244321) (lf 120959567183904) (lf 3244321) (lf 3244321))) (node (node (lf 7748434236364146507923) (lf 8265096195010743402526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860077) (lf 124809334849548) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610177982622) (lf 675621310113693716) (lf 122610177982622) (lf 122610177982622)) (node (lf 116553869918215) (lf 122059749982264) (lf 116553869918215) (lf 116553869918215))) (node (node (lf 981886983952621714) (lf 8264979110216524578862) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14564335817) (lf 16846127136) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 693636809745448982) (lf 893003) (lf 893003)) (lf 918836587491065914))) (node (node (node (lf 1597603) (lf 1008900880973791260) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 1135023662652096566) (lf 7046766631) (lf 7046766631)) (node (lf 1744981) (lf 675616912067182604) (lf 1744981) (lf 1744981)) (node (lf 2072827) (lf 7969930273233320935450) (lf 2072827) (lf 2072827))) (node (node (lf 774698310208405636) (lf 1135033558256893980) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170915) (lf 1135019264605716556) (lf 12148170915) (lf 12148170915)) (node (lf 119311441764553) (lf 7305586271203111387150) (lf 119311441764553) (lf 119311441764553)) (node (lf 3309881) (lf 1044925280483147812) (lf 3309881) (lf 3309881))) (node (node (lf 47832447049751) (lf 7822230229749414133804) (lf 47832447049751) (lf 47832447049751)) (node (lf 13624713411) (lf 124804502126612) (lf 13624713411) (lf 13624713411)) (node (lf 15101272273) (lf 81367618813972) (lf 15101272273) (lf 15101272273)) (node (lf 774706006386376734) (lf 7674737355146901635140) (lf 774706006386376734) (lf 774706006386376734))) (node (node (lf 18144022454287) (lf 8043744282121173909550) (lf 18144022454287) (lf 18144022454287)) (node (lf 1679437) (lf 1022425978204897318) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 990882088041611286) (lf 1663147) (lf 1663147)) (lf 963882479503720524))) (node (node (node (lf 1237127) (lf 112155286749212) (lf 1237127) (lf 1237127)) (node (lf 3959775243) (lf 918836585276473402) (lf 3959775243) (lf 3959775243)) (node (lf 121510330671253) (lf 76969572302860) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293443) (lf 936839987327189024) (lf 3293443) (lf 3293443))) (node (node (lf 783713206178758790) (lf 8264952079822667284510) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 963886875201421396) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510733439131) (lf 78069352366094) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178833) (lf 936839987327369254) (lf 3178833) (lf 3178833))) (node (node (lf 2214797335) (lf 7896125292435443646508) (lf 2214797335) (lf 2214797335)) (node (lf 954875284410613892) (lf 124804636573718) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57181517660230) (lf 990883187419037716) (lf 57181517660230) (lf 57181517660230)) (node (lf 94566925910060) (lf 8560262142076933308496) (lf 94566925910060) (lf 94566925910060))) (node (node (lf 999886538786652302) (lf 9297996781644673400884) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 130305886822541) (lf 124809065988152) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 122055857471510) (lf 16040911023) (lf 16040911023)) (lf 963886877550231636))) (node (node (node (lf 1646725) (lf 954875276826345500) (lf 1646725) (lf 1646725)) (node (lf 3984712917445207425036) (lf 8265105217603160948794) (lf 3984712917445207425036) (lf 3984712917445207425036)) (node (lf 119311441748119) (lf 936825693676109836) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260687) (lf 14764408864) (lf 3260687) (lf 3260687))) (node (node (lf 1204243) (lf 8043618172535514284062) (lf 1204243) (lf 1204243)) (node (lf 11511025036863824265240) (lf 1008926170010091610) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139103322218709) (lf 122055320600590) (lf 139103322218709) (lf 139103322218709)) (node (lf 86870478536732) (lf 14764441648) (lf 86870478536732) (lf 86870478536732))) (node (node (lf 50029725442067) (lf 9298140892434703007788) (lf 50029725442067) (lf 50029725442067)) (node (lf 5436416071) (lf 1022431474957811738) (lf 5436416071) (lf 5436416071)) (node (lf 7047274597) (lf 7674728321559367811092) (lf 7047274597) (lf 7047274597)) (lf 95666571755566)) (node (node (lf 11476967587) (lf 9298113875234985246772) (lf 11476967587) (lf 11476967587)) (node (lf 6510223439) (lf 1044959921273897028) (lf 6510223439) (lf 6510223439)) (node (lf 2007219) (lf 1044956069896192022) (lf 2007219) (lf 2007219)) (lf 1135024762768031830)))) (node (node (node (node (lf 1138821) (lf 981871586225405980) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1008918473160097846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839151123) (lf 990869992742436876) (lf 5839151123) (lf 5839151123)) (node (lf 7852564533) (lf 120956614279194) (lf 7852564533) (lf 7852564533))) (node (node (lf 11476885643) (lf 1008923970718318620) (lf 11476885643) (lf 11476885643)) (node (lf 3288719405) (lf 8265096220299510841420) (lf 3288719405) (lf 3288719405)) (node (lf 1777753) (lf 666610812324053006) (lf 1777753) (lf 1777753)) (node (lf 3227941) (lf 122059749982240) (lf 3227941) (lf 3227941))) (node (node (lf 83417800140907063963435012) (lf 8043744273325080887326) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570810909) (lf 1022401787338113038) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510280736) (lf 999881590580625428) (lf 6510280736) (lf 6510280736)) (node (lf 123151744991237) (lf 936856480001851452) (lf 123151744991237) (lf 123151744991237))) (node (node (lf 18143888236565) (lf 7896125293534955274286) (lf 18143888236565) (lf 18143888236565)) (node (lf 5302231115) (lf 124805575999524) (lf 5302231115) (lf 5302231115)) (node (lf 614443) (lf 990876590483390486) (lf 614443) (lf 614443)) (lf 963872583899070522))) (node (node (node (lf 303109) (lf 954858784151683100) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 1135024762163740726) (lf 3825606697) (lf 3825606697)) (node (lf 64327403610133) (lf 999881590043754508) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389558380) (lf 990910675612794906) (lf 8389558380) (lf 8389558380))) (node (node (lf 1171471) (lf 7527046288075924013086) (lf 1171471) (lf 1171471)) (node (lf 837768498751226002) (lf 116554944118862) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1008925627905638600) (lf 693632410088325134) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3309885) (lf 1044925280483213348) (lf 3309885) (lf 3309885))) (node (node (lf 84023517546408279848181766) (lf 837764092583657516) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1613893) (lf 124804502323220) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 936830091722489876) (lf 843875) (lf 843875)) (node (lf 837756401169678366) (lf 999913479639531588) (lf 837756401169678366) (lf 837756401169678366))) (node (node (lf 17594266632206) (lf 9298140893534214635566) (lf 17594266632206) (lf 17594266632206)) (node (lf 486432745389113356) (lf 15234170928) (lf 486432745389113356) (lf 486432745389113356)) (node (lf 1024109) (lf 7969741119849947774998) (lf 1024109) (lf 1024109)) (lf 1135019265209892940))) (node (node (node (lf 335889) (lf 123151745204252) (lf 335889) (lf 335889)) (node (lf 11611234443) (lf 963872580610670650) (lf 11611234443) (lf 11611234443)) (node (lf 8117540287063797563540) (lf 972854491231813644) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3260681) (lf 1044926379994693664) (lf 3260681) (lf 3260681))) (node (node (lf 3288473615) (lf 918821190502891550) (lf 3288473615) (lf 3288473615)) (node (lf 1098977826827436180) (lf 9298140914424935563348) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675210) (lf 122055320403982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178841) (lf 999913477626265638) (lf 3178841) (lf 3178841))) (node (node (lf 3825410069) (lf 9298077842039919706156) (lf 3825410069) (lf 3825410069)) (node (lf 56630687948871) (lf 124809334931478) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 81367887446036) (lf 131407277777095) (lf 131407277777095)) (node (lf 918828890909671468) (lf 122060556402776) (lf 918828890909671468) (lf 918828890909671468))) (node (node (lf 53328528777233) (lf 918833286741590068) (lf 53328528777233) (lf 53328528777233)) (node (lf 8707800064226900869260) (lf 124807723647036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7248609360) (lf 120956345876502) (lf 7248609360) (lf 7248609360)) (lf 116557293060180))) (node (node (node (lf 1384601) (lf 112156897542172) (lf 1384601) (lf 1384601)) (node (lf 95119165653132) (lf 981886980059775034) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804250415303) (lf 76969840934924) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227925) (lf 108856349261856) (lf 3227925) (lf 3227925))) (node (node (lf 5570207763) (lf 918821190637289502) (lf 5570207763) (lf 5570207763)) (node (lf 32989308665882) (lf 1035951066443448416) (lf 32989308665882) (lf 32989308665882)) (node (lf 1135030266232520916) (lf 120955809005582) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 98959536390151) (lf 120959432949808) (lf 98959536390151) (lf 98959536390151))) (node (node (lf 50031738740763) (lf 810743594062610478) (lf 50031738740763) (lf 50031738740763)) (node (lf 5973286981) (lf 1044959918455324698) (lf 5973286981) (lf 5973286981)) (node (lf 860261) (lf 990906277163565076) (lf 860261) (lf 860261)) (lf 1135002771930857479)) (node (node (lf 1351717) (lf 9298140896832749518900) (lf 1351717) (lf 1351717)) (node (lf 6510223437) (lf 124809469542470) (lf 6510223437) (lf 6510223437)) (node (lf 2023603) (lf 84666153697306) (lf 2023603) (lf 2023603)) (lf 1135026961187028997))))) (node (node (node (node (node (lf 548869) (lf 1035951068658057312) (lf 548869) (lf 548869)) (node (lf 99517413499043) (lf 9298194940028278063156) (lf 99517413499043) (lf 99517413499043)) (node (lf 123709085556937) (lf 1044959922079203408) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 120956614082586) (lf 1728691) (lf 1728691))) (node (node (lf 1006739467) (lf 119852807864348) (lf 1006739467) (lf 1006739467)) (node (lf 129753983254668) (lf 9298167921729048674362) (lf 129753983254668) (lf 129753983254668)) (node (lf 118211661586583) (lf 972854491232043020) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211543) (lf 127550328635424) (lf 3211543) (lf 3211543))) (node (node (lf 12013707411) (lf 954849988058923038) (lf 12013707411) (lf 12013707411)) (node (lf 12550824091) (lf 1022407284762116108) (lf 12550824091) (lf 12550824091)) (node (lf 123710025195679) (lf 7969930266636251168782) (lf 123710025195679) (lf 123710025195679)) (node (lf 102258473926661) (lf 120960775290928) (lf 102258473926661) (lf 102258473926661))) (node (node (lf 102815008776331) (lf 8264952088618760306734) (lf 102815008776331) (lf 102815008776331)) (node (lf 13490512069) (lf 15234170912) (lf 13490512069) (lf 13490512069)) (node (lf 15638249672) (lf 8560262109091584475156) (lf 15638249672) (lf 15638249672)) (lf 112159112134710))) (node (node (node (lf 1335431) (lf 94561624227868) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 6711525430) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14295916739) (lf 666609714691473420) (lf 14295916739) (lf 14295916739)) (node (lf 138554908508340) (lf 122056125939738) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 80999653353768227677749252) (lf 1035947767908483100) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 963882477154910284) (lf 3691421747) (lf 3691421747)) (node (lf 6510288981) (lf 7969660050658608447502) (lf 6510288981) (lf 6510288981)) (node (lf 3309863) (lf 14899970080) (lf 3309863) (lf 3309863))) (node (node (lf 117110136283283) (lf 1008893184661258270) (lf 117110136283283) (lf 117110136283283)) (node (lf 1532063) (lf 1022424877082640398) (lf 1532063) (lf 1532063)) (node (lf 15101321437) (lf 693635710502256660) (lf 15101321437) (lf 15101321437)) (node (lf 9060515868) (lf 120960238354492) (lf 9060515868) (lf 9060515868))) (node (node (lf 33537051025421) (lf 981880382318821422) (lf 33537051025421) (lf 33537051025421)) (node (lf 6107521091) (lf 1022431475628900388) (lf 6107521091) (lf 6107521091)) (node (lf 1941675) (lf 82467398877206) (lf 1941675) (lf 1941675)) (lf 102263641899066))) (node (node (node (lf 1613957) (lf 98961281417244) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 138546787418166) (lf 15637749925) (lf 15637749925)) (node (lf 119311307530389) (lf 7674539165976971395084) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980484317) (lf 90163711868960) (lf 16980484317) (lf 16980484317))) (node (node (lf 81605370651179753903570950) (lf 9297933719155262193694) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538930286613) (lf 1135024762163740750) (lf 33538930286613) (lf 33538930286613)) (node (lf 1008925627771322520) (lf 7305604285601620901902) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3260741) (lf 7674728330355460833316) (lf 3260741) (lf 3260741))) (node (node (lf 711652314142883974) (lf 1135001672419295276) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 97926681079912863791333380) (lf 124809334915092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 738671706776043540) (lf 1859747) (lf 1859747)) (node (lf 981871589245796382) (lf 8560226107782356140102) (lf 981871589245796382) (lf 981871589245796382))) (node (node (lf 10671579279) (lf 981883680853508148) (lf 10671579279) (lf 10671579279)) (node (lf 121510062301381) (lf 124809065988144) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 82467399008278) (lf 7315693613) (lf 7315693613)) (lf 117656804573262))) (node (node (node (lf 79791760605869320014184452) (lf 954865381221548060) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055131685) (lf 1135009369000886330) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761367) (lf 7231862344203410636812) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 118753161773088) (lf 3244301) (lf 3244301))) (node (node (lf 3288604689) (lf 1008893184392478750) (lf 3288604689) (lf 3288604689)) (node (lf 31339772698647) (lf 1135023662652227668) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709890978005) (lf 78069084061710) (lf 123709890978005) (lf 123709890978005)) (node (lf 3318163) (lf 14764408880) (lf 3318163) (lf 3318163))) (node (node (lf 10268893333) (lf 8265096202707324796972) (lf 10268893333) (lf 10268893333)) (node (lf 127008023044291) (lf 124804904779802) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 891794094777925652) (lf 131407143297191) (lf 131407143297191)) (lf 94566926286892)) (node (node (lf 10625756950164884619280) (lf 1008905279020580916) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 43985767317574) (lf 15235530812) (lf 43985767317574) (lf 43985767317574)) (node (lf 811091) (lf 999907978994302998) (lf 811091) (lf 811091)) (lf 981902375437156438)))) (node (node (node (node (lf 155659) (lf 138546787418117) (lf 155659) (lf 155659)) (node (lf 810740302977712260) (lf 1008908577555300406) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 123159329734800) (lf 15235530972) (lf 123159329734800) (lf 123159329734800)) (node (lf 958565) (lf 747682204565684250) (lf 958565) (lf 958565))) (node (node (lf 9597722763) (lf 138546787237916) (lf 9597722763) (lf 9597722763)) (node (lf 25841342136334) (lf 954875276826361932) (lf 25841342136334) (lf 25841342136334)) (node (lf 135804116066455) (lf 7674728317161321299980) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326231) (lf 120959432949792) (lf 3326231) (lf 3326231))) (node (node (lf 14161207443) (lf 86868130119710) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504349) (lf 1022424876948422668) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008928926708973726) (lf 122060555796494) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9060335644) (lf 14764441656) (lf 9060335644) (lf 9060335644))) (node (node (lf 120409073868939) (lf 1008901980485500974) (lf 120409073868939) (lf 120409073868939)) (node (lf 14027399365) (lf 124808529051680) (lf 14027399365) (lf 14027399365)) (node (lf 128108541313192) (lf 693636808134836246) (lf 128108541313192) (lf 128108541313192)) (lf 8926298166))) (node (node (node (lf 1597579) (lf 954857684640038940) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 1008922871206674486) (lf 2751782949) (lf 2751782949)) (node (lf 14430134419) (lf 999880490532110348) (lf 14430134419) (lf 14430134419)) (node (lf 7785480280) (lf 7674737332057157451802) (lf 7785480280) (lf 7785480280))) (node (node (lf 95117487743115) (lf 1135030259721961500) (lf 95117487743115) (lf 95117487743115)) (node (lf 3959840803) (lf 9298140910026889052236) (lf 3959840803) (lf 3959840803)) (node (lf 6510288921) (lf 675618012652552206) (lf 6510288921) (lf 6510288921)) (node (lf 3309873) (lf 90163980402724) (lf 3309873) (lf 3309873))) (node (node (lf 954862087049461892) (lf 9298194927933650157598) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4765294659) (lf 124809469083662) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 8559982885914686996500) (lf 123709890961617) (lf 123709890961617)) (node (lf 138547391594524) (lf 14899970108) (lf 138547391594524) (lf 138547391594524))) (node (node (lf 33537050976269) (lf 8265096203806836424750) (lf 33537050976269) (lf 33537050976269)) (node (lf 13758980235) (lf 124805710217254) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 120956345647126) (lf 1859787) (lf 1859787)) (lf 1135009369739460666))) (node (node (node (lf 319495) (lf 1035926877187244060) (lf 319495) (lf 319495)) (node (lf 3959791659) (lf 7896125300132025040954) (lf 3959791659) (lf 3959791659)) (node (lf 121510599237781) (lf 738667307118886924) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162371) (lf 120957285204000) (lf 3162371) (lf 3162371))) (node (node (lf 711647915559436422) (lf 810734797969588254) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4279914871868140961812) (lf 138546787418190) (lf 4279914871868140961812) (lf 4279914871868140961812)) (node (lf 6107512858) (lf 747675606019473422) (lf 6107512858) (lf 6107512858)) (node (lf 3227975) (lf 1044926379994775590) (lf 3227975) (lf 3227975))) (node (node (lf 963857191810515078) (lf 837764095402262572) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7822338331541218279556) (lf 124804636344342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 4280131069392286416932) (lf 990882087907393556) (lf 4280131069392286416932) (lf 4280131069392286416932)) (node (lf 783720902088310828) (lf 1044957172629045318) (lf 783720902088310828) (lf 783720902088310828))) (node (node (lf 122606218043535) (lf 837768491972378676) (lf 122606218043535) (lf 122606218043535)) (node (lf 121510062301325) (lf 124807723647032) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 936831191234314262) (lf 16980484301) (lf 16980484301)) (lf 9060515918))) (node (node (node (lf 1646727) (lf 1035930175722176540) (lf 1646727) (lf 1646727)) (node (lf 33538393350157) (lf 954865382295502906) (lf 33538393350157) (lf 33538393350157)) (node (lf 48384350765078) (lf 76969572433932) (lf 48384350765078) (lf 48384350765078)) (node (lf 3162383) (lf 4026990624) (lf 3162383) (lf 3162383))) (node (node (lf 14026940559) (lf 837756397344473118) (lf 14026940559) (lf 14026940559)) (node (lf 3825655861) (lf 9298140915524447191126) (lf 3825655861) (lf 3825655861)) (node (lf 139103053766869) (lf 122055320535054) (lf 139103053766869) (lf 139103053766869)) (node (lf 3219847) (lf 108856349261872) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 9298122878036193493036) (lf 1269787) (lf 1269787)) (node (lf 1035945575395639430) (lf 124804905009178) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076843046387410583718) (lf 122055723286548) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1135001673023848492)) (node (node (lf 3422855203) (lf 8043735278220454035508) (lf 3422855203) (lf 3422855203)) (node (lf 53331750412365) (lf 1022435875822960708) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023669) (lf 990910675344359446) (lf 2023669) (lf 2023669)) (lf 117656804687958)))) (node (node (node (node (lf 548883) (lf 918821190502694940) (lf 548883) (lf 548883)) (node (lf 30239724199971) (lf 954875276826345526) (lf 30239724199971) (lf 30239724199971)) (node (lf 5839167571) (lf 639588116121894924) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 122056125841434) (lf 8389566549) (lf 8389566549))) (node (node (lf 10403045515) (lf 116554944118812) (lf 10403045515) (lf 10403045515)) (node (lf 131403384938639) (lf 1135019264605536332) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076770979996205891734) (lf 122060555780108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277089) (lf 122059078811680) (lf 3277089) (lf 3277089))) (node (node (lf 1220629) (lf 954849989132714014) (lf 1220629) (lf 1220629)) (node (lf 68723570860061) (lf 124809469067276) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 675621311724306452) (lf 1843297) (lf 1843297)) (node (lf 116557292929052) (lf 122060286918712) (lf 116557292929052) (lf 116557292929052))) (node (node (lf 981886983952621706) (lf 837765194913890350) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15638077641) (lf 15235530784) (lf 15638077641) (lf 15638077641)) (node (lf 892971) (lf 693636810013884438) (lf 892971) (lf 892971)) (lf 102263641718842))) (node (node (node (lf 7158066364012550996100) (lf 94564711235612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 981902372551442486) (lf 3288670245) (lf 3288670245)) (node (lf 48933972369477) (lf 675616913946230796) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056411) (lf 990906277566218266) (lf 2056411) (lf 2056411))) (node (node (lf 918813498284261508) (lf 6641602572536254922782) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 963886874261880910) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509769) (lf 7674521152677973508110) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195197) (lf 936838887815708708) (lf 3195197) (lf 3195197))) (node (node (lf 84022336846697872777953286) (lf 8264952087519248678956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624729795) (lf 1022407285298987028) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764496) (lf 81367887249428) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 783713205641134110) (lf 999907982081310788) (lf 783713205641134110) (lf 783713205641134110))) (node (node (lf 18144022421519) (lf 9298122879135705120814) (lf 18144022421519) (lf 18144022421519)) (node (lf 44535388921925) (lf 1022435873809694758) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023323630321834) (lf 999889287296352278) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 981896877879017548))) (node (node (node (lf 1368199) (lf 5234933788) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 8486421110491804434490) (lf 11745468587) (lf 11745468587)) (node (lf 134705007206549) (lf 76969840738316) (lf 134705007206549) (lf 134705007206549)) (node (lf 3178761) (lf 972868784883023904) (lf 3178761) (lf 3178761))) (node (node (lf 1187857) (lf 810734801056595998) (lf 1187857) (lf 1187857)) (node (lf 99517749035156) (lf 9298122900026426048596) (lf 99517749035156) (lf 99517749035156)) (node (lf 121510733373595) (lf 891790796242812942) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244369) (lf 972868784883204134) (lf 3244369) (lf 3244369))) (node (node (lf 3825410071) (lf 8043699245025388494892) (lf 3825410071) (lf 3825410071)) (node (lf 954875284611965060) (lf 1022424877619511318) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 57181517660198) (lf 81367887380500) (lf 57181517660198) (lf 57181517660198)) (node (lf 94567060127788) (lf 122060556337232) (lf 94567060127788) (lf 94567060127788))) (node (node (lf 18144022470681) (lf 918833285265195060) (lf 18144022470681) (lf 18144022470681)) (node (lf 130306960629901) (lf 15235514424) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040902830) (lf 1044917583901818902) (lf 16040902830) (lf 16040902830)) (lf 981901273039798277))) (node (node (node (lf 1253521) (lf 963882476215304220) (lf 1253521) (lf 1253521)) (node (lf 3984766962290204688396) (lf 8486466146488078221370) (lf 3984766962290204688396) (lf 3984766962290204688396)) (node (lf 122610110881991) (lf 972854491231944716) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326223) (lf 14898626592) (lf 3326223) (lf 3326223))) (node (node (lf 1543675923) (lf 8264979101420431556638) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1035947767908565082) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 1044913185855307790) (lf 139103322218701) (lf 139103322218701)) (node (lf 94560953008133) (lf 14898659376) (lf 94560953008133) (lf 94560953008133))) (node (node (lf 50031738724379) (lf 1008900881242652716) (lf 50031738724379) (lf 50031738724379)) (node (lf 5973286983) (lf 1022435873004388378) (lf 5973286983) (lf 5973286983)) (node (lf 7047274597) (lf 7969876226739257507860) (lf 7047274597) (lf 7047274597)) (lf 837765197128482862)) (node (node (lf 12013838499) (lf 9298122882434240004148) (lf 12013838499) (lf 12013838499)) (node (lf 53331750412305) (lf 1022431477910601798) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056439) (lf 1044957169407819798) (lf 2056439) (lf 2056439)) (lf 1135024762163740679)))) (node (node (node (node (lf 1204357) (lf 1008893184392282140) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 112156897542198) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107586627) (lf 5682263784414951669772) (lf 6107586627) (lf 6107586627)) (node (lf 7852433461) (lf 122056125906970) (lf 7852433461) (lf 7852433461))) (node (node (lf 13624369291) (lf 1035945568885194780) (lf 13624369291) (lf 13624369291)) (node (lf 3288719401) (lf 954875277900152908) (lf 3288719401) (lf 3288719401)) (node (lf 53332287348821) (lf 666610813934665742) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309861) (lf 1044949469739221024) (lf 3309861) (lf 3309861))) (node (node (lf 83418980732527781374738436) (lf 9298122870339612098590) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723570745373) (lf 124804099473422) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510215200) (lf 693635708623208468) (lf 6510215200) (lf 6510215200)) (node (lf 123151744991239) (lf 972885277557686332) (lf 123151744991239) (lf 123151744991239))) (node (node (lf 18143888236557) (lf 8043699246124900122670) (lf 18143888236557) (lf 18143888236557)) (node (lf 6107537483) (lf 124805576065060) (lf 6107537483) (lf 6107537483)) (node (lf 59380205174826) (lf 999883789738131478) (lf 59380205174826) (lf 59380205174826)) (lf 981886982274367546))) (node (node (node (lf 565253) (lf 1008901980485435420) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 1008926169741606966) (lf 7046832169) (lf 7046832169)) (node (lf 522465940991524932) (lf 693631310576697356) (lf 522465940991524932) (lf 522465940991524932)) (node (lf 68727262249020) (lf 999917874867535898) (lf 68727262249020) (lf 68727262249020))) (node (node (lf 25840603766799) (lf 7822194193255813709854) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 1135023662652096590) (lf 1482805) (lf 1482805)) (node (lf 8265118743802991411352) (lf 6125012664882062114830) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3350935) (lf 936838887815741476) (lf 3350935) (lf 3350935))) (node (node (lf 87421443301523) (lf 918828887084285996) (lf 87421443301523) (lf 87421443301523)) (node (lf 55531042021443) (lf 124804502355988) (lf 55531042021443) (lf 55531042021443)) (node (lf 811075) (lf 972858889278324756) (lf 811075) (lf 811075)) (node (lf 918821194462494750) (lf 8560226106682844512324) (lf 918821194462494750) (lf 918821194462494750))) (node (node (lf 17594266599438) (lf 1008901980754280494) (lf 17594266599438) (lf 17594266599438)) (node (lf 486431095920295948) (lf 15234203696) (lf 486431095920295948) (lf 486431095920295948)) (node (lf 893005) (lf 990883187553255446) (lf 893005) (lf 893005)) (lf 1135019264605519879))) (node (node (node (lf 598033) (lf 6711328796) (lf 598033) (lf 598033)) (node (lf 12550758563) (lf 981886979388588090) (lf 12550758563) (lf 12550758563)) (node (lf 9003002018649834406036) (lf 120955674558476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293449) (lf 3758489632) (lf 3293449) (lf 3293449))) (node (node (lf 5435957263) (lf 86866653528094) (lf 5435957263) (lf 5435957263)) (node (lf 1098977826827436180) (lf 1008922871475208276) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675162) (lf 1044913185855111182) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211609) (lf 122060555993126) (lf 3211609) (lf 3211609))) (node (node (lf 5972893717) (lf 981879282807193644) (lf 5972893717) (lf 5972893717)) (node (lf 98530627489893313900199942) (lf 138003474464790) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288199) (lf 936830091722686484) (lf 135805324288199) (lf 135805324288199)) (node (lf 954857687928700972) (lf 1044956074325377112) (lf 954857687928700972) (lf 954857687928700972))) (node (node (lf 10625473221738958618640) (lf 9298077846437966217268) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8707854109071898132620) (lf 124808529051708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7248609328) (lf 122055857504278) (lf 7248609328) (lf 7248609328)) (lf 1135023662652096517))) (node (node (node (lf 1646745) (lf 1035940071326973980) (lf 1646745) (lf 1646745)) (node (lf 129753983303844) (lf 8486484160886587736122) (lf 129753983303844) (lf 129753983303844)) (node (lf 119311441649815) (lf 972854491232010252) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277077) (lf 114354578489376) (lf 3277077) (lf 3277077))) (node (node (lf 1812127763) (lf 7896125284738862252062) (lf 1812127763) (lf 1812127763)) (node (lf 32989308600346) (lf 1135033558256894052) (lf 32989308600346) (lf 32989308600346)) (node (lf 1135030266232520908) (lf 122055320633358) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 98965106622492) (lf 1044942872669356080) (lf 98965106622492) (lf 98965106622492))) (node (node (lf 50031738707987) (lf 6862999539014284247086) (lf 50031738707987) (lf 50031738707987)) (node (lf 7047028805) (lf 124805575901216) (lf 7047028805) (lf 7047028805)) (node (lf 7047258185) (lf 999913476418306068) (lf 7047258185) (lf 7047258185)) (lf 837768495663366196)) (node (node (lf 55528894341157) (lf 1008905279289163828) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436448785) (lf 1044959921408114758) (lf 5436448785) (lf 5436448785)) (node (lf 2056419) (lf 84666422132762) (lf 2056419) (lf 2056419)) (lf 1135026961187028999))))))
set_option maxRecDepth 524288 in
private def p27118 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd821b1c05106c50d7e028835e8aaf14f42ab401b8dd2006a363c6e90d8d1a9637486a48cd31ba433446ad8dd21ab233ac6e90ce91b4637486d88d9f1ba436846518dd61942362c6eb0d891a8e37586a28d131bac344467d8dd619f2364c6eb0d9d1afe35f86c88da71afc37246c38d7e1b6a35ec6bf0da51ade37386bc8d5f1b9c35746a78dce1a9a34fc6e70d3d1a8637786c28cc31bbc35b464f8dda193a32fc6ed0d41019e33080668cb3197c03346578cb2019a329c65700cd006e329801a8cab195400d46518ca2006a82dc17704a20bfa82cc17d05fa17ac17f90578b3a13422a6c53b0a99153e29d854ea0930164824504780a6411a80ec05520393f2e1218fca9f9b015c7e64f678c6a3d9a7e4c0591f913f8e12d8fe2898301542604fdf8c6e3f7a7e2c6371f893ee61218fb89f57010c7d5422380ae088a112c0570449089e02b82268457015c115436d80b20db21b7c05906dd0dae02c836a86d301641b4422980ae08a2106c0450419138631b84e089bf18dc26f44e58c6e139226ec63709b9138e31b84e28b1318dc2c44f7f89e23dfa05cc041017102de02080b68677151419d412f808604ba096c043025904ae021812a81a3014c06840d580a603522b8c5430ae1052602a8148829701540a5414f80aa053a0a6c0550299034e02980d2819b014c06640cf80a6033a05dc0410175051e02a81468263010c098456f8a8615ba2b6c5430ad915ae2a1856a8ad3150c2b4420b808a082a107c045041d0846022821086a3011c1a8434f808e0d3a1aac04706a90d4e023835286af011c1ab430b8c720c2a324c6350c91412e029904a9ecb18dc7b2503d808a40f2805c63720153fbe02b8fee9f67011c7d9464f8c9e006a82ac0cd0132026c2db505389a6065219cc36d0a8a0ce430450518b62098412f8609085b10b42178036a09f16c42d780a11fc141367668ee505ce371a825c0ef208d412619b836aa08f026c067504580b2124a821c5470b62083c14050418846118281fc19d0352312a69dcd890352325a64ecd3d193a0f9469d503d80da009c107503b9c0e36bc0dc8cdaa073008c0128192a06f14f410c8556a06b18542e1863e9c1b0e8c7b4435d86ba2ff26a8ce0d1aa20674728503388361332818cc4518ae068c6ff4c45833a06a4622447388e61822817c4150bd940b61178bbaa047408c033502b80ce408c056465b8dd6196c033501780ce405c10046dd8dba1a163768684a0530f94813c46b0f8d40960f09019a0321a2236fc6df0cf71bbc33d50238cca1962810c69503d1407e07b8138a03b05a40a346e18dd61b8280dc6910cdf1bb433750198dd61a52332c6ef0cc9200e40188050105405e34d86588cbb019c32e86e28d3b1b8437586d6832f1bac34e4195832e00ac0ca50159ed2185c809c5950c79119611b820088bb11742f98464a023076428f500f86720ccc22d4589884a1622806c17d099d402e2d7860309c5402609a82eca00f0d742aa50058bea0ae422d834b006d400e2e680a51f1140061c980829ecb0eb421284ed09c53d8e31c8f6306163d9415c82bb1fd13ffe34b8ffd8cba019a7b1c6390b6a097c1308f628d631bac35846b58dce1ad27fdc41b08dd3fd62598ff49ff3158c2c64fe78c72181c15c82bb1fce13927fbc3f10bc13f6e1cf85c91fb53fd621184949f0f18e40c783b31f0e3fce31c8261031e0c2a7f8c4cf099a16542f1863c8983042c0a744bd8c42117a24cc4bd00fe1302213c427085200da249c4990bf6124a2acc53d0ab13fbe2a1854704493fb62e48feb8c7a3f661d18fd89fd30ecc7f3c3b1006d0ebe1d783ab006d3f9601981929fc7174413f4fe18a8a151c01b4fdf8856142c2724fdd8b820fc41ce80a507793eb62e98fac9fb718f47ecc5e309953f5e15582fa9fab030c09a81c09fa709442074fd18b7a18f27e7c0d501a600ac03b81489f9b088c2ea82269f97015c11185d51f251976374865c9f930ccc1b542e1808a090c0f9820e85af0b5c2fa82e09f8f19ec37786929f8b10ac26f4fc381c2077a7e0c109020e18227dfc38908193ef62fe8607092111c623884790c113a967de8ea507063a627dec38507023a7a7ddc5430ace16da7dcc1f304193ede16b82470b193ed616d862506a53ece2a283509f63090c13f4e899d120dd41b98e8a9d133a4c1bd8e889f5f2e341ba8b8e9f5b18e412d85b69f5704140954fa9847a0bd27d3c19103260c2426d85b69f4b095c2e983ad0b6d3e8e24484830c113e861c484109f3f01641c680829f3b044c020812d1f3710940c94f99816a02dc7cbc5d304fd3e561cb858e816b010405a469b8dde1a6a7c9c24300ae07cc11346cb8dda1b2a7c8c25b04fd3e3e03b84be9f1b06140c480369f1710ac31b84e507620daa207c2ab06051026204807b081d3e261f7839d07793e1e30384e49ec33d842724f8587de147a7c1c5d105050b7e15982de9f0318dc1d684e29eff18d42e783ad0c9217cc2714f7d82e20c4c12782fe9ef705f418141bb826a06ea7bcc6190b960c6c31f4f7782e219042f282fc9eeb0fbc28d4f738726163a36ac66f0dda1b527b8c1d90a393dbe1cf85cd1eda179c2654f6d849a167a7b5c60d0b9218fa7b4c41909953d9e31086489ecb138c303830a9ec7138c7b0c431086600da2c4c4ef09b9161e2c380810b11) (q (ReplayFast.packedGroup 6 0x44128e2c3a3099d123e1c6848e8cbb197425851c3820604aa7fcc38b0985123e1228ff8890f121c2478608a3831a540f34f998206059c0a5499b8ae2421c2b4434b87fa0fd44cd40219eca13b401082b30c0e17d47cc834b08c646fe0b58faaa31b183c8c651bd99163b141368ef6a377129c28e51b9875a13a42704fe78c0e3f9a12fc5b504be098437751b7875a13728dac1cb0a2143a62a1862921d146ce23083d308bd43a621190e8a00f14f480351b18062088a7f3c4e507663f9a8d7c207232140863148490907b196c810483ba316210c41d883c908313e47b3483b8c9620fc2dc85cf107621041fe9198a35b13bc7b351a9875a3f7a8d3c5051f89467e2829064907b192c41f883d10760ff42df91a70bb91aa607182a3014e1994354483d8c9620fc8cf91a91ece20f28d5c57d0c5d46a6325883f233e13e441ec83d094e18bc8d3c57d108146962f682cf087218ca8d1c6290ad110fe316843ea343125409982eaa33f183c420519d8b7e0ff42ee519b849e0bea8ccc57d0bb942563039177212a0c2a8cbc54d03fa0b628cac5fd05b1464e2828490a3230acc16c518f8afa15328c6c57d0a95462e2de90cca3130a1c141820704ba00da321c3170c85461e30c83110c7d46161fe851aa307185c31e4141806200ac0a0910ca303036c0da81dea2ff052c35ec10f021a182200bc017001e0f94063835f0cef1af433b517d83220c94066517b88760f8e07b812087b70f8c2d283daa2f30f5c1e285b6a2ef0ae412f830aa2eb047417a86b50d0145561b9832f023e45541a2517381c200e40ad81230cfe19a47fe8009015145c601c80e50ca545be1e48350a2db157c23e836ca2d7038401c804d01ee195c33d91698352047a8b3c0f9033a047a8b2c6bd0d1d458e21d832f06891afe028804d1bcd19b61a286bf0cd9458603e84c4a2bf0f3c209515d826e005410d506d875a41b28adc5ef0bf6117a8acc5a10b560f7a8abc5d321b5455635f8682a2a7020403c8410a2a3042c80e514f86f2196a8a6c5a50b6a09fa8a5c5d107a3188c32443c187820f442db5149847200f402681571ff9451e0af80f708d604ea8a2c5350989450e0888608a28303dc08f513f83ee083a16ac24700623f0416a820ea27b090c111466b88a604b2055c52f098d018e33380aa80bf018c02f806504021a7c340866b2277047400780a6a273157c2c6513788ce12fa89ac105025944ce077840ca263122c1b4512f812202da896c07d0b2144ae29a840aa2530ccc1a95127889e04b2892c077098911462288352a247023c07680cea24317a417d511f8126447607880b6843f07b410f85510b1940060239000a23718942138460a233037406d8e64a22f022c063511581d2037c6685113807600fc01e8d48994700ec01f8ca2a2230e04603510f8d3e1962783ce691e0e1464781510d885a12527dac3871f69442e0f68200a2132d2c1658baca20f1914310835307b13e9e10b8fa6a20b05ac09851038bea0c2a880c2bb061543fe24f811b21fb105c22050fb8cf61a1a87cc091032543de04b8192a1eb1834320446f882e11ba2a7c5c50a9d43ce334867ea1e30e7c1df50ef82160522876c5c30c7943ae15382eaa183093486050e98c4a1822873c077025943960fe854ca1c70e642c850e183fe18742a650df854e17b286ec2570505436e12b85b6a1b305cc86bc4190999153e1a1854ea1ab414418550d38c521822868c5990995433e0478036a19b183431e446f826a128423750cb894210fa864c167028d431e314856aa18b0c74861c6190c814306061828c9fff3ffc0ef50bf8cb619ca85ec08100fa131a85dc33308c142e630685c8a16f16d414150b585560bf2859c169029942c603d8350a15f0e1c1a850ad8846117a855c62505b542a61a5845aa14f01dc20950a582e20bf2851c2b305b542866f881b71a19427e03b84c69f3310947b284ed031e3e6284ec2b30c110b0e2f68441058618ca84dc60d202542662e186150c79425e04c80d4a12b09842135093840e09fa832c3ad20c9404e80984caa123109422d508f86660da2846c2450b21422e211845aa1130d4422d5087848a088a842c6170b91420e1a290818d7e019a83fc60f0a9541f604b80cca0f700cc1b550798c1e15dc31846af8d5e196283bc09701a941d67e0812aa00b17148025073827641c63428652a0df025c067506d89da41ae21284dc8b93172431e506981de034a833c41b073e132a832c4e909b9418e27c8352a0c30e8c265505f8216051a82ec611094e18ba82ac39f099d40ae282901f88561372802c3430a953f3e251862e9f6b0ccc1b64fa78c9e194a7cec4a10c5d3da61cf8f689f330aec8024f8b83963e9a7bbc03920553d860238fb4988b014c82a46ef8c6e3d82376c0411f311bae02c8f8a8dd30c5c7bb46e783563112372c04d203d155629e855488cb00f423246db80aa3f3a36cc0911f39152e29d854a823b00ec08e4203807a080a102c03d0409080601e8200868f00fc1a34345807e0d121a4c03f069102ae01c80aa814f00e405340a9807202a2056c039015904ee026813a8273013409c413d809a04f209bc04d026d048601d8120818b012c06240c78096031a064c04b01910876027821c843f013c10f421b809e086a091c03b024508860278220823f00ec08f436180a2) (ReplayFast.packedGroup 6 0x2a2944c08901514a1e1ba835ea04b05540d9902502714a1621284e2a5070e2c1b452818a563bda93fc1c9224549f60d881b724f7448c6745279811e03b405b5277848e3e7a93ac42509bd49ce04886eca4e30414893514f80a2453a937c01f004a020a936c1f70579007600e8023010549ae7e0812ca1df0714877513b8cca44ea934c04d03663ffa933c04d02a6194c3308685086a44dc09d5265866a0d42931c39524c311dc1b4525f87a611341a7525d80a20cbc841516782b6459a049c093012a16da877c47b21dd12fe1ca816908f612fa92dc03b03d21a4c34a867b0cb6002c08f525987260d4a92bc3e5018d198601d8660a4ab00ec0af83810cc1494e197855306c119ae082866aa1df05a4877525181da02d2366c373065e0d7c1a286a10d991b061b8807b0d82458c1da80b6a49f0714877524d88d604e2925c0f905920472924c38d0ac64122923c3930b21491632c86b58d6a0bd236fc11f0dbe12c2921c02f01a1449e0b591269f1f01ec7c75241845e07b410251c181ce47027e3c1e11f8e047a847c387211d48fe01f837d1ff948f61c783c708aa0d3a60fc08b01891b9e3738c1f0342309a91bc623041d2ce659c81ad03422c0a91ac5b10a8e482c05b8079246d48c62358b64a45f2dd40d09228a45b16c4142920b207a02c47f05223812e3f825bacb770a322dd2906cbe903422df28e6d21b23992e7e28c8bd4966f2cdc5cf8bcd05962cf28efc44f1741460659a815f1721457e2bc8ae4a05b0b1c0ae811c9f63150c2bc8a029737488c5fa837b180d2cee5cd902d17591ac60b1815b168919867fe867f023d0d762e885b104ca18ec8ef92270d620d7491f827f167648b40b0923524062f2c5be823d01ce2d0c5b28fb106461aec33086ad0d260a8c8c081df05122cc40d88fb381da023c0664fb1857e0b1c8e18b4a968705842a180ff0366077c3488685026e0b9c7c98bba967717442f88649168606848af8b3a96872df45b585db22be2dd259dd23d17d12ce65b7819f16190d762d885d1050617442d8835d1f6201f403c806d0a8a17c432486b1244e477c14285f90c06150c132863b012244bc8e78fe109ee13e41e7810b098e2d0c59d836b092e2ce4906922f035648c45e6435d8ba217c432486b11f6601a4035923f225e13dc27c84f1079e131c81c81cb06b948fe2e8920b8b620a0a1aed20b06b93ece2e88fb2a46706b49198b18a4772f340d68b0a850b011402082848d63174403780811f661ac291ad20317d148ce3168b129f6716c430285470be20a0c13f91cf24651ac603f807b244e477c2e885f10c9216c43588b330e520a0c91a81a116fa2dac91d80b7005604b42278fb2a4770f3c2ed8b74a46b01ec5f48bbf246a02dc1e7923aa46b01fc015812d089e18b45f04fb38c5a2dda394cbcd03422db2358c5b106e2020491391df0ba217c432485430a8e099431d827f1f66083c15f922d02c2480c5f48bf5179600fc11e80e706461ae435d86b10cb61ab47d48729206e0a8a916d20317b5477e2e885f10c9248b429892352472181416d85b10a8e0a0c13f91e9041e01e403e84c7108244bc8ef523d977e48ee2ed8bdea3bf18142f882db170e2e245cc8b67166a069416391dea47305ac22784c6a46f083c13f5235a45a0e541cc9214a0c7418c1a8523385b6083a7d9c5b10c0a151c2a285f1050609fc1e9921f1f660b6c040820ea463150c2c382c70c5a2fa2917cbd517c20b1c5a2522d8a86161c5c38b3f17212e860b3810302592cfe3168b98966f2e8459f82c5166d2e8616382c9174148ae03e82090261457e299915ea4532f7c28c8be0a44f150c2c35225879e02da5cdc23b046a2e6a911c38306fe2fb2910c1ed202d2cce91081ab03422cca910cb3f033a2dba89dc67b227521fe43f857710f9487e22a83d306a948461e78408a41b480c24c9211112a22742508c0c96032c0458681a9167d2c060d58b0096732ebc5a18b391676013c90692030356176c5df520d82b600ec0748bff241a0dd490ec6b70cb1486e0118069016d48669018b7ca42f47d4096520f980e14646064bb182ee2bd259ccbb11776483c59c4b23809e012c591521597322e3c2ed8b84a427023c0684b01835a2c02908d207168614645f0920f18192ebe5d78bcb04622eea5d7c23f046a2eba906d20d17d147961c591e496772d2c2ed8b3a96872f7c6038b43241f06ac901520d83560c8a905cb972413301428c8c0aa40f2d1428c8b42a40b0a2c59851998b764662901c54323fd1b7609c86dd09614806082812ea3ff15e42be88b0a3fb3eac03591cea387059c8e148ad8a8622b42bb88aaa3f72f5c3168c08a3f315e48fbc57d15f947d601580b6a3e7055409c51f180a201345ac51ef816e00ac09551ed8bf2180c2a1854506d6125a8f5cc030a3230228f4c54723cf091c10750438a8a11341a9407180e201e40789042a3cb150c2a2847706d9478e1e391e1871e0d428e7c043239d477e2a1884f0aea21328eec38f01e20f2c20951db962a06a45a351d997262c540d4819f168e46fc5bc515f81e2457a8e0c65b2381475e35782a2a3ab03c42054189831206147f0435d8bf2180c2a1805500b2201c24d87ed06ba1f2a8e9cb8716fe0b2459a51d197fa302c2358b60a39f04148e6c0911fc1472e2a191c980fe01f42c551c7889e))) (q (q (ReplayFast.packedGroup 6 0x355c0308c7103ba03041da810f01ea0174330837100663bcc2618eed069e113477a44c380660dcc1bd92971ddd0a1e1a88eec8183043c07a805d0cc20dc408f867f0cd200ac0198bbf178202a40098089010e384c674810b022604446e3860901823bcc8b68eef06ea3bc407781c7019d030607a805d0cc20dc408f803b00660304777855f06d507766ab8033086a0774779843b2541077621a806100ca3abc6ab8ef5073207746e38169098507760a9803b01ea398407081dd023a0b2477241dd809a0e6402e80330cfe3ff49308eef06e60dd47768ef1078e0d3a030c0651aae077408c84350076017407a802b006639840ce81a91c2631c477a810b0d1e371c026806124fa0a1c779925f1dda1b04778837b1ffa1a5c34591f308ce126428b92a48d8303c41e7911f0dd90a1e21d928f07a63bb20eecd570076017407a802b0d8204fc6e381531cc206740d48e1318e23bd493e82871de60774777868f0da60e041be8ef11dda0f1c88e46d382a6013401d805d01ea00cc7fe86970d1647cc23392ab25491a3e06b80e9225e0f3c77841dd809a0ddc235924d0d161a3c7fe86d303ba12c2143ce6124fa054c026803b00ba03d4015803324be3bb49308eef06e60a1c05b807701ae3ff4940868b098a119c8f9428786e60ed41e7925d01d23bc2060c377018109f613e85a7050d1b060308dc7027f042c94d8e1280c30e64779815f07263bb41c68eef065e0e5c778837100f603d4015846b00c21b2c3429287249a0f94855406580ca3982087c03122f1019636080651b8e042c709810f1aae01740188033033a04fc776839324b20d447b08435041e0ed415f862522e646cc638413f9aae01946e3810b1c2606740ad86c100ba03d4012801f00624a8c7e38ef1072e020c0b4813f1de610ec8bc866101c2036c93d8c70a2f301440278eef255e3b327e3d2a30d8201946e3810b1c26355c0748fc71de605a41cc91789f8f03a40ce815b00ba03d4015843b0a3219847e3804b21554a8e6ab80651b8e042c709819d02b61b0402e80f5006601ec03b80d722f23bcc21d866100a23bbc8988ef6a2f3355c0328dc70216384c0ce815b0d82017407a9179086a4a0433084c500a211fc777517980ca371c261c4c31f6f11ec77b40ab88763bcc0558ef48d8301946e38033177e2f041b891791dde1b04776837d1de611fc1b4406580662efc5e080651dde1b047768fb706fa0dec77992979de2498e9318ef69f6f01947778fb724c30e3489cc03324c23bda7dbcef317822efc0328eef0d823bb41c68d5702a60134099803b00ba03d4018820f057e0adc8bd86790cfe1a1432f8ffd01ae3edc16d85510ac617cc766904d022a04dc11081b1017e4aa288dc02b004a007c018911a8d830e340158025003e00c40199259084e083c15b862522721822032cd5702a6013401d805d01ea00ac012801f006200cc8bc86c11de60194776839324b20d4421a8427041e0afc312812108be46cc33f83c718e23ff48b8c0e51de101960a9803b00620cbc03280c188d6013402e80f5005619e433f86cb0d0a3ff41af924d01ae0304855c1b1252d1b068bc86c11aae054c026803b00ba00c41cc8f611dda0cbc94c86530d96083c85582b71f6e15448b88362a53304cc018904d1cc2088c06d9298a2f30ddc1b98ef31ec23bb2360c0310d82083a8a3c3cf1de91b0615b8d570d823bcc7b08eed065e0e640a980f521563edc2a8914722e3119c95c5147827645941b14f61873200c4019820f056e3d82360c15301ea00c401991470d0e19ec3608eed24b210d410782bf02411b068a386870cf6054c032d2a322f501860a9804d00ba00ac1cb83931de23bb48b886c118e10176018822d00ba371c772823904823abc77c9179071a0e641c98eef1de63bb40328d5700c24a8e15f820e80cb3b941208ef904723abc1198ecd045a00c45df8bc100c945e677282411df208e475782331d9a08b40188bbf178245e4032c06505a945e68bc80331dca090477c92a324b23bb46ab82331d9a01746e382bf056e0b6c7db85ef0be6188c2b181151dde018477992b909363bd429892a6a5734a0424c52a3a2f242ae15b90aaa2f300c477282391d5e08b4107468384f245e405b40658ac2089a030c46b00ca01848bd843b0cf219fc34186cb0d8e1b4c95184b0a56f31c495ac3d31de94ace01580b4a56306c49489296a55f158c11352ad88ce0da2955c5191de20e241b452a9a0de33a2953c4d309f94a960f481e7035249f46385019a032079a951c065045a0cbc1af8363068a15441f7858d072e3bc2950d2591dd94a7e1cc929da50213128aac3d3016d017677281031aae042c7098061045a03d40188033177e2f04119823904823b347578ef9044e158c2b08eef0d7a0b8431292591dda4a7403f81691de6398421d819d22aa0ed402e529d84823be4116803104663b3411385631dde00cc11c8eaf177e2f042b086bd05c2189492c8eed065e0afc2a881031aae019403080f5253a3bcc21d81210cf21b2c1b18467029a074477b529d84823be411690e2a53706747305299852a33a294bc0cf19d14a561da83b9016e31c2949c2271d9901760af8033251e03d408f867b0d2601740f485170a3210247785291836e06d46e3810b1c254a3e21a843b069e3bb2946c333070e0d3a945c0e50772) (ReplayFast.packedGroup 6 0x451c638400780ba03d40198019020a040c7098dc7009a39840d98155000e3bc42618ce901b60194779801f01e231c401c810f1dde1a0c8f9868b1ffa0dcc0568eec8d07119c77b85291f1e113c77a410f800e3bc40328ef30066498a032c6831cc2130c67480db000e3bc400c81031b8e05540828e130366013402e80f50066043c7778ef5247a3bb491f868b00c9043e73084c319d2036c00c81031b8e05540828e130366013402e80f5249a1a2c91f810f1dd91a0e73084c319d2036c0038ef10032040c6e38155020a384c0d9804d00ba03d41c48395071e3bbc7798eed249a48fc34544c3800e3bc407784c318e2451c93c44c38032001c778801f1de6043c77681031b8e39840aa81051c2606cc026805d01ea00cc070819f0986078491f868b0272493423392ab1ddd007e012801f02d60e5404144c3821e3bb401f80190206371c7308155009a017434a86970cb648fc1b88ef302d649ba087c0071de2006401980ada47a3bd2003ce610032040c6e381051c260424083805d005600cc1a383c718e2130c01f8eed000e03b406440078986001c0568ef9006600640838109068e398407481031b8e041470981b3006233a43418eef097e0f9433986c9021e0d82341c4c3007e3bb400c8033070e1a0c1a784551de91a0e261803f1dda017400c81051c26040c6e38e610066041c0848347078e4ada261c0330032041c08483471cc203a40818dc702aa041470981b3009a017407a86531ffa1a1434b813908ce130c777836907163bcc28c81e68cbf0e2c04144c38032040c6e38e61020a384c0d9866f00ba00cc0838109068e0f1c63880e91dee12fc67481d3224512fe0459256815b00cc00c810702120d1c73080e90206371c0aa81051c2606cc026805d01ea12fc3298685015a04e47778467249a3bcc0b5929e897f00640188033007e00f47768eaf24b2049c10740ad871a03d400c81051c26040c6e38e61006605540d980ac868f0dc41c183751df20d1c77743c7833e00e4074815524d10d1e5df8bc106f60e047768ef308a245b43044287876a4a22030c0511079006600c8ef900c23bcc3168ee484430f1c77a410f8aa2154c94940c9a2aa3bd2056c68500cb4ab409c406180c23bbc1c5913880c3398403080191df2355c01d805d01ea00ac028837900ca3bc41ca821f015a371c0b4926f01ae453c3308695086a032425f8ef6815b00ac6ab8e6100ca3bc410f806100323be402e80f500622efc5e0813f015a035c070929901b631c409b8ce90d1a1a1c77286a70cf6047415f82c91d5e082c13c92130512088414b810e84430e541e0912a815b39840328ef1027e00ac6ab821f015904fe0d8813e843f06a46388ef503bb03c4912413f80564a4467480c181de033a032c0c100c9043e7668553044103060d88d571cc203a477b80ad033a072c70940ad80a2017400c8ef906f201846ab803b1ffe3982032c05100ba006477c837900c2355c01d8e6101d23ff433f914f0cce03d401980c100fe01dc772810f1dda04fc33080ad086a019209fc1a9027d02b673080e900c2355c07a80310066047415f82c91d5e082c13280ad027f31c492f8ef4821f355c01d805100323be41bc805d00c203a432b86a10056043a060cd570076014400c8ef906f201740308e6101d2195c350802b018249bc1c88eed021f0cbc94a834700a2017400c8ef906f201846ab803b01d23ff433f86530d9603d40158031177e2f042a48eaf041e083415f811d035231c477a91230d0633a41f28fcd24a63b32060c05d00323be40308d5700763984074914f0d2a01ec060851701924a946e340c98a2e39840308d57027e07a2060c05100ba006477c837900c2355c73080e901ea03046e3813f0cc210d426340c180a2017400c8ef906f201846ab803b1cc203a47fe867f0ca61a140648e1301823bda064c1b322ce1b9421a91368183355c0308e6100323be41bc80e900a200ec02e86530d0a453c34a8e6101d201846ab803b00ba03d401892a51dea414c1928223018204dc0ec9266818304cc8264065876a0d3a030c2871aad00666ab82870182043c03080651d5e355c01d805d01ea009400f80191de60e6473080c901064a7406b80ed01e2119c6748ef1252207743728dc7021611fc7098eef01160dd485f925683bb1a1c342867b0d22047c0f084350a2e131a064ce610732043c01d805d01ea00c40b48dc71dca0b2408e86790cfe19bc342865f24c23bbc0ee821f2532088c7fe8289052a33a494880c906b61b9210fc0f5023a19e43428e6124fa04da0eececd209a087a00cc0c1021e01846ab805d01ea00cc0ee811f0cf219fc32f86c709861a3c1da92b51dda0df491f9163068a3bbc00c838d091e16347668551043a0a2473080db242633a2347cd5700c2043c060803303ba130c8fa4397872e1642261c05d01ea035c07892551de1077621a843b1dda3bd41c983d3069d03066ab8061021e31c40ee80c109863bcc0af868f0b211b061b48eee8d1f017407a8371072e45c433044c380660e642288eed0986371c0a9805d24c23984777837322d5130e1cc810f00ba03d4012801f02d2020c06b82870cc20dcc777847f253903066ab80c1050f057477240c198e203040708e60818331c40ee806101ea355c087805d006619841b880c1076a130c1be82868987)) (q (ReplayFast.packedGroup 6 0x18bc21b911e8d4b0674220421b84361a9434552d5810208927f3c1731fcd4b4e1cf83bca34b0a9c8d2428d836a132c2ce828c87ff0ffc2f052d19e5e14cc79452cf9d4e14cc74e501ba0360782966c03b007e110a965c5790c6147d603b91f4a5933f0409746a187e21a82963c3b30762343401b820705b14b1600d868aa58718a48244f9d8c223e7293ec61124f9432e20b90caa583001c0ce81a91c2631c495fc09103314af673d81a91ac94aee015812ca57303a4812512d80fe44b2110c2210a0e492a95bc3f10bb9495e2b592570ae1195634f8654a56b128422052b18496167a8d2c61123494abe1c8834ea55b0114020827ca55705c40be88a8a55300bc0198190a54f16fc2dd8ab4833700cc0cd52a58686447a676ce6919da06dc6e54277814a173413b52a39ada32240d48e82a54306bc741529f9bbe4a760db8cfe99eb39dc67a8dd4a53706946fe529984b60acc18552978af222d27f3c41907ab0e8c26842198432498a12fc25f1fce0c2a1e1c3c307aa16da618c1ab035a30c28c7c5bb231d4a561cf84d0a527024c05b5291a33e064a947c39106a51146228830aa50f33f474181b71bb91b0e3618e609fcb00bc7f24335866a0d3a940cdfb034e314a361cc71033e384a033c0670d86101293ec4a10c6549ee02c8367006d49a607881cea4cf01ec068523fa47e13727decfbd203a126a931c5790aad49862e08276a4bf10642f6525d873e167a92dc41b09953e3e04880b889ef13dc7c750e58afa183c2dd90e504fd495e1c68590a32b17bc8ca509384b2424a92ac54d04d6177a929d07701aa0264185414982060522928c14d02ce0b6a7f4c607056e3fa427244e189be1384219924d876600da925c431076213727d6c3ad1f5948fe30185b6851f489414f82a1247e013c025828ea48f0c5c18a882ea47f447c912857d245a18bc0b2923f0d663ea291ec1731fe148d68e69176a45b15f431852258b7615f42ef5213871a0da2905c0c30379467e215919ea39b00b40188192a33709442cf518d8c3a45ee2be9170a2f316f430c857d0a9a18c4162863ea2eb15d481b50a585520c3c852517385520c348cd515f8afa457a8b8c2ef0c6145be0ad925aa1ab18e486a516d8b7a18fa5e0c53317811b4e21186d28d6b08e435a516b82ba45d2883c5cf220d414631c90508673016419c516980ee44d2812c0ff2049458e2e9922ca2a7168c91a401781be005a0a0c0730281451e0aa916aa193040c86451438556466a766c15d1d9945060ae924a897f037c25f513d81be495a110c3b1044144e602091cca26f056c8b4513182b245ea0a5c169029544ae1c7916ea237049c88d466b82d619aa894c247248d44961c8925ea21708bc88540718b4601c288fc5bb231944762d1920aa2330e24898511581be446285fc0eb22291b960a986e4a15f023c92850ab870e44a284ec0ed2425410e1c890429083173c4205049871241227e5c1f31f953f261c38fc89f7301147dc4cf5836e33d2686c2b71a1941be0d48d5c8dbf057c36f505382ee133a826c5bb15bd407e2cb82fa87d7030c147859d07d5052e240814a9f8f0e0407586529f6f03c405d4f8f8b9e1922225c44b08b218227b0c6290add3d2e02681590cb53be60778eef839241ba1abc39306ad3bb60b2865a8d8b00fc362865b001a0d1236ac6d508093b3616481229d5f03c41e7912e983f06d460f4dc78b4216b413f409d813e02742db4d0d856a00da674c1f322792f0620484f90c991b4e8ad845d215e125a364c6ef031a00da360c63921391a861ce83ba8d1f0e241b5468388ba116c3128faa898701ec89244518b4e192202ec05d07b10f0618a886a868f15141a942878bde17f416d4221805e00cc218819109c5087e18782fc839f024405a413f8186343208fc60d0c7d044e6868f5307ca3d2a02ec5d3016a0f6a00fc50b203d00660a99140800f001c00c8eef003e371c2458ef6800f00cc00380810d82006600f8dc7000e01f40408033177e2f0400c837706e63bcc7768451253a120435e4019800e01e4015801919d2017406740c984ca084202ec01f1b8e073c77b4019803e371c0818d570216384c94d801f1b8e042c70980510192040c6ab803b000e0174730929101b63ff432d86970cce19cc00c81e08193007c6e381031aae001c03e808102be3bcc7db929c803f007c003808108ce01f4064929d1de5042608991428193007c2338007010200cc23586c0815b021c056401f803e3982056c0d9015102ae13c85b6803f0134003807900ba00ac0198155003e384c0898111020a355c01d80ab1de203a41a38ffd0d164ac437240ab803e384c0828d5702aa03d4015813f043e47cc343867b023e10d405580ad1dd902ae21a800700fa020405540ad800e02040198221069d007e0aa804d01ea06cc8f9868b0d0a1a4400f80ad1de203240708c7102aa04240f1410f878202da084c517000e01e40409147081503260568ef1009a055407a81b323e61a2c00f8007204a145c8a940ad809a055407a81b323e61a2c00f86870cca001c040805d006603a481285191de63bd40328eed24be11346388287069d019601f837b1ff9007e003807900ba00ac019819d033e355c6388ef5020e042406480b71dda0f3c01f8ef101d20d1c7fe40198a2e022c03c8081097e3bc420583b50152) (ReplayFast.packedGroup 6 0x1a7e1f7869e840707b41014f898946146a34fc69f1f1143ae3148fc8a1bf27f40bb8850a1a7108c2598493092a17bc3148fc908c143061f88abe93ff18344ff50078af2401a83cc4ef24e91a9e0b7850724e91a7e0cf851e84071a9c34f821d20f2080a7fbc3fd23313e5e1fa851a976327f48b9897493ff0aac80f863e93f331f4737819f1c3127de12b829a93170c3c4c549db8c5217542b5498783420c0a4b7c24f053a3f5c1898842900b25bc23788c685c7177c2ee8fc70c5d07060e082e305564b5c2aa8af8882f27dc89088a085c707940e082e3055618442aa92d711662bcc20b92ef0bda166c99e840e8fef0754194909c8fe724ec18788388f83214494b91708d334c9c8b9885085c7155415592d7159e0aac96b919f0a0a0b8a232c881107216fc1f8839d1fee4ca48a142e391660b8c55a41c1838218447e88a81056f383453342ad853a43020e0c2b70382079214fc25b1f2d07060e083270aaa0a7c2378f9d0afa24b214fc29f231a2bca14fc7f30fee184419289b715e64b5c2be9199244a16ec88f922d0a9a0d0415680eb053a0a7c23282f3221d07061938555233e070448292a51259070634c8555233e14140e092a505c62b3a0e0c6110f7a1f0412f832502de269454b80c3156a070496b82e524591a662aa919f11024a9445945938c52125215bc2b703c915563088fd086cf10ac31b86290b320d9c24842b7856e18447e88a59254a2a2a171c5bf073a0fc41de92d1035a4b3a168c5790aa90ade8cf8611056e3e742be8fd115150ade7e88a7883cb19340f292ca84ef0c64126829d04ed0a9617790ea84eb3dfc0e5932c848710642c941e5856e19340f2824304ea0c9c15282d0856f19340f2824304ea0c9c308862305660b640fe918f124e436457a42a58c2217ac2f482a721be43644fc42758c9a079419282a50ba2173c121827513b61a6415b82a7262227fa15bc611266a201213ac2430c460acc8c881fd0c46173c2dc8611056e1a642a780a5137e093414e8274856f4cec55842a5854a0adc168c8050c9a0794121811b05de184416882cf03fa0c647f19322856f0a9432681e5064a18d431182b32146045c95a82b70b324b5c4df821915f90ade96b8af0854b079419282a7054a27fc988825b21c90a9615285eb0c9a079419286350c2210d431192f121460b6408b8ba119d2110495a82b70b32161c8fb862d05c60b946e145998a86434a15bc2a50bd62bc495292e88487184499088ab054a0a9c2dd857d234a212a0f2c64d03ca0adc121933105564b5c5d88598856f0aac2e89323264e4c82121c1e50556090c15b8329130e4c4c990830f10090ade15582b6959b17548d142b7a6724c8485288048487079432686350c462b3419482ab2642090c7ce932705564c8c96b89bf15e2086415b4243a64e0aac99182430af24c4c7e981a5256a4b5c57882b7856e2bf2566c64d03ca0aac31192f1065a4c849938acd0c2218bc991933904ae05c47c1827f0606028c0fe85970b3616742a685ed25e62ac2566c1e50c9a0aac311832d26424c9c978861126464ce4980825702e23e0c13f8303014607f42cb859d077a153c1f88acca5d70fc444441e583ca4bac53d41e583ca274c8c68a8283cb193431192f103c94cfe0bb8920a67b069495a4987932a20fc8908986a6774c042dd9196821b04340a75339a5ae249a99bc62f0bba177c17982f11f8d164e2f685930c794cae2be9254a5974cac52251f7a59647dc31845998c224b5c57a841909a2166492f533582360bbc18c82ce93b7276c8c68ab0a667131c24b5121861e4482998c8a31c1a2222997c419055643421b3c2b51fd20d9c7c650d38856434a996c3ad09e24bc42f984dca65715f42dd861125ae0b0415289c9234b188c8cb512185de44848d2532984de0ef2993c3132285201696b89fe856f150c15586290856182415a82b725ae20144df92fd04a20c0c0b781711fbe249a992c2ab09c605bc1815323a5ae25da990d2d711554c7e0188190a63b0fc453041e594a64a9454141e3873a0fc41f4405b83c6016c0f2531b8d7a053a98cc42b09ca3f141d68502a0af05dc82b8302a62f0eb4278801e9ef70aac20c817d09a216747bd52f18b9e4bc298ac1ff0632351a989c25105f54ad630892b4a62315f42dd82c1126e261c987c29d0bbd0b062be85bb0c224b5c2a682c10c614c36160854ca5af15f429d861125ae17b2985c3a30b3d4c2620c82a902ee0c3c268859d06014c1e2d68282a49b492c92684dc8aaf15dc2ab5305862e1902981c20f04f94c062be8ab0a5ff17c47dc82d893cf279c4ed52e9954a128497452fd8b6a0ec41d98285006d279e1f889e6a5f702e47c7809509c54be60c592f78a163f12970c50b085618dc24a81c325c23f7a97ac19d1ad54bce21b83be8293059c0a450d58c52435234cc5d1254a25da157c2b1055e193c34c8200a5e313c432450d1a1a217b2121c57d137d08961218224a5df17b4890c59b22414bb61c884c6a1bf235486f88e6a5d738345304c3f835e30fa93dd27b1335339e0db8ce6a1b717441ae90daa5d3184497482daa58b4b1409c52e9822e1102973c1fd1fc54ad620b92b4a5cb0eb41ef443fa00a0d0c21f52e3812602e2970cfe925bf16bc3044fe9856a3fa296ecd0d0c114b6e74285271d054b660d18c5ea5af)))) (q (q (q (ReplayFast.packedGroup 6 0x17447b344179a763a9a205c3950815103e12382d6866701fc19943ff81ce0ffa200c4f107f7173c1e842e38c9e0b8a1b3c07b213d0d367c780b907663f7a199c07708190cc61fa85dc864715e449742e99c1a2442167c589059b16947b3424b95b2128c568424386660d42110c3f50bc1087e2df895c842f142c1b342138c6e150c2ea8fa48407145c326401b8036145c1fd864c80370fec00d864c8303056436e405b807a1954920401ba316016c00d843507f645cc398872d11660aac29d860f244a48b48cc911f235617b407582f305e20df420d865c82ff189422d845f069a450a02dd18b00360fec02d862502fe22a421284e713e622ca0bfc01b00b60fec155817f02de05c40c0892504060ca44de420382e205bc0c0862504a22be429d85bb2332447c200859f09e60edc55741818c4a109427389f309be141c496417f82fe006c02d843507f60aac181859b04aa094c0c087ff0ffa2be43079225245a466488f91ab0bda03ac17982f106620df432e8fc7083a193a0c0c2ab06060bf47e9862507f60bdc21284e713e608844e083290c4a139c21289f3102a4ab4125892d0302467c7b285d315e6130438881350376049c0e0c1ab1a35060631284e7084a27cc5678815255a16742cb824b156a1c2c1f881270bba0fa41f387110ae615e405e83590b422bfc14d8acd04264024579417f80360fec0bf88a910721094273824f111e4c941d6846482ff016c31283fb264e25d421284e713e625ea02dc3fb0d32016c30982ab05de0ba4175918d22e216144598633061e429498982cd25de0b3c10184690d1a1b9202dc3fb00b60aac4fe89eb10a205fc181824b140a466487283f10ba6277a0bfc4e702de05c493a850711b1016e34c883912761fcc5d890a5216a139c35388c68037016c0e0918b07f6006c30786110a41006e1fd8217057e0994155801b0fc61f7c44c81770606165c2cd825504a617b45738421083e48b42be864f266d006e1fd82ab0832415c92f92ef0e621cb4191859b0a7e150435d840f030205fc00d42178556090c30982ab0486087c44c82ef22e215cc7bd8217082d087e0bb821e882f0aac174821320ae49f43e0884313b6105a121c9f520ae214210bc4c905563f4c0bb90df030205fc44c87310e5a0bbc92f927d0a7e085a0e0c05b07f60bdc0e0918b07f62b74121860f0a41090e1fd824311321f7c3f1826505561c544d9832912362b9c0b892250b7648b42be9199223e46ac18182f305e21534075837d04a6405a38ac3fb11320aac9898fd302de05c40d381a50342246c28391b91a862e840ea927918c1090e1fd889905560c3c852931312360ca44d9405b87f60aac17b87150c2207047bd90570486497c41187310e5a20e42cd853f0a82103c0c0817f0c9e1a4402d832912de2e0a38ac7150c1a491c8b6471592d64c9c44c471184fe0a0c103803725fa0244271470b88be118c25d83508d3f2ba48ba89b28a432b9c44b831713fd100629d860f205e27ca1fdc711086a2104290869f07f61c548cc911f07fa00fc38584008e2b21f439287230b7e0e7c1fe85dd0bc20ef428d851f201a16142c180e3095e3ffa1fdc69f0a421c443258841086a1c7c38e887b073e22ac3079225245a46648d582f305e203ac1fd925b0cb91a7e8b985218e22192c42085210d3e228c43c83fd2332229234fc711108210d429087150d3e466488f83fd007e1ee4200469f8e2a1c444208521155a16fc1fe851f03b2248c1948ac913761a7c7e94715a64e1c4432588410a4225c455585d10b7e2bd429d91991ee2447a10bc2e905d618cc10b815925891c4632589870fae45cc44a87150e22225c43a83b508011f5e4c3864b0a42224c3eb87d915b24c9c4b28935229613ec1da8adb08030aac29d860f244a48b48cc911f0bda03ac17982f108020cc48415173855605dc8b949878c9614840f284a70c220aac96b932f1f2e2b2249acadb231a27ba290c64b0a422104310842509de3d9c2d285d10b124c941278935130e27cc462897713ba256a4f9d11f235626c619e849d08b5261e0e584e2926b20d441b87dd9fee20aa290c64b130e14844d885cf25e213c41d685f30c464c94125824f126a439444b87dd13e527761fe9010936321d499392971362466480889168fbb463485289168a43261c325852125e23dfc311816f234a42d48c6830f112d14864c3864b055621d499389dd0c46148424e929709460ca43ee8ae5a33226c61fa83fd151d1f763ee87db15aa26c4285821906ce2b9294bcadf153a41344b3853b2332447c2e88f71876e4ac48724521a3562b7c54f83290a423dc28d5c60f2355277643a82ab252e0ca44ee918d061e3dc698989b093bb27647fb89f2930f192c4ee81e5094e0aac96b86110c660bbc7b8862325e24b3a290c5bf07fa4ba4290859d130d3dc64268f7111ad27764ee862325e2192c96881e4a5d30ff429081ad07794b4615592d7094e4b3e28d8a9587ea0ff454a49d787fa275a4eec64b03ca129c30882ab25ae18cc17792cb04ea2772965c4a723094a5e56f918d13e121d644a88971fee21d28fbc60f265546964f889e113e6468e1fa919892730c4c4264935855624e496b918d126924e641b88c5214a24e282bc41920ad46461c88462a2e70c0c2ce84cea28704a40415121867a118a887c3a320a5) (ReplayFast.packedGroup 6 0x111609792012201110e0488036887f3ee41b0c57112a215aa172c46d1ff60d841729165026d10de47a801b11c90fae51e801b14f10efe027871486830d042bf854a875317ac26643a5894646aa1d0c1f504c50cfe2e1854a85ff14242f985ef0972050c24a42fd832e147217ad2bd1905040608083bc85c729b400d8a2e855f15f495b408d85ea4264046428f8a6a3a72046c08d07490956540801b1485040600d8a48811b0954080808d03620bd431186250c1617cc2f7828f0a2e1fcc3ff87fd0b7615f48d58631093a12a425584a115de447c2a685df0a12125421d82392382050c0a2812d1a850a3e12982f484ab182c31182f502020ed470682530a2e1064966857d0c5e12a425585bb0bba177c2a6823701d6101436b87d10cb5094e0cb91aa845f006c51541ef94b6006c51141018c4604043264197894e0792080c2f50c4618943058517032e16ec2be91ab0c62059488f854d0bba177c01f823914ee08bc96b853f067e10dc0f787bf155e132c2668fc707520404327422f8b7615f42ee85df01d6447c1be803f15421f8c56e90670cb9065e53b82f50c4618942dd857d0bba065c17a857d14ee023419384c90c46182c117853f0427006c5104197a1822a8208cc49d235502362228213083229dc08c82f50c46182c0cb87ad0f5216ec2be91ab25ae18c4255911f0a9a435c265833f047207bc046810105c5065e2228213083229dc1d082f50a76188c15f860b0bda4b3486b8f690996383404681010b2a0e9c192857d235618c42ee85df0a9a12a40758405047a07bc36b81970ca2080414e877c842729dc08c83a1088a079417a86230c1608bc1928212845f2a042be91ab25ae18c425085eb14f210fc8cf8a58842729dc1d0844503ca0bd4311822f14ee0e8422281e505ea188c312860b254a16ec2be85df053a153410981fd05ae09f494c825b07d508be4de857d254a3e744d2919f136d084e4ba895d128e467c40241bd8be617bc8c941198036188c08c88eb051e40d417a4119851e0bd481a801b0b8a204c0b8828f088a0bd415f860b05fe41647be82fd0b2e167412a82530bd608bc2bf858104260d0c2a78443259a0efc1dd8201023203940d4869b0cae012c0de421385ea15dc109422f80360bd415f860b0a7e152c2a6803f067e084c2ac8557045e0aba109c6231322290c4a38a21042629222e2c28f074211140f282f50a76188c2f9825105fe05bc81a86b302e24aac40788810b8a25bc44746b385ea0a3c81a825105fe05bc1d0844503ca188c2f9882320b6249440792a512091ab6189894685f3006c430428f85ea111414784ab23550a3e17a9225088a182c15f82f5003616ec96b922d23320be411e8fa901d64cac14786b30d5a0a8a34fc01b11d5111653b83a487ef174c1ec43a58c4618941d28a73003628d21d2ca77074a4a6412d82f50c461894305886f0b7615340fe827d05ae0fae8b49272874b1894311832513660bd44b585c710de4c3a1d0c445064a29c43c98a770c4618944d983a102de0fac1d2920a87d71894311879314ee2afa1d0ca71088a1e4c53b86230c4a26cc17a8a350d3e14ec2fa85ef25320c2c8bb896b0b5a09842e38f6d07420e960ec88988743266c1ac8a3513661f7c3f087e30a3a147c25684a3095e2b5c93d8abf01ea0fdc1f583a1074a08547d34a7785ea182c8764a6583b246ea409c62310c11e4e25391ab05e9111617a8a77088a006c17a86230c4a4264539444585ea426422286250c4628d2222c2f514ca0bd482e85810afe182c25386330c460afc222879310252a1647d8a7f864a2332538c2f50c4618945388a77894e46aa538d099123529962e1918294af127c87e4a059dea33f41458ed893b70654897825b0505261e128930a92df0e742cf42f585ea182c7e84951871a091c2c84935875a139247ccce90412495a2acc051009e1562222c03b007e1112409c51d0a3605840749244901f13a47c042f58c46189457388f903ca129c4078813057e182c49a892d23764174319851b0482058407483831ffa1acc17a801b064e2a2a49ac6230c4a2b9c47c81e52376076445948f98c4623e431188b30c4a2b9c2f9893512a2436457c9065156a0c944e08acf03c7030c0f149518c460c9c49649358c4624d449685070a122be4567868d15e524d631188b30c4a2b9c523846f15e6141457c8fe7159d23e6523801b151521be2be8ae68fb321a400d885a877b29943ec8a8510de0ef447c81d90faf0fd428f47c1812e06423dcc1731c110ef63dc87d7077a29dc25187c08f731ee45464879884a139c26e4875884a1fce2839064877b0ef454287d98f72192c54643bd8f722a3453287d914fe38345388423077a295c27c862113e62a221dec3a307791f6653287b9151a4c5c52b886f07de400c28d8951094e17448d68a70877b16fc1fe83bd099e147c0cf886e8faf192c54247c1a3562a223dcd09915111c76016803103311c5611792208d131a24351915c8e17021c06246dd8c12042426a81988d77139c29b46a781723e3c130830a8d3300ac03b812a8d1b106c83046558c0a4bfa30dc6172609166e0d492a0804300a4010401786ea005a0a0c06b0281166631b85988a9f186c2a745418c6a436a29fc61b200914862de92a688d3171c87044658c1e465a161c6130585108603c8590883b)) (q (ReplayFast.packedGroup 6 0x13c19f8b9120860f7c047803701ea048433f86811ffa1ad47d782e713662d3a19fc04f170a03ac59a803b093a0e04555833f0e291aa62a2867d10fe496233ecad7242915ee1e99278867f151c132846d151101c60058ac300e20cfa294c23104de0a2c35441c5980e0f945ff40bd8e12006c38240718a863f2402385f90c0615145c683e5171e2e5c1c78ae9136e0d1c1a88b05076a00e406c80ad0cce19f403889a517220ddc05e8b4f092e11ac7a5889f045a15ec25c8b98817b02f402a8103209e07148644071886a180c2f88b3508be00642948071169d2236446857711152dc61bb8eec867f2b0c0058b930a8a222c5b885730726418c19f888e96e3150c4468b7111152e8e604846b16b92e2e30185450be20d541a8839108bd2b0e0058ac316ce2d5c5c98545243e2cd40d28b8896af2d9c58281a7171126de2a2838f136d2c9e60283e517f90cfe30a833e961f151404883d321624552100c05502160802561c00b15862b5e5748b92958b0e1c56b4ac380162b0c8218b9295872e3c5c88b0f164e002c2fc86030a863f245c683e516ae08040858497169e11ac5618ac515562dc62bb8b989557180c2a285f107262aac92c4b57961e2d0659a8b05035e2e22587cb0f00152c9e5c78b9100aa01643a98b4f20522e32587c105109e21fe22a8b92909f0d1c03f812c8fe7089c5dc47538bf2180c02a8059092d1bf607f81388cf3014c867453986de0e6a221c16b072a1312005c5430b0e2fd40058bef0c5a2f3a005d20300162fc21b6c54323f108160818fe083bf150c43f413ba57602d2005c00b168249c45b88bdd03422e2a07ec44f09f903ee1e78fb680bf014c5d54015872a48e2005c01500162e2c0d58bdc802b2f3c11e8bc28017017c5f68bcf02ba002c5ab80f701fa047476180f7009a2fb45e7815d0076150c2a286790cfe1a147fe837117360dd45f5836d08ce04ec1738b831765002e02f8bed179e057408b803b0c0a150c2f881df0a7219fc761800b164e012c32b869b01f62e8c16e82c9023a0054102884f244e2f32100c5470a8a010422140fb80be2fb4761803b03be2f3c0ae800b164e012c32b86650a7219fc02a85470a8a01145e18201057e047407a800f01f200dc5b88091161e029c132846d01f508065e191e901f7176c5fa400b8a7219fc02a8bcf02ba002c5d180450fe62dc407c80fb0239002e29c867f1786017c5f68ec303be01545e7815d00760b248a0811d16e2002c00a87f30cae010434d8b0f04da080229cc05f17da3b0c01d805f17da077c5e7815d1ffa013c5d98bcf0a720b845d182c90df914e608b86050a8617c47c982dc83bf0dc41c0837517622fba038c16908f6131202fc05f16e203e45e7807102ba00ec2a280fd023a19fc33d869317162f0c07381df036206cc0da8bf316ae2c9c88c80ef019e2fac0158051028e40747fe91cb16050d0604480e3014d03f607d8bce80bf2e2c02f80db1ee1017e5e7807100be03ee1638bdc80e3150c11682411f2a2fd202fcbcf02ba03ec0ef81b103d203f433386ab00e2045c30285f105ba2e8c5e7815d17860d0402f9269161d017e01d826d014e44ec3a9801100be195a1a0c5b10b463d3414040718a8e2f0c1a0821105c209940388bb305460a24145907d164d0d0608b86050be20b6a07ecbcf02ba19f408e8123094e03dc5f7915116ad03ee5e7869506822e8c07e82bf01f503f65e78bc3047a057401d85430a8e15148f4820f17ea02048a78c8281f72f3c29c86930cf6057408e812301fa03ec30885ec86831a54349869b0cf6057401d823905923b3408e800b002a184432d8201040a171c1a04f7197e63be45934f4d9d5e2fc276cc1c720ed3b0e0758bc299070dac5f54bdf809e08d432b4bcd8aee2fd25d8c9b317d52c9606d80e716492c6e5d881b3036a2c6a5d8cb4f03722c7a5d5c0430a8e151404b8105006d2e0e2a18547048a089a5a6cbcd170e06ac91d91cf16792c7628490c8961b2c341c2838318012c368888c0c96070de41bb8c0c95d315148f14ad78a8615141b54ad183960c2a566c01d01692aae8d98350951b2c345ee83b917bd2a265828b8504da2dfa53cc28b170129de5a68b1d036e2d9a538cb6916d609b45814399873212e251ecbc9175609b458a4a23867a11824dbc3cb06a126ce2a1854508fe0db24d2c45310dd25be9148b8892d70b245d4495d81da020a2c5c07b00f2162a437c391068d204e5d5854917e1201600791368fe7042c91147e3a40a2eea3f0c2c705923b0a3efc3670fa30e5420847bf8b7a3faa3d6c611032e18ca3d4c42309791e4e20d909a8efb14c436bcf571a1e0f947a646bb89e21ace21591b68aeb01bc03584c48663170c2ba83308cbf06dc74a83e51d3513869258f8d09c1194602292768c4b015402c849a8c4717f47de45e58c4a139c43c84b30c46179422e462589ce49d2311c4b3233e470c7d586bb092601dc7df45e58966469c8cf842b24ca01fc1c38fab037a117a218cfe10c6e02343048431235e00da2e2c3a709a1165e02c865e8b2b051c99945818ba219222bfc5d104b6440c32445598b960c7c31f43d588360f522abc5d12359153e08d8d828a97023431b85af07664b7229fc63725be139225cc5430b190bee31f85e505f512ae2b8856b066e484a254c08d19d20b62236c2470419) (ReplayFast.packedGroup 6 0x2de21c2c00b00c2410c58a43558cca19ec40280a8868f08b40058061072208f425c8bda844b01840058543068e3f241128b72868f2ca48f28b2e844b150c7e48ef917f9029e070916721e6029a0f0c9b700c2410c354807082ff002c03089a520862d1a091c00b00c2410c1128070823b002c0309043134a1c540384061a44e0182065c5790cf9029e0cf9288810b06740f04061801602145748b0d00e2151454480a700c2032c6068c071632483c074921f07a62d2c1aa8351007610d41c38bff00a2197432b86810cf608048b38b7c8197002c04280a700c201c45448ae9161a1514065843508aa04745ea8bd316162cf428c80e907a600ec1a8838717a2014432e865708d619ec5a9916704022db208ec00b010a2ba4065845502fe029c030807115122c3409180850016115421a8ae900e218b460080e90239078607c866082ff00ec3168b448247002c04280a700c2012c3168b130af62caa08ec08500e2002c32b867b0c5a2d145899167161e2dda065c00b010a029c030854506aa0f4c5c08b12814f029c064c23f04822ef2053c22d0a86151c5ed8233044e2eea030c0c900e20384544800b010a2ba458680a70196018421a845522de2d2a030c07101c200e400590ab00c22ffa065c071001606a40cf8b4b023a2df2053c08500e2002c05380cb0352067c59e8b6d023b1154082884e8197002c0428ae9014e032403880e100722a2458680cb00c22f42053c07101c200e4544800b010a1514053862d168a11541a38355215601fc1da8bf9226a453c5bb8667033e2c0a053c0c900e22a24005808515d22c340d480cb0c5a029c5fc40cb8a8a0e1c855835109e622b2064c0711512002c0428ae9161a150c904920f0196481c0bf8bd50482029c5fc8fb52156122c21a914716b5029e12080710352038401c800b0a8e01448a786570cce19ec08e8435226e048c766800f057e2ea406480a6823b00e432b867b0a8e15141a3835501020ed40548f77001e099408e820d12d505fe038800b010a2ba490785190c5a2f4a065c07101c200e4544800b010a2ba42a28455068e0d54855807f076a44d45ba8089033e02a433380cb229e2fe428c8bf681971f8c1208b9e810b02140388ba303c22c52042d22700e205fc0b18545001620341c78351076a180c2f8834708be07842a18547160e0e14113822d162a2f2404291ed1f6a2b848f88b2100be1c2a042c07103c220342a2800b071e0d440bf85f1070a2c542a18f9310fe151c113822d00fa08ac5838163076a180c1a3845f008e040c1028147010a032c0548ac50cc50e160f08b15175e01c40f08b0702fe058c2a2800b101a0e3c1a883b50c0617c41a3845f008e150c2a38039070a47b47da8ae11586195c7bb866504ca02a4056808501122da47f08127020a08445384b6980a62cb21c2c07101c200e40b1800b008e081404280a90cca30445dc838517bd198e3319022964300e47bb865b04ca09b43338fb925122da2562c54300a2012c7e48b288e1700e432d8f770cce099413680ad1f722c82349c23f047a2f6a331c00b0a863f24570417f8a8a002c406838f06a20ed430185f1068e117c0f080711626038458186630cde05fc5e38693165603845c18bb705161c2c0d881b715891a4e406800b071e180c2f8834708be15141a883b503c22c4c03880e116061994349805f16ee2e345448fc300e12e360d881b3158b43245ad417f8c0617c4005880d071e0d1c22f854506a20ed40f08b1300e203845818665158a00e4606817f15c22edc5448bde960702a405680891656017c5bb417f901a07845898ac515c230345fc805100e2038401c854500160e3c1a883b50c0617c41a3845f008e015c5d28b2b01de017c5bb8bc7011208fc0548b030cce470c5c6817e974b038401c85430a8e02b43338227171b08b4544914e958b2b14005480d981201c4601800b0a8a168c0f085af07be0d441b88355086a47ac0b1880d09621b8434a8b8d162a2e8e0d68be2971b03a40f4480d80e2002c2a285a303c216bc1ef8351070e0e4c03f880d18212e063168b0a901b203459c9202901b2fec233846b181e493c5ae47e384822f4a0f0c071001626dc0f086a981d2300a0f0d2271822480c0f086a900e11c565bc819d168d1aa65a3822583562f8a0f0d227001626dc0f0805f0402473c02c8753044a2cc434081c50f8d08962a1857d0af22032102c0550409078600589b7244e2c3403891eb008e150c2a3854515122e04354920300aa040c5be8037011e2cc438a81e105122f2c11287e2970301c45bfcb7903422f8a354d219240601c4005854316ca1aa481284671f690cfe913833e8d3b0e04202869d09612cee0da84be960f039c0708b0896072b5c32b866501522c52570cb0317f20e145ff4ad782c605545ad4ac380a2013c5da4aab97462fea544c163113f05845ea487f807a00e458341e1809601c40058543036a1c540f082890d221a5c3378fc910fe3ff401e8ba7097e2e9243fc22d1fde2cea38ac1b52036307a35acae10aee2b7a354cb7d180e2d9495c8681981a48c45ff467d8a8615f4559433fa3f630420c0c57d1f61048607f818080e3002c56b800b00e22c7c354867d072612e45c38b85047a2e3c0758b3502ba00ec2a29259086a0e4c1a88053008e16bc2d18547048a091c5c08b7f23a6))) (q (q (ReplayFast.packedGroup 6 0x466035806d00d201bc08c88028ea311ac089472f8a221cba3a7cde707ca37b2397c6cf00a601543a087139a1e37cc0db8ea68e1701640298e9d19ba0f9474b46cf80b2014c36b4675834a40b216ec08d05b90d0613781a706810d7e0d98138818f19d436780c700260d7a35fc5bb0b7a291a1a4c32f06e60d22229c45302d64bb2354c09109a6064a33ec639056643a2338d1b924f119a61bd83831e71111e0b58447070919961ce83e6885310a47cd4661805e00cc0cc42d9811a0b62305c15502c232c22e6c55b0b0d172e0489291225d13de0ac813888d30ff498e42fb99a639441458e5e85bf00fc1dc837b210505fe66f828b1cb9011e2da83dc808b046c2538d82808705fc68040418086011c020804505be4ab417d87670f060a741778ee51d5a09cc63742fb808e183c912829d22f61d4216fc2df244a1e3a16fd2ad008e0a743aa40438086011416b429185524c4a0ffc4d70331011e0ff808d008e010c02282df0ee6006c3bb41ff808e1dc40238041008a07fc13e874e83ff011c3bd81ff008e1dec30e918e850b046c95a42538c761932128c25105f501ce2be8468808f011c03980758b964332039c325255a01d2023c76f00e6173402382850ebe1d743b382910ea2023427b825285230a143af87550c960bbc3d640758d521d62039c76f0cfa011c03980750c96094a03ac043008a0b5c3c04073808e010c0228073262a046c148878880e7011c389864b03fe011c0398043008a01d426381971a9a3b041638eb88b9b19f495280470f12006c1928798852346343ed40478cc2011c2e686bf0ce220440ff808d0cd21cbc0528041008a0a4463245cd8cc219a42e680470c1602341928f790c7e0c543bf40478ce21dbc332870b0cc219a402390f5062a0c943cf4047808e3fb43c987c4808f010c023842309661182385c043008e109427384628cc31c2c95687630ece15f43304787884a139c271470b8ce219a438588111fda1f32385c669073e19c492d870b0fea3fb43e2470b8086011c3348671235612742be860f0846118404686311fb60a42338c64b0cc919a633286690ce21eea334c6650086010402386690232010c023845d09ce13d43db87bd0b863fac3d846658e1619943c3801b064a1e523c8c60f24591da602690728e1719f42be87a50ed219f438582850c991dbe3c8801b064a1eaa385c60f21323f3c33087630fce108c3854661a1321094330870b0edd1e963b487fb0cfa198484c88088ed319f43b481190f92010c023839f1fda496c40487eb0f0b188482047699fee19f2385c60f0086011c234862f093a118435fc08d0c421e12354c01b0ea919f63c7801b064a1e9233cceb71abe0b2c78546658cca1932338c0430082011c334c4f308ba14d41ed466580e6010c020804700ea188427c845d08c60f6c21191448cc3109402180470c421982331c26f1d65198627784628af706e46d8448f9c8e0b2c73743c98c0e118a1c4cd4125b2381a14bcc271a6e067c693429582c23582148c79105de1e12142c2570ba20a12068c04f0d7e37040688291187a0a5c14a8fb9091e36dc6fb8dcd04da1da433085491bda0f246f14295809632ec35f82951bda03bc7df4297809e370435f848f1bee0a5c1c486611bd90a5e06885d3009632ec14a91331bd90a5635f804f1b82123c2bd42918522012c84e8cba8523012c65d804f052a3702121c387048503460258cbb009e370435f8b6316c203440778ded0cc60a4414b85b7249215ea331c04b197603440778ded00f2013c6e086bf0452158c2bdc6611bed03460258cbb009e370435f8b630af60342330c5db1b990346068802f005a026404d8fbb25aa0daa2bdc04b1976013c6e086bf16c62d8414882971b9a16dc9248df70d7e176c6f68389082214cc6f943df81de0e24921836a85470a2c1514385a20a0234935435583ca22521a3d09910d90896046884510da15f4305917110a5086e325887083c3140c49a84fc82ff3cf41f28f36826f02b400c8137023a2c7c06e8b84826f048c00c80ad005607745c9412380322e3c0758b84823b01042a385450cf103262fc86030192125a056c0ad01c600645c240c9871247b2056c0191609029e2a185450d1d01c6197835e80c3086c09b401981ce03a45928b07178a023c0ee8bc88017002c038801903c22c1a00cc00b00c2410c038886f086a26945c583b502fe047458a80a716f200645ae90ef181d006600580612086489c60880ad023a2c540bf886f086a01c48a38379003102b6005806120862f240648346803304740bf800b00c2410c4d28b8b076a21bc21a80710032029c58b91e516210066038800b00c22694821811d23b60d5434385a3171616bc1ef817f076a21bc21a8543044a048c07b8019036e19fc8f9866908ce02b47da8b108247002c030839102462ff44d98b60824747945ac90ef16e50476005806110de10d40bf8071136e048c100857b22ce19fc08e83550ce2410c1c889b317f601440b4805502b600ec0238c0306ea2cec7fe8b2d045a2572091c00b136e01c40bf815b0076018482181230cfe300c5e48b5d009a303c8f28bfb06ea3ff411e8bd6824705fc005806110de10d48218b5d024600621aac00b00c221bc21a817f00e219ec8b39043134a2e2c1da835500320e142bd820116b915ee00580612086) (ReplayFast.packedGroup 6 0x34d40db8c9e86970d2c4b189a096b3037466c4b53836e366a5a2cf590a323d7a5a1c04b19692cf606e80e318291b1e0db8df68cff06dc68e434583861302042c48b029d00360ad9167010a19fc00686c7068919de01f9082897f168c2d783dc80e30f9425f867700e12cee0e190c8965b31740d38e049653318470481a71d090b4e04682d30c112c96027804b199d2c865908b25047e08c47694b2596423b2c11a8eea964308cc120823d1d9d0be617c88709527471455d48879dd23c542ed8f1a903b0aec31146e7852e06b437342f387ea0ff454942eb85e60bac0ac8632814b029487847c5864e48d209fc85b11462c84424832510760864453813f1136111e1d288a4827f150c192883b0566023431c871b0cfa1f143148893064e04240c98609032e20743aa8097088e221c8da813e964346344524b1799aa37fc0dc8da6962306940d38c20852f40c414b400f8516003a2bdcb0f0af606cc65d4b0f9c1215ec66e40898112021c65e4b0d846208f46dc48ad9af235d44568d52961738ac70888ad1c5d00261bd8008843707f4585801b04352c2e42f860f231d2c1e20c90d084370acc10d886b16162c1c438421b8566086c585c2b3068d2c1e583857d10d92c1e8ce905d10c6210443343af875e0f72582c8410c992c0e2ea854095d3093c18a8fd695c3108c25a8460958b041487c4ac38702065c0904a8982be058c0b28d348af706d42bd4a71998237ec0db8d92936f127c28d49a5805a26924d9c133207606cc0db8cca84f301fc0958278935300c4095417d82fa207c99f88f682fb05f4435817314f505f60b8817d1145269601582bc92f7214c4bbc2a721a1091602b82450105004e0b0801292e707dc108496b835e06b46a14969a37a198e331826b04e631ea331c66318d5258e1f889a892c34bac43d495d991635bc0d48e8492b73c846b7843b1e5924e63b5830d1271253e13989458a921daa234c46914a60fd4525426d84da321a498c03f007a00e463348c582ee40ca266c177099922b61b986ae803b00749378198906f367c0db8ccc901b27441538a0c85270a4c82585b6878705dc82984cd0b3a0f0a3b5c76b12f616f43b590cd12f51dae3b5864b12ed1dae4a28969101a25cc3b5897b106e3d9485c895a906f22b44a7880d12e620dc0b7818b118a07641928931241625823b5c80d12e622b44a7876b106e25144b484ef0c424bc43ca895b03162774462480d906e25144b488ad129e0c9c462880d247a25ea4a2c837115a253c1938a65118924d61878290915b006c4a2466d873e16fc1fe866d099d21fe0fd85b690df0354069802d00f2088a427c23d10792036420880d12b5152e1d8854a9023182422d833d001520361cf8173099d202e12d8f828d9f35bc1648ec48d130bbc319467380fe429a13cd19108bd043e0e890c8812703c413c8093021d19b628f819f25a5031618886ce80c321b418a88b280234a2c1dc866c801f08c43448673018a003c0088060901311dc286480782ca4912402c62108c10eae1d5833a900702e405d802b21cd1fee01c803d007e00ec6a78c2307a635223fac38f01e210323f5c09103211f9e19985368b9701dc2e547e3807e447c40543c38bd60c020fac03503ea0f0c1a84205845208ac040803506d50106020820488630104218454b8082152a2cbc0410b2d138602084e08e23010438847db808249ea10bc041042d097e020825e8f9b01047c647c9808249323e2c04121a91ef602092e08f77010496347b780823fa23d8c0411a191b2602086c8831301040c447ab808246223d2c04121291e7e020910c885b01042164799808241423cac0411ec50ebe02083ae884f0104213478f80823f82377c0410ddd1e360208f9e806f010401b40838082020a3c4c6390c6e06523c1cc791e060ee477e47819292258c18b882c8eff0a0c12e825b03211dee301912100151de630185fb0c0217cc98d47778a2e1eb23b9c5c723ed0ffe2df83fe8ecf06ac96042a381ba0a8a1c2c16b07091d7e0288b708bcb14142f246238c0e188a1dfc03d077d0abe2dd82ae85c70794171405b809e016a223c601088d19961f88664895716ac25546758c22432a07cc0f90ce901c61b980708ebb0acc16c45c5883e17123aac08d21451b0604686c085b7023416d4627811a189a068c04d01a11d2600c8b4288cb0234232472f8b7649520f6c09d1f15016e0f6805a8d8b184c8b846a1811a4942125c19704950b7e31b923e815316fc3504013847a4702004c3b90d8a199c054800900260b7a367c2a9203e461a30fc61f21fd170e0da8cb8866301ac02c805500de17bc2f986212665046608c872f005201bc3b3875d0e920cc439f835107de170c3a186cf0a261d5424e8f748b870d0c79d43318eba1d243b381190e5e1d7c3a685c306621d2c3b9851320da460c3a1477380b2015c036806f0ee316447b0475d82321d9c1fa875d0ecd1abe11886af05451dbe2f785f3092d1d7602980550eb91d9e08c802900de1f3c84c87d30ebe0d443d987410e1e486c0ec8c5f1d361d8e1dc8e8e8ebf1cbc014806f075a173c1ec884106a51d766f58d0900b2197a3acc01b0e75046639787cb0d9e046428947558856016402a90910bde125a08cc42b00d601a402c805500da01bc4018119092e18a43c68807003645d43d183250ef1)) (q (ReplayFast.packedGroup 6 0x2e6c5cc8c0716322df41e38b64961f3c640ab8df4931f006c4c7486583ca2a72365c8650036215a1b1c6cb06c520de41b8cd71b5206e47004837906e331c0db8d98906f06d40d98cb48af715ec41b8b0e86bf03fc1af4cbd8ade175a2b4c56923fd32be08590f8847f08fc5c64ca583ca2452072c5db1a1100260728008993f4a7c742429582b60a522bdc16f0af507fe04f81fe87c71704987435f82aa0d7a151c2310545054e0a983e286f30e0c1bc42e58bd60b92357c04f0d5d32662df85dc8fb718a43ed47bd811a1ef23ddc08d0f75085e04682168e0f339c6e245639052006c41342058ac60812001c00323e51c06380801b0e0d324e7ab8c9707723d0a11bc2371c8a08e472f4c9180362902647c16102aa37524cfc957053a267a5c6ceab171a39aa646cdfb1c16176c7014c89991203a40738f04991339ac0758e9c96ef2ddc7384c838296075263ccf2f1c8206847534b9f98f22e7c6a081a11a552e7e63c81ab173d31e66b68e83033a389263acd5b1b1a176c6bf4bdd9dee2f747994c7382c205546e94c4f9c8236240ce8ea685af0b5c10d82da97cb307c60d85db17d52dee135826f189d0af65f281a116f505fe2ed817e83f749b415e81fb04fd31c66b68d63058a353a3b1c76318bd31be2dd85c10ed507e601681f90dd930a66148ea698a704140cc494f98a639147318e61129e39b2281c4ff0a0631ae21284e498cf2a1c1878a008d8f1b1c7554c2b917a0c4c4764b3d8b7a16fc44040d9967a036260acc55182a30d40078c50984745fc0ea4bc7978e34a46118e02978f2f1c611819f18552f1e5e38d3c98cb33e40db8dd898bb0fc47ac4c5b99ee06dc6eb4bf7801620f45c1837317ed312e15c8036963f06ac6be4b1b80f249ca53bcb1b14ed29e653c8b1e967b039c59e4b5b8ba60a0a5accb5b16b126ce4d98b53989606d45a94c4b999206cc65b4c3f807e00f47634c3199be382c0dc8db2985b2204598c3f1111d2c460d0819d1ae129c65388b11036a06cc6574b1199a206e46d149b39b5633640dc8e0287132c441c445c3966226cc2e1903a985339040d98df2984b33f40d08cca98373bd4604cc1b1cd106be0d78c09184a06b46ab41af9cc2314c0d78d32984f492c7f24c1782ae003a604c1a9035631c2023c5a7008d2fe615986a697eb2fd45fc8c89033e38925fcc1a117f11b9e60486e717012f2660b8bc8984706740d48c46977b2ef46544c218b4616bc1ec43e18b4616bc1f04bd197a23a1a60fce9b1e4e06b46494c1b835a31e25cfc1a51c0d279e3d882da921b23f44f383f11219003e173800e971705ac89a4b43809a2d0a1c8c39106692d8e15a82dc96ab00fc01c8b9e966326cc6ce423f96c62d546e681b31c2d08ee5c5823f1d5a08ec7754b11a07e34ac0cf8c2c838b071459846e7835e316a14bc6e7052e2c4461f8d1e982f30c464681a91ae130260d581ad18553016187831d14252ff6040916097f306b46254bf59d06317c0d38e0697e7212c457831110d52fc67548e690bb63a6a5f7c09108512fb662d81a71c052fae7548c99035a3cc25f1c05d016d2f7e6b4819d1c412f762ed8f2897ab3aa479881ab1b152f4e16d820e97a339842ed8e7e979f169485b4bcd8b424c1a2cdcbcd0b3635025e6d2a3035a06ac616459b8b36317a5e4ce871a8a06bc6314bc38afa15e45594b719d362f0c71b4b6196c22dc24b0c96107fa0fd44394bc78346316a5e2c16b20e92f0e0ce8d7c977b06a460e4bbb938a0fd44e440ab84f602aa456c8ad1949280e2bc857d1405118e310846286f30dfc1bc8f34891f123c6988d35058a34da33ccbbb0cf235a41648ebe976b2ed469e4bbb8cf20b1c1628d4a843f16f42e0821e95ff15e42be8afe976f0a742be876a976b39c41648e4a97670144027804b19c52e7601d803f007230a24d0c9a117392ec62c185491e8e0dcc79f4b4380a22d0a5b8cb711a2a055c69a49e791fa24024ebc9e707ea275a363c6c71a252eae116822916412ea611f85851dd62e2e11f8b8a973f2e7c6394ba78a86161c90a49a181ce26825cec9a101d6038c62d419b805e066a5c6c5db1d392d8e72181b31bed2d562ed8b8c96134a745aa492b801609f45848bbf1796253c5ce477b96c639aa334c57d0af224aa2a4c3750cd1022e2f8877a80b73a2c66c8dab1ce2380c73f8e9f1c963a4c72a808b01fe0b142a4832f00b50f262fa83c8974b00ec01f8d74974708f41188e50971b38e40d98dec96eb01345ba4b83807e03a45c14b5b81ce2d6a5c0cb811a792d665ac8b5a96c3056c5b04b6396c6373211bc237047a391a5acc0eb16b1030604b80c0847f08fc11b823d171a3af25cfcc910bb6323a5c7cb8f1dfe0dcc7804b8f86fe0de477d4b8b97162e361708b20971708e41208eb497070dec41e4b819a66176c6a24b779cbe176c73c4b75809e012c656448f891e0b1c1648e4896e7012c65c47b387fa0fd43d9429595120a5254aca9523f100461bd801096e305740ad81531b492db606b8b6900a6020a4d0c9a101c203a463a49a198a6039473240d99342334406c8c5296d32da45b88b6c91fb0ff41fa88fc96e3039406f8c1496db316c06c8cd896d3038407480db18352d8e0db8cee96c305840aa8d1681db014c076808296b7445485f8cea952b15f454a49a181c2036c60b49639a2e) (ReplayFast.packedGroup 6 0x185c30a8a6e92ef0c7418b89ce92d70c5c63b493783ca27c2462c5d301560f72448c3271122217236ac0df0daa445a448c32705c6193444888c514ea29ec20d8ad309f20fec4e9861312ee283a462c8910c9a1094277862113e62a0a448c891003628fc4628a3887ab05dc1ea48918c9a188444884ef21220cf488f8cc289bf17e449b41e183c2137a448c49d112246ac4554891864e126432684c3112225ac5ca8bf492d7193424c8891059a130c286896a982f305c0d081a51a89305e69781ab1c15224632684991082130c5fe912f182e438c4484c178c9a1264277844f098621048978bb78a1a25725c4ce2916223a1a4b5c621089e13e414b927912d605a40ea47158e2a2e4a578cb3317112b4e53a8a5320ce29ea4b5c63509f202dc05d927900560d746418c228d9f1b3c788495d92ba25ac63081ab185d0256836912f016e02546354a2f99fe3c446ef8ef71db6288e06e8c16859f13bc16742cd89de0b324f6c6370b4a16ac1d692928a53129c55b4087810e14a22f6c26f0bd925662f886031446002a25fc00b067a12fa050c261014124de2f886050c06204244ec4a3156d19e624785190cf11f8e2518a688f9b129c25189ec83371d540cd89e68a8318d45e78bcd06ba150462240f99e0a38e47948c951afe03e478a45ed87fa17b233fd177060a098408a803681f303e487983408bdb03ac11e8f76848b0e4c12245a99dee33fc1458eda85af00e416b87e2895706d40d98cb285bf19fc65542ab81260aac2868c0e8557024c2d885af0b4616a416f85450a8e402c3e685128127024c32681e5055624dc51784ab15b20d54569904d15be106c63c853b0c1e15f42f644ab9082227463c8841083a25640b78f2f0ee612aa517c1e50f2a063c0c6924b059e00dc8268adf0572183c2be8a2f0c62119417789f0926f0b8c42082cf126e31e444ec89d10f6419c451493790ba314c79745ed860e18c423285ed261a27c2255caf115ea2edc5584427884e42a401b438f871e24dc2554c539d4e17540d68105257e325a406c09118a50aae1558d170a190aae049864d1a1a316417188411ece188415585b9082a2bd45789067156110562be84650c0e27ca155c8411ece18842dc8cc3109614ec307857d223e27cc2ee8415076e17b426582ab1019316616682e297e715f42324bb788364a524bcc1ad187524de1c7831d063e24da1e0c3c112f20c7c18b894c92f325e41898a86943b2fcc6338bf3062e0c744e94a01853a306a448ccc30afa2faa425ca53003628721e0c8af078220d2271d0e515bd12ae425831b10690e3e4bc88af06322802049c64d0956024c66f8cfd18f23d742538890812712ac326809309c6325c1c78cdf1e5e3d0c7538f5d035a31646a68bb698b333f466f438f99be0e3c67e83530cc20c9c7f244e38956337c797864d0126477467e84e30baa3d0c7ae8bb79b1210ec4484b959082107405d454b82b2152a5a2c241229d224625188909273128c4184569a3561daa2a5c1651b4909ce0b081551ba109b61398ec104da3bca15ec2bd1729138e0828091158a0c9c0cc44ab8126143221fc16302aa37ba16bcc5118b2318a10dc5fb08b5024e04984ab0c9a3dfc1668d13012619342558d1519ce0b343ca8637127202341e882d70a9616842d2821b09c617ec935843f00fe161c19c8569168924e65db8773127221b2166c2cd250934567bf8408861b21c4428830d107112ae04986370c9a3dfc2c085d10aae452c2f785f309c616d42d58d1f04fe0b842558587168a47fc5cf8bf5026201dc9494c6d80fe34c25dbc831074a1daa2b4c5730ad1175675381ab1b1116260fd860884eb173c972409398da19340498d0104ea49a41928d1f07da345c2c484dd1a9a17cc2cd86490b7220ec2ee8bb70bc109d62c085d10be63452049c64d0126175413a84088bab49a468f83ed25520cb46a58d4d0b3631bc2b185130bba3cbc26e91ff0cc617ec2ea843e9a9b44d490083fb0ce5352e420862123c24242049c5810ba217cc68680929a9316f42e088389a6301dc2084d1f875a102263fc30f14cd31de60289c298db343466f4b1f9e0e2fc42ed8b1e84af0a0c12b832c98d303c4897442180f610825a2cb451d5130e663f8c3905ce31b2139cc6918ee09cc7584c6984de09ac6344c598aa63162688c1571b59003e7548f091e323b846888df5036e003a68bcd010a25345628980929a272e7c4018bf49a1b072c289454b85b24654303854b09c524ce18f89329a170c542b14845862a0c6c422421384262962683c37524890a6e2d3829a9317183c31840938c6e137466f85ab01264532421c843131626624b6d153012244724acc97112da419c4ac4d0183161e5267ec841081133de2538f7499df06dc6834ceb9eca072c8364ce79e563a0c28c8f2699bf337c7534ce384b200da66fcf570a323d72049c093179d336630a863e8d3f1a7c47d4cd79a163c1478a8edd001e37b25decbbd19b53346528801b1435330e541801b1489068e6618d4318c2068c7044ccd8036239a42ec85d003621aa661ccc31a5a067c6174cc3835206746264c7b9b2a330c0db8dfc81c3039c0708c7a86e7002c1bf837317fd1a26309868893eb184c30889f4831316bc0c48fde998f343c0da8e4099833f6432042ab85560aa44e34b9b805a4c7a1e3c00b067a))))) (q (q (q (ReplayFast.packedGroup 6 0x41e0838d3702be3a020e8c38106f63c7a0adc04f00963382083c16302b635aa038d2f51c45016e0e58071008a14240d8834b020e13fc27d89d7081249e431a86470c8a108c194832703a2016a083c34b00e20114284846703620f4c1e78329064e074c0e88973238e19344dd86350c8a2104098812f134a12f403e842f020e48bc8d886091f4618a440485870342127c71a8e3b0c5a386a24fc9bb17763f4c24f49738c9a26ec42089731369269649b87d713490d2e03880450a120d2c4eb840910fd26ee4e4801b13a50d2e03880450a120d2c4208937064e0a5c0988c6d10fe25ce1fa89e513c210644b949a5926e0bf44f0497387ea279426689ce86970114284864c859303bc7d04071839601c41a59279008a142427d842309fe19143238635081206c4194832703a20a4402dc9b508aa29ec1ae82c90c5212242eb929300f201dc2c58229025600c4107805b0baa06846cd8cc91c3638545118e108bab3c2c6ec8ef10baa33e2148c29108d1252e8e3829686970c9c022850900e2102443f846906520a461878291069509b62ed8de080e3072c022850908ce06c4194832703a6074403891c70c9a18d43228841026204bc171807f00fa01dc0a88c6d006200ac08391b116b22dd413683d3016a09941ae92c91f4618a42c7820f10120c3c24f805b187e06846648b0b1c29202600382d71012376467c85d51e15202628c867885af3c346ed8cfb14463b5a136c0450a121934420813118da18d4097807d2362041c018803302a201fc17184bf10fe4b247d186290b1e09b413282d7061e127e1fa849e85af2d6400389bb05ae14642c4c19f190d0b5e66a8ea505ae1abc729426d808a142423381b11292082c4dd8353129619e428c826c85933f042c4407183a2074c1938329008a142423381b1052e0f4c1e783d70c9a18d43228841136a0b8c4b9835d01661b7422f82c9101211c485e867903f646c400389a5033a359465080711acd26966cb8cc51446383a36ec30f0dba257c1778a0b141a3834504495f9a4a068469a46dd83560b1c94d42c982da117c4dd86dd12be0b240ce86510cf125ce14b80450a122524578897308e20d9c4d280b492e7117c57880450a12119c0d889bb0dba0b240ce89731f4619e24afc9bb0dba06745e84949861e0c644a4494b8ed6257c160894a937737fc28c8e2292bf05dc1fa895e929325341fa89488d0f42ac24b467b9a7a36ac74586e51d3219ec34349b58a9e1f324c1c1a51a6519ee33d913090ff21fc5f6889d834206b4623487f990a38840cf8e7e8cf337fc66a8e7b00e239f20fcc1f303f10b2633c82c88f9b2f7c73f46dd9ad2349c68c8d6b1a6e1464561461f9ad606a464345d594463b522a7c54f034206ac694454f9c06069469e4529982e2e22286c5d51e5d130e0f289ae897b26144c08e0d130507fe2a1809d02121b743ed81ff10fd129e8e191c7092912861c0865c88bf38646ae819d1cdd0506098812f220a050220dc97713d50b266b582c91d81092e212845e845f3cb42358dde82eb26d41d289ba808b273420d804502ea08bc4f18ab70a522b04309811b08321102117c41b0a2e011428684a118da04c4117824b079e2eda125c51709323d746c48f2f049606948e244a187ea145c24c8f5304960e8c2678f290342147a20dc41b108208be0ba80450986145c286851708123ca428f81a1035a06ac71c8c951afe44bc03b8faa808b27340ba84a1008a1f347cb89e2808b145c250849902ea106c1178ab7064e2974294830f094e3c941fe8a9109e210cc02244a78a2e31b4204813109e20112117c3f50a2e128424c81750836129c2788433064e01141178a68894f128428b8175081212f425391a315a912f60ba851709323c9418783271eea293a250c51702ea106c25084bd09870fd41fe8a90897b145c20d84a1081213bc2ab842525f613bc60f44a189de10943108f65030a09e42508077098604ac25e44a18b9e13bc2088b9525c905d64e684a31f2e05d224fc3bd132608645044175939a12844e6849f0c2606c40ba44a1894627a224fc41b093e210419389cd094646142508a4a893f0c9c2a7849f050a2ae22a7c9c3139d127e4e6841b0c3e13c4219849f0a2e12642a7889c8867480409784331f01227652d830f1e55187e30f89cc893f127c44e461f94fa187c5474a7d87fa3e224f4d1ab13d1210e79485191d09106e10189cc85cb0c741878843180a08641de41db992229f20bac4a30c5e146c1c186330af2106c28e81db2066496c8688175074e0b92499c317126525f64be899893ab42643b5497f90860c7418b897e9277308c49d89d498470c64187831d12a52b4e0ce8ca894f702e434c80ba94eb4a040d081ad1881286663e906f1cdd285612683a320c2179c2cf49cd864e09422b5c2230ad5271600d8a2c84a3224432582509387006c4e24991a06e284a49dc30f062624ea4bec01b1321128600d8a1484a30944250496b8b7a190a250d18b07d50f5600d8a1884a3224419482512316006c1ea8a6712d629cc25091ab151525ae53d8ad287ab27548c68a8a84a309448c58a1314520f545218a75146a12848d58a4684a309445098991126a2732128c96b04a2430c4e142518b7a18fc128861912f92b4e3468a8094f70234273842513e62a2a53ac08d09ce10944f98a4693e3) (q (ReplayFast.packedGroup 6 0xa5c8e191c703aa0b24249414b807a2f04022803d0a661934322813900b6282209cc3cf23aa07748ee84fb0ce600ac0958ae0807b04e401e864b00b60c9c0a5829710fe471c194815b05c626ec420829082b70d2c0ff8e09034e31820a5c13900b6052c8e3895c8297070c022832700b6124c330813912ba48047d5842300fe27a4253413982b60c9c02d814b0fee056c022803d064e192c3228635257e0444217823b06ba18243148587007a071c022832702b6052c95f81110c8a18d4217864b04760d74304847d16861c7419486290456099407a8b590cc244948e38b6108ce06c45d4813913c22e942ea82951d122e3c0d588ac8273056c022803d064e1984892864517521c7419492bf022218d4217864b04760d7430486290456016c0e385d708fa099407a8b59238e052c5b08467036221041e288c50ff6096409c8bb1052904e65a185491ffa1a2c09c8a2f0356347212cc48f134908ee04880b51f1e21041b3414b8652471c01e864b0c8a18d402d8045028a070c0e6814b136a27844b988410dba2bc423a415b864e016c12c815b101a1fda0ffc34b0a32068471f415b80b609643fb805b008a09642498059007a191c19387cd04760994194864b0c8a18d423381b101221c740e392bf03fe10b407a8fc902b50b965e88b77058e2e020adcb5902ba20142c382e31642010c14a815b1b6239ac73b8e5b1446337214acb75174a3ff43458139196e37243578dba84b300f419483270c96016c8e181c3136a278442082e312e61b741a5423b808a0c9c02d90af04761f340ea92bf039e04142c589c284770ca4022803d064e192c02d91c3038626d412c864b04761e1427d423b936a192c11d425987a6278211dc973108225241a582e282b712f41a5403d864e00f20a1c8091ce101c60f386950cb6013c0268db91b8618b46de4051852a397a021c93b0b063cfc1be8f54807b01140ad814505ca4afc8e1814300aa01c432685310a2e016c23381b102ba00f419481cd19d22d644da80430a0210d402891291642273c0f383d70d2a0e0c370869b096200ec6c24051808a108c21a89b516b2057423381b108c217bc24889511642273c0f383d70d2a0e0c370869b096200ec01f8d76808726d45ac815d0a2e011423381b1076a0f4c05989c30ca2091c5d9808306e201440f386970da21014021803f00ca08ec3b38d5a8477004c1188d5080a32ecc4da8b5902ba19e40e88ba300a200ec01f8d3883a3260c6fd405180a2019c2508c9d0876010a01ec04500b6056c0a282e5257e470c32685310a2e07340e883d30a0210d4211803d040b090c8108586807b273c11d803b007a29a40d08d2083a3016c038864d0a62056c02a8045028a050c8e182e5257e07345ac832902ba099428b84670362444c12c8501086a108c23085ef092208ec1c682050842020c116865703ce153c34a869b06f607441c081a11c591a6e370865b0962013c0258ce48caf444c0ae848f12b62c9432b865d0d36395c8858e4c84772d640ae804508ce06c411d89cf03ce153c34a86e107ae0e0c32d84b1009633ec0d58ca687af305c5888e2884b31934022814500aa13cc1eb80b104fe07ec3c785b304b210b401b83ab0c4e121a2a7c54f17bd256e4ad8e9906fa3a2a4adc38106f63a3249dc3811391202674c862d1d3d0a56733862d1cd9057614a8a8902b90b960ad91c303860a5a0adc64d0a62016c022815b0f9a0b9233dcbb50cf51f3624980590c521b3c3fb42e58652011402d864d0a62124c1ac81b105ca1c740e3822b04da28ba172c15b00b61fda0adc64d0a62016c022849300e22f3c0ad866113c614042e990ab07b9056e194804500b61934298849306b201c428b829703aa08e42fb862902b609b617282d1077a0c5c503415b852e01140ad858884733fd40a0415b8a9609f45e78bcd1342447423381b102b61404915812f118a03d40038f731416079c3488685027209b46ec415b88ce06c421a845502b604ac019802b24ce0daa0adc07f14b901c632685310a2e016c0228467036220240a291c31266041c49d90af257e1f3419490bf08be01c41c0815b0a020f4c96d81e70d2a1b844ad84b082b742bc85f8517086a13cc05d80b900f200b4105822302b629a42508237047208f43b38d4680e301c47404a69807600f46a3493b9012470c02d895c926724ec611893290131934298805b008a124c02c8809215e07540e786610d9e01ec4f4c62906d52026326853100b62024326853100b601144f48629028225724f4c045092627a4504d20112b927a614b8131025e01fc83d480993420ca4022851708ce06c421a8ff50c5227a450481c7052e11542c4854b0b0e20222a5c1630a9529764d0807d02a2163c40445899d02162471148099416079c34a86e109620e044044a0b9cde18b47434a098926075433089e293d324ec172893293c73fd431490d306d601fc7d549e18522275a0ffc22b0c52159c0ff49c393862f724e7cc8d170206945e846cf81221b3a0aece7302ba058469f49c986f60e0c7a04051939201440258d029393044c033437786ee0df479a42d785ae3bca4e1cc7503562e32404c37d1e391e7e0488199004a1b3a30fc61f1d011b3e38e879f028a066225ec5190356361224fc04d009632ca23ac1d5028a11d4304926d0d9d0d2e74285191e59) (ReplayFast.packedGroup 6 0x2d0217ac09f09b6064a148d1db1725061614881f3030a18e42cd91d909be48020c2c1850523134c8da4273863a0c7c45b418583e6166c9008fab00d601f403f91bf0c720c1c3268093108218840c285910ce620445f58c1f0c522a52136cc5b1cf1096614b84d30b35095e6cb81b7198908a606a869901a507ee2b0858683e707cc0fd822909a6166c32681f30452134c26d801f0a2607ec31b87eb0222042c12b82590fbe03c407a4259803e1fac08580910c9a4aa42158259039e02e403d910725e10966326801f070609645f1807b06ce125c1b58b0306590966947868684af188412c87a8845307cc00f8513085607ec326829704523dfc204801f1efe26d44eb8469214a23f4652422989de3d9420e92fa83a308a40e881a10356348a114ce611aae067470941fb83f6007c0f991bf2402134c7d5807f09b24aa4136864d0c424222105c54b04e6344473941fb8c9a09b411491c303e6007c1668bf5025e04c48828647006600c403f807d02a219cc0ff834f10fe0e0412b820b126244b45d481fb05120b8c28c894f052201340bf8da6852326848eb8b7b17a109b611481f30c9a173c27892e508660a447b2422983e6007c10e864d0452155c7bf812f23ea04c211cc07900fa47ba114ca7b1eca056a10ec1050fd507fe2c48b2d035a068462441fb803e0cb20fbc3fd0d9907d6476801b11b907ce00f851081af035c22f41a99ad232140d48e7e8193108c06490bb092507761fa8050838f29e45c241a7845208ac03e89a8831308c414582a3043a1a8c35541858be618042fd860308464b22083c107094d05fe0bf81ad034230ca0bfcc35034e363a0aecdf314463b7a0adc131025e01dc95941459ac639d40d58f0e8283108c24980c9092a43ac22d41398856124c24a86290dd5041e211814080e3041c0388c54820f06840d68c4281af257c0d5929a8157394c6d381391cdd01c60d38dfc80cb181c24b40459e663b1479089691289010e4218f2c807b398472981391b4d007e01e80450086007c2d785a525ee00040328071237e166c7b3836713d901c628586b308124be466f82cf05c5010e03880431296011401e850b064e01c48d480010812010c03284ef10fe056c1714071807a011403280430a1613bc504406580021932028c97718fe106a021c001008a00f4285864d262e13bc93c921b031201940288367225e010a032d1c324020752028c03d008a00043269317064e0144204832913c226d2028c03d00021934022850b064e4c5c1a692790c8a191c0d881851d5e44bc03c80d703860ca40fd815d0b3208a44f08cd6808727b47ef4001808a00f42f2800125ee48042cd8045007a142c31b919f064e192c000902b0b4a16ac2d785e525ee4804021842b00a2019425b924b255e14d40c285b50a2e119c0d89279243627b45ac84e100f209fc0fd8b6103e6189c2c881ff17aa2ea41bc805b0382000c0f340658a6e1254961849280a300f4022800103864bda021d2e30b35000601e80450bca142c215853100021254249862900864804098807f0dd5010e28b864b0a6214cc0008045007a467c2f2850b09264a34233842b092a17e4314804300ca0a5c1ac832704fa2f340288f93038e27dc1364065808a0c9c233893300a30bd430f8107173a0a5c4d081af038e0df40d8849f143208f4009865d087634da021c637036249e40ea84d7240244bc7c7832900f2035c2c5826504522eac02185d70155010e5ba804302ba444c03880510cf605fc8eb4001807a011429885330c96142c8cf85e50a2e18dc0d88055028a470c0c481c31fbe26d414b85a50b6a16ac1d883b30ce227b4971827f006e01ec06b81f303ee07d40ae84210c4e2c844e78043090e079c5d986910d2a1a5c337865b00ca00ec0008ca3227a35ca07ac4091f42173c3b78648819317bc2f98494807b00f402280f503ba032411c8bf505fe44141a5864c85ff03c48e18fa118da04ac015842f016a0e0c24b4239807a07745cf40c983ba03d401e80450a1214d45fa8b9f238608e406481d5092617dc31490af24f241241ef829922ad077607a81dd1f5631b40ee8fab008a48048df91c3007a142417f8493201e278a0eec1cb008a00f407a859b24d207741c180f10fa20c9c3cf43838bde160432641dd864e31a495f8661028a0772148cc6d1f5507762848535080e124c3e6836a81eb03d401e81dd0b36307c5fa864d24022104194832713c1077607a803d05222e7c326834b025e04c40198031005601fc03e8077016e077405a434b9082107453d41dd8b02083c0ee43319b06067471e42c98ba2173c7c7429587020dd47a44291812203d401e864d05220c9c330871d047610742c08367217a4a3c5f1923722990a4601e80f50c9a011414a8581064e17bc1988290852b00f407a864d008a3e3c0e785cf00d20c9c32485ef0523072c3674259811611c207ac0f5008a142401e85370966441420b41ff88fa11ca001c04d0d221a5434280030cb507768a6910681eb0114284803d0a6e12cc88280f5189d052e6bd819d1c6103d60228509007a14dc25991050a2e119c0d88329064e070c0e392bf16c22d6407a814b03ce1a4434291f3038307046ee414b8e3a2fc4843805a8273288c66a405b99b639646d78e75144639a201ec045007a14cc32686450272016c0a58533008a))) (q (q (ReplayFast.packedGroup 6 0x23c913804106ba03ec05680a7002a002c01f804f07a6480c5e58be9181a2f6c58c8bff16fa1a4c3af86670681013e05380150bf2180c26981cb0a1e043c24b40418012023c02f922706ba151c027923902d6113c93891df00f6020409d820d12560f4c3498040809f002c19e8543174e040c05d8b4d239e48cc25f804e8207002c9018bcb180e3034907869302c61c7c5c140bba41a48bc1b6408f80be00241ae85430b0e023c057c6050a8e0b6c108408f8b6218142d182dd04fe018c9018bcb17d22eb4884826b1049017e32680098a6614c4004400d8a86457a004c64b001a017c29380af223a00245f380bb238618142a382d908da023a05dd1c30c0a151c16c846d017500261e98ba1086a470c302854708360b6432a846d001102ee1ee8b4d24662cfa004cbaf2406002c60380091631017e00685f90c06150c2a28527092a02bc081805f06de474405d8407110902ee293800d0206489c05d41038a4e0f4c913808e8177304c1ee862d169902be293800d244e0bfc047d2031825013e5468bc317d1010690183c6801b00348e78527009e2e842798041011e470c302854705b202bc1068079017502be8e1860505b2106c0918ba1086a040c0b384750a2e002c01f833d0a86151c2a280af04120454913839b2406089c1b78c0d16462ebc233865c822b470c30282d90412059c08180af04ca106c0918ba1086a11d428b800b067a150c2a3854508be489c1cd869306de119c1138b23085a10140e3404f801a473c293804f0b62168c13f8115244e480c5cc8b7d16ca1d245ed41158b62168c13f81150412149c30185f9092a04dc8e7851700160cf42a1854508be489c34983df016202cc3c781250a7249ba08ac547041e08e4279922a809f180c2fc84950c0a17c429f85b10616150c2a290af14ee07541b791d11182206c48e88f3063205dc5b7400d8bf2180c30285f112b2013c10085270a7e14041da820107ae11d4005860502460b6c9138ba9240630345cc8b4b001a2df2027c6030bf204542938495012204dc23984750a2e002c01f86050bfe150c2a385f1244e0b6c5d4811d041e0b84040804f0672196c5cb8b4917ee1a540f3801f0356448c584411d8016181416d85f1175204dc01f85f90b6217fc2a186ed166e01ec0c0833917d22e645a591f103562fda08ac5f90c0618142a1854507ae045408e8a770a4e12540ea836f09190f7e30185f9092a0f7c30285f10a7e11d4005803f0a86151493c841703aa15ec21a836f23e2474432e8909164e2caa21dc23d100d0a062d885a3050228f43b540afa23a082490d8083015e1e3a006c43b001912368e8881a890f2c747cc448589ce13a490b43df95ae0f7a20dc41b113e2e4223ac00b06f60df460044738d624602230c1b703cd115e005833d020a49c422b445f977e2dac0d08b8488af308489c4433862e27c47e843dd87ba2e42217cad1207110b6005803f23ae2e8c11e8728883705940b18b86882f200c1ae8500880f2c9c59744059646002c01f80190cba302a1efcb9102b22d3a027c04f009a2d421eecb13035a2f821ebcaf116662d9c0d28b3487a72ce45ab43c58a2e142412843b380de01a420943b1859219221d0c519035a30e21c1c10b0fd50de60f286b486ef0094035812c83e707cc46f434d8aa61fc218cc313063e23ea13bc1970fc5098e037806d097108ee1738a44846f1a2c27b4229891a12143604153a1f6054a0f9c01b11dd069e1c08376830b0e845b1826281eb113c24c408582c20d32031c1f300c602142a385430c0a16c418591fd01ea084435381cf24d201ec03c858d0c9a08ec4208b37126e06044b78185173103d604285b10c0a07cc18585a3003e25b47c89163031a1442042c64d00c603d4042815b94f621040ad408580c6021432680f5003e2e7c07d81a703a326d429485db03a1069e21080bb1efe144207ac1f3010a193431c857f04b60c2c2fe80f51fc602ac03e913e81eb07cc042825b061619342bf806324223f8c0e889b5227e091c2ed852881270c6446c4085803e03d43268063010a3e3c42081cf00ee01a403d85cf047649a400f8649012617bc2f981a706a642ac0198594834f09dc1ec4085803e021407ac4d30a21021632685d103e6096c31c801f0b0210742f7832504fe33a40d380f50216021482f81ed225a32f207ac5d103e6096c13f903d083a16042f985ef00c6024400f80f5045202cc11b8093092e42ac5f1827789b6144211bc091217a48dc01a8031251e0bd45f14229a40244bc210836717aa2c7c67341a783ca138a07ac0f10a261f4407a41858356360428c8d8680c7018c302818503e616c418540ab8262115c83a4063803e07cc13b8325030a18e48bb829717ea470c8e381ff0c9a19144058071034e08441bc8c6f07620e041fe8519046e0224075822900c5022653a86c280c7152c0558c1502fe2dec01c80891e96018a13bc18507062fd48e381ff03e60c9400f864d0c8e202c0388c6f076208a41f681f3030a2fd48e18a710bb60ecc0978445026200cc2da807f225a418c61883dd03b221940f284c312ce09dc49b43b3803e13bc28843b18c5a17720d3c1a7044601f4098907509de18a42874383830a0a5a1bcc8e705de2352038c07113f10d360ab81651b590d2e63d834b19a606e46d2434b836a06cc65842ff9602) (ReplayFast.packedGroup 6 0x68c5801100020c9c17c4001a316004400084e70a2e273421183270426095428b89cd0a120ca41cf897d024a0404314849106b2414c3328a66824b0e7c2df853d0af2466c4c840118002139c21a8125231622a44118b3d11020e7c26585e724ba133c20f85eb0bc605ec0bc816f24b61cb4398851710c20bac293801107fe40940f482ed0d2207c4327401192b6132c7518e911d3a107c36f80111a86318486492790af505a60da83e8827f05cc81991c5099e0e7c54841258002139c293918b024a0954557813f084603c6521816915f618a424880f1159505a62bc903702a30c944de413f924a2bbc17b87ff0ffa290c09a82a513fa446c19282b3029e26f46ef8db11be23734254829d05422c346478321094a4872092c13f08460544053812482cf059c47540a7920a0e7c31484911222029c1ac83e682cf0c8c497903714fd05460b9814da38a133c1cf8a96827f00c40b9813ba066415455441398bea17f40839040826f0a740444131801218e43609074822b145c4e6408b85be350a018c925123e419c48240018002022c018410f90b2006c43340bba316208a00acba1026204bc90080770056033c2bd4001802a149c5d085010a2e00c41938001139a085c24983590176043c00d82d10779043e1688a48806300c400a85271742140408a842b092a18a409b823f020a44d403b810f0d8e462c57f4137a3160496475892f0646006c81b8a84822b00c400a85271742045411f8105226a01dc087812399ea0476363862d21423a8a08ac1172316246c95a891e821f025c8be40cb91e2006c4704015819600543aa8102802b032c293801501170c9c08140158206043c00a850104be13548c5885110c20bbc15386310af2022c45a410fa316208c44c88a108de218207bc2870f7903c61ac8664819700c429389c2817710cc87a408f835e2f242ed86e70351022e31491a0806314040478527011600c4293850101ee040a045cba1085612542498629071a163c09c807d226900c604785270a02043c07b80bb0a2e273401880090a2e27340468ba10c6e022c08a84e5179e087c078811d0246032c09a83ea824718f418b89f0823b389c96d819f1915022e004808d0c6e022c08ac5fb225a49aa045c57309ca2f3c10f808b0bba0c6461580a7210a22fa07bc25f017744b489a4031974204c4097920100ee00c401586ef016e1694823857b04be02ec86e893301ed022e87a808a821f108489684848117022c48240f19b3e30f40cf8db08197284c7be8946811f140404783270196040c00082170b0d032e193851704a2040a047c0cb0206023c2808505019603c412f8103a3160be206bc491092618a48e4905e8197140404785050856035c20780cb225a417c24a84930abe162c3c640cb8012023421587b7052e13942cc80ca81e30c1c31385990b0d035e280808f0a0a043c8c58213020626d406b83f101e1043e28085050206097a078ca2905de27aa047c57301e2462c04740f18a4e03c4081c95d01f7108489740f7a1ea236448f8285123503c614b89b500be462c05340cb8b1627b205dc0151fa223ec466893511b102be02f81a2815b4a645fc40a792220fc4482408f9102023c44c405fa4f2017a047c5bf0bba4214598405f80be15ea045cf6b104624447ee88c680bf05348fa814e809f05542304041821a1a8200cc4f104e9005630689f4801b0acc218400b8c9604fa004c0091726003402785ff001200541bb84df0aea119c131805906e6015409b805700920024005803f16ba2ee45fd8c1102aa08d4197855306c6194a00ac00d00d601bc02780090116131c02f400d802a013c004800b007e0cf45c98019001a022c0b5922718220dfc0208c2107c20e5422180f1239e119c0418b79045a023c5ae804d02aa41c41af408f801211ec6074041802a013c020839523aa00240208015001a489c608804f011e029c03c840a814f002404585a30a8e1514107820d024e1eaa047c00900160cf440982808083002400a800d01160024601922718222e4c027800b0a86010405383ef07722c5422b808f1119029e00480cb18210106004836d182100360048b9300320054027800b067a12641b390bd08ce00340538083072a30840278543001242f41cc8c1106f2300c005804103be0d0c1f7888a814f002c004839918220dfc01f85430a8e05440b58169168e2f5c5ae80f704821da417387f28083013c1b38009172601045c5808f80122dfa006c00d244e0024608405f8ea6098c02c805700aa00242a18c1117722fec555834c809f0054004852b181d01060048715225e0a4200ac33f001300240358069004601bc02080a700be0d7404784c709f202d4027840b0029023e02f835d001201040538069004602d4027808e814f098c02c80550bf2180c2a186250aea47443f787f10aee304a027c00900d601a4036806f0b6218141e984d3085e013a047c75304c6016402a85430e321c9c39585770d010056029805904c6150c393872b002a1c3a02fc0410c99013e269801c808314cc004805300b2149c30185f90c4a098c02a85430a6247443f787f10f8e00562bb81c4801300249138015009d00260208015001217e430180f524720e2c8ef849a809f304c5ec862d1815010602080af06ba017a020d2270c0a0b6c59b80150302304a00ac05f0012)) (q (ReplayFast.packedGroup 6 0x1c3420983fd04b9085602980550af502f610a86fb064a02f210ac1bf05fe1bd402b805300aa0a2419682150e3204d465d8dc105161dea10ac1bf046a1274259868906ee1d5437f41bf8b7a094c0df87190a0a1c6c7f5870e837f1c3c17f86f506021c1409a83251076094c18185170de2016402b804900a601540618cad037e32d410a852d0c162d4c074835b10790c0e17f86f502de40e4282870f1faa1c62180c63b0c9a1c24062802505fe008c0c886f50de20124029805505d214ac2968a7116b20d2c4d9823d010a006c68342ff864e02f2175c4b304690ba602c805300aa20da088c1111896064216fc57d124506163aa818482c30584073884e82f743240bd849485bb08f412085de85ab192c13442b7854a205c8ce857d104109a6166851083d30d540f4889104d2142c1674269908221ec44482b704d220ec43588a320c2179c2df8986856f0c9c0f4426983d20cac42e41e9856a217412788a303d2210443d86210e421e94192883f056e191c7b7883504b6439445541e9849e18840b788a305aa07a4455850f2356447c21189b083d3107441a862110820ec43248f2f10f6325c45585b9073e09a40f442d589f2415443d42d39bbe06cc74241df8af643240ef42d19c12389c0d581ad1a5a313486491230af504ce099848121650ad61278557049e0b3c12784ef084a188415a82b793e622aa15ac2a5049e46b42dc82cd09de093c4208f8f00c6188420a876b1efa2a0c1928a01137d0a9647382a5103e093c031801b11ee18e415983251192086449490e90a250a96326824f054a0b3c4208901056a230c19289211ede232215ac5d104b6439449342a5999a23da10dc5ef04350a86034806f08260462119c23305ce1da214cc38102ca1962149cf6502590a463a78cba850b146478b428199de37a213ace410a5a38da139c177099a17ac829859d0605098e2ef85e117860fb43c1425d9bda3c541738edc820324cc08042559b2e12ac6d3413382664072127c1e50459054e0a986e48003148c000423580aa41120a7c133029d08b611a8915045a0c9c5364235912a08d456c8173152508d611a8ae321322b7a11ac2350b9e13c41e8823f80c64cb211aca9d046a26bc0f18aba846b08b41928a6c845f006c284850b045e28fc8878a24845f142417b885c845b0bdc17142298b7e4ada113c5810ed507b60f68aa90c9607c210fc1ed155207c427584f51546436454c4205835214da100c317049e0ea418041f1827e2aa40f6d099154d04fe09f895507aa293c192899d07c615f4553413f827e23fc19381ec827f174443b81f1235a04fc55141f1954a21dc0ec91bb153107b61ea8a4e835f425c0d780d483d314ec2cf41c7856a071a0f3c25d19c50406080830c83bf350c65581b51a59031e06f83e5018d074629181a8838f081c16c41c58ae64ada0dec9c514d506be04d808e814f029c43141a98c9600020d1c22f1e4505e6834829902f100062998000833f05cc0bb88fa8013002411440ab801202aa0c3c00920e9060e00482d283030024949417b80122f120bcc0090525059e0048384813b002404e415180123eb20a6c009089504ee00486c082130024084413380121af2091c00922ad040e00482d481ef002462240f180123e8a064c00908e102be00481ec811f00242db403180121822000c00109d200c4047918b1151023e018800109e6023c44c8e0d111d023e018800109e640542de8feb110500c600084e9231600c40478925064e0952047c00109d2462c0188255000213a4018918b02a22b2c15689750ba6096c8728af8806300c48c5800109e6023c064801b015d023e8c5800109e60c9c047403182e6462c00084f30061032615b8a72815f28a47068a34811f0ba448d4031a38a435c55f40018062040c000808f251a140401880af0a0a124c5d0813323162184152875510a102be018808f00020cf48c588a10cea2262053c01b10a9023e00084e700620cf48c588a9167a22041cf8c2d077500c60008527006214040478517139a007c9468493174203da047d18b011e1a7c018852700024a34047918b067a140448d8675123e06f440e859902cd00c600080312316084c053801b067a02a451440a7867a02a453340a591e6006c47140318002112422a84e70a4e023c28b80a50062007c4e682b325320b740c181870386081c064803680631d548c5892511b200c447580a706461b12052c00109ce023c19e80af003e0294049c0f10126231a078c01f04e5029600f90f5124a2414463821f014902be00084550a4e02bc7c7895c81af145c28489cc815f02b414b408f8a4e023c000918b01e24a3428080af0856124c5d0850101ae139419a839303a102be0d880d7015e2e841ab823e81af06c40bc8180811f00048c5852701e24a3428081b104be13540c681230276124c06b814700ee023a09dc755067a04ec0548aa9154211bc510413b93d62afc1428ac6824714040c781b1174244d41928077019a0d5c09140f189ce03c4092821320aa0952078c52701e2112422a817b040a270a078c52709ce05bc224813b029a03c4557413b88aa05bc3aa89c3027615cc52186c513f906060d892a9069e01ec1c9808fa25e023a0bdc1b1015d05e6954913500fe0d3a092c17325562a02008c31f00210406422882906222092008c3171175) (ReplayFast.packedGroup 6 0x7401380bd04060c044e687410e9a1b5c3df874709ce3f4430b874280470064089805900a601541fa8215052100660148327017a01a401180b7016a00a400f82bf003a009c00c8301022601ac02c8057004a0154036806f03962fd45b68089037201c4096912708aa08f40ff81a7009200f40bf887f05ce094c1d0826f18a100f600c803c816f006405b803d804e044c02b805500a6175400e830100d601bc26282d70a3200f473740b78052046409b81cb033202f413980b7051104de01481cb017a2fd40d1921a816f02f400e802700320c040898069004604dc05b87b3113a147a09bc01d004e006418084f11eca1f4c1fa8136834700a40e580bd003e02340358025173e16040968ceb0401066600e802700320c043ce84a323561e9a08cc0bd21ea0c5c7e886150f4d00a601480bd00d2006400e81130046046428784d309de13c41bb80b7052d00a6013874d005202f400e80270032143c87a84d3062e0c7418f830d0e7900a600c81130231006605e80d7004e00648c5874c8033066481c84d3004a0bd401381130e8202f401480190e7e0fc460f41998a2e007405e89cd004e1d04013801d0e8a016402b8515200e1d2c0d1874303323e7440785730bf615ba0d1c02700b2015c3c38f650b561cfc2b685bf0389066601380bd06ee044c0348023016e1cfc1f88bc6803b009c02c8025004601540cc801d0e8208c424985050346064c3a382d51c1a1d0a118c027003a1d040cc811300b2014c11890390a0a1df2118c199017a12cc1bb852b0a62313a00ec0530332142402a81d5017a0bac1bb8059003e01ac034806d00de0c9c00e842b050e126a0dcc29701790666013805900ae01b4037819903721cf439d83250e6e08643b8874a8373009c3ac41998c9a02f419381b90512066413987968373142c16782fe833319341938113017a01ac012802300a60154264819903aa08d41fa89b510fe04b4420921a8347009c3a685bd0a0a1d1c7f58740822701a40378113082104de05e81370fca25ac3cd4137817a26dc3ce861b0ff1044e28b8113017a01a4012802300de04dc193819904a2467c20641378c96009c034806f022640e43a685550e861034296906c822702f40358069004a014c02a806f026e06e409681a30226075406b8410840302f43d782731001068e325841d09f20eca089c113004e1cf405e896b0e9904de0dc806b004a02f40968069004602d4089805300aa01bc5fa9127026e07541e28410826f009c05e873d0e6a0c4c09b852507662104276874d0e8e05dc1004137804e016402a849303461d12089c027017a01ac03480250046014c02a811303aa0c9439b81b9026e04aa0dcc0bd052e2e7c1e7921a82270c9c01383250e6e009c05e80690046044c09bd299016a04dc39a4113817a01962968062804f009c034806f082201bc035806900da06e456680652436174c7c881b1004e044c01281190d524a6481e41b980d602f40d88027004a014c02a80d904ba046414982e914e226cc1ba81b9052e0d2c118812b224e0afc0ff804905ce05fc12a4293822606c4269903884bb009c034806f0821019603580bd00d206c40138025004606440898065016e0a5c09682690c9906e605e805300aa097418181a1095501960898027036202f4035806f0c9a018c20088410a1e0ddc263806505b5009e3258026805301ac034802900da01bc90d8acd220e1602013c1130a56044c0358069004a008c014806f0a4e0a8414984d9004e02dc0dc812d06a21a0a013c1130542149c14981b1004a008c0c8806b004e01b403783110b220c8c09582b30656083416c432b82260a8401281b10046149c149819104b6174c8c590e510290c8e035806900b2015c036806f22b606e42b78acd02a20c942eb4311822614b4011852700d206c401282a105260bd402e802900de0d4a149c0bd00d600945fa921b05262e7a150c2a10226119c0d885148543044c02980550622044c0d890390a0a462c32587f88373166c05e411380d201bc0dc8411017a016402a82a109260cac0ec87ed02261f2a0dcc2a1036201ac03480250046014c02a806f065e02dc206857b0a6e40e419184e70259044e15081b100b20094011805300aa044c148846b026a341406181b91c6606441928774865f06c402a80530046009419c84e9065d0a86150833f20da0cd4035806f098d0cfe0d880250046014c02a8339832615ea150c2a1066b14c4197c05500a61c4a150c069004602dc0d880250542449c191432b80b2015474b8db11d461c2c813432392ba02f2188c5270b850c3639a92990e710c0e02b805300aa09746c881b7197d0c0644882a484bb015c029805504b90bfe035805900aa01bc28584c70925094e129875685131e2c00d87a084bb368466781b91bf1094e00d875a8467055c1194235845e1e8a032c05900aa17f4032404980921bcc40342158ea23d120fbc0590f960154036806f0f9e16442be8df72356447c7ad8f4f032e11ac0fb41bf80b20154035806f098e124c0298113032e128c3ea40bd817a1ccc32580bd0e661c8417f86f500a6015410a857b20724cb416781be842b0bfc10a903909a604641f691990e4d085639082ff0a2202f439982cd1efe06fe38b92cb0e1902f617f86f500d2015c02a806f037e085481c8705017a1c842aa871720da)))) (q (q (q (ReplayFast.packedGroup 6 0x2c23385870c4210d48d5911f0c62059419e803f06fa41042ee85df05ba432407587c5064a08ac0fe801d08ce09a47218df71dc603fc119401d86fa05bc08285c520aa47140c9869d0cee025c28c8b24802718d43108133003a11e406885fd064a11f425a800b0846161c420864b004a113c229858108a231bc56284091762324c9298bc304c62f745aa8887171a3d6c64d86c71bee2fac0ab85ed00250096310802508a20c2c22685b50676049a012c02f0eaa0092017c8410ba23e443e281ff1015009600585871082192c3e282111f1e3f941a8895d008a198c020876a803b18d431084230c9600c415d80810c6a1884211813b08ee05ec42082430846118c31080490c6a00c419282bb0572002c0128029066e175c00e4025896a00bc1b5401d8c8e023a005c00b004a3d9c31a8621084618a401882b90cfa2104325805f01360d94121801d1f9a0c1c042409d893a15a2042c409064e1444083813908fe2d84042912312ba258407c4085881232242bd808480bf002c31a8621084618a4018864b00be026e15d832701031444311405f8016009403c86290cfa18d47b3807d01560204192805f0c9621042098621084600c415c85670aba090c1249041042211fc23b832713b606fc2bd8b5916c202164868cd680bf18d4310800b084618a401882bb05722104325818113361f6c1218261013a4104047847f08ee026c193857b12ba0ada012c6350c42108c314803105760ae433e88410b42191c13c801d00fa061c1e48243064a266a00ec591218e0c94111400b8c42192c012805f1ece1684005845122ee0c942fe80b717fa438c2b5400b82de192c193850f0c4221041d8800b010a02b405082a5003a234c8c68922815b02b48198a3f074a2902056ca3903e219b451b40a1837607c482a8aeb1fee2bb2042cd3b237e02da005c64b1082002c0f4405f864e0214325850f004a1f143238841015a10240508f911016083c02f823902e902863108635029e0c94325850f0f8a210410880a1005e02e406a89690af61dac45b918d11710286420864b081218d4310805500620aec0a783250a1e1f1401480e1133616ac07b80a10af6056c0bac2b7121a26d207bc86f01a610842b74085804a191c3108635015a0c1c018810917de1dfc04240e18c6a423c1b4928300fe02ac402400b803a002a056c5fd0f8a191c4208327010a096c7c8880b03fe0c2a042c64b0a1e1f1442082110d4e25a4100876b008202141528ff7117901063ee81e8804b009415986210c96160405b82d917fa1f1410640259082192c01281e906020104042c1732066415410f40418c960acc4208af5037a2fca012c6471082192c31a8025001601040a3884117f20c9415984a91082192c19382010a1e25740828193012e102417981750b523c141378c94808321040a38bf90f8a0acc32582d9041a020403c841305e621fa012c32505661f14254801d02de4a6419380ad0616143c02085ad04c2038416c8185041a03d40408079082603dc012857b11fa021466b42019082192c0a389710ed63fdc4ab41479082192c19385d1064a096c3e2800b1f22202c7d981ff25320c2c031820f057601f41238239028e14a42bd82de83ff0c1c4ed8ac500f22f4a0fec53b0b76183c2be92252356466488f854d03fa3f8c3258197022221044cf83fd076e26e47b6897080e7271c52086130b7601cc2be894103ef4b9c2a64049860a01220f3c99303ee079c4ca41f7a316192c4cc41e7a346265a0e8c0710779071600f843711c2233c98488da834b234400d88ce8163069474240578162015a0dfc5d1224615020dec5bf0b762ab2012c0251ced06e63c8889682d305a42be8a9e82d3285c0b4801b149905a60b482b3153e16ec232416993b21b1450b416787461f5c1fa8169238905860de81119126058404681670c9606e408884fb0b0106e619289ad02ce192c11689650b820a741108ab882cf2b7430681670ab225920b3cadd0222172454d416193de2b6c8c68a2c82232b6c12d85d321c9038e32581110a0a467c8c58b3d0e5a1cc40718611093a145c319862f0b0630b42f08161051d04460dc80e30c22044431c84b3093a18bc2bc88a70c52059c3aa88490d12216a0dcc1b901c6184432581110c7212cc24e862f0af222d431481670eaa214434488608373405407141118c96044407180a705f2467c0d4d0150fb1044617c908501c712cc24e91ab112d03860708e6b01c63182077c5ad0b4e03bc07b40bb8176192c15281111031069e29380218a6614c40cc40199eca063c01080188347023420a4111a346208200cc0190221066e00c81d0833300641024001803200020bfc01903cd04de00c81a8824f006433f41198032066a089c0191a0102f600c8426816f006415540898032279a006c0190019020e00c871080e3006410b406f8032097a036c0190f9101ae00c87ba80d300643d8405980321b2202bc0190f55015600c87a480a70064800404980321e6201ec0190f2900de00c86ee8053006401b40278032020a012c2851e29008e00c8455024e0eba00ec5172066133c1cf81f0803302f4013801d0046044c00c87c7004a00a418081bf10820b3c3da866d0fd1008e01280230c96044c00c81f680470094325801d004e01ac0378301098a008a014c64b004b014c02c81130032) (ReplayFast.packedGroup 6 0x16612d80550bfa0c9c192830b0bf6202c5e7827d01061374050859b0f8a18a405d820f068a01e483e871280ab0164054825b10162f3c13e844500aa3eac03e864d260621e43e24055888a45dc1858055041e17d403e813080b302c4054880b179e2f3413e86392532081c09d8059064a0c9c86488f90b0e02340848193012e19340d38beb0d8e02ea058cbcd04fa02c41b080c9864a33a2058c0b114064a6409d8639011a0424054880b0c9a2f3c94c827d040e016419380c880b33e1c02c84d5249503260c98097167619a40d387128163096c4058aff050616e430c91ff063a18fa054c27d179a1d5417083610143161c3aa880b0106166c06391ff1e360276177886122f2217a041c1a70c9901d689482430ad901ae0c980970e25019e22780f5263203f200cc1b105a2077c0ce80b0800b02a400c8005013900660028dcb01420062002c06b000a372c6d78d1b197237740e080c70596019c6da406b800a099465c8dcb007a0c240c78fab1b5e01dc192806b00ea1bb2002c755007a36bc0c7818d001a17ec65c832500d600142e980b302a20a7c04182091ba617346fa862d1bde19ac0b585970755001601e912f000a45a2035cddd1b9630ec13e81ad010e33a46df40059b5e31cc65c8dcb007a44bc03c807b031e0634006808d01ba0c24183806b0eba09ec002906a815f06b46d740a9822600f40c7832501a902866ee826b04de36d461d90af1972019e192883b19d2019a04ec03d1b96377400c826f18763e3c9348deb039e01dc6d7826b1b6a09c465c81c1063e3eac89a88411f7236fc14582b3064a27042ed8464803300f46e58cb91b5e00641928307104e20ec1458dbf19d20bb416c82a7018d00666e9803d022632e46e58ddd16be07040d68c3b039e3e3c03d807900ee45a41d68fab0db241ac00c808d05b2060c1068fb903d636fc0c4855101390016132810516be09fc0578dd31f9636fc15186ab000a02765af862b0b1a03246fa862d1bdd00162a8855b0aca06246fa8de5000a2d1203acdd31f5646fc03e8def041e0b840f58dbf0312154431691c91be9019e1458dbe809b01345b9405d80ba019c41c8d4900c1019e054876b00ce187403a40678152017404e8c6f0ed6188437b86f9076a447c2be91ab0c620cf40b2837d211617742ef82dd106224e4075868d00cd01d61fd80c680c33fac416405d80c201d4054876b1eca0eb421280a11052063c2dd911f0afa46ac19e849d0d06177403b83ed00b9028603080d10ed60bdc32588390c2a028432040d180c21dac01791a310590186582864b00ea2c1443a80a901a2039c03080bb064a20ec2e082ad0346222a030c0610b82068a068c0d101c20c9441d829d244903862e080e081cf031c18d8773116503462e082f901a2038608f88b281a3171c66c40759066034444d80750c96111c01740d181a222a400587d881a322947bc80c701a221a418a903481a30c9433e883b10b6229c81b8577114901d603a88a88153462c054883b09f220e427c84ed115222cc2e38a15111d02a627c80a9064a21c2054c4f905ee0be417b84f9015203444ff83150f01034642b80a989da13e4068885b05ee02a466040d185ee2ba42b140c7818e2144068864b005d034642391a31099031e84c884c815700fc44040a9815202aa05cc0811849024e00f8092809f036c02740b78b6603ba056c52f026d020e0bf80828007055400140ab90a6218418a8826815302a418b86ac815324f418f8a128143342c17c409b807e029a047c319118d02163b58313063e2a2a02fc12500bd02065fa912303a607343fb40738966050202fc19f124901261ba80c6805f462c0174025804a466a01fc041217200fc8cc88b28083192c31d802f008201248d18cf7112d012601f80410c7600bc21a8049008218ec8d1802e80930e742df87230e4a3dd47c285e1095a12bc07380a907ce46741a485852101011614e85e0808300fc8cc888a804300847e2403fa1720fc444783b50063192c4b0402f83d222ba012c5e709a100767f9800c802716ec5f9400b8c9600742dd800b0c1e15f40fb400b8016004c088824f003a00941da85bb0a76183c2be91ab223e18c425784ad05ba15342ee91a30bbe100c01783a70f8619da017c59f0996099c20f87610ced0096572824e803b002c00981110c96093c193891702ce2af2009c0130c960792009c3270a2e004c0cb801d064a07f4039868913f5007628b81970c221064583851b0a3a41748d585e90bb60b0c19290d713120a3446b40138a2e065c7cb8517032e18448d58755022e110420c8ac880170074009864b001621048cc802523f232645584013803a1f143258013064e143c00585871082188431d8635152a00bc2e8832504b618ac115814f1dc6439478d8df7004a08ea017cf3305ee31bc2ef80eb005e1dac135826f1d92326c5fc8210805f183c83f898b23561dcc2a6803f06f60b740b282c506420efc35c92630eda196a00ec64b00260c9c287800b0b0e210417b863b028e06f400e860f0afa41fc4c591ab0a9a3ccc2ef85dd007e0b7439782c5064203ac3b286b70531004e193864b00162104009801d004a2bf45228219064a26fa012c841004a467450f8ab3206e0c944d1402590822f0c2bc866d116100765568af515ee15e48ce40138b7615f4307864b0026)) (q (ReplayFast.packedGroup 6 0x2cec077ccaf0b3503ae00580010a1214ac71e80311bdd039e74d8ea10d3a057c0ac8d41219236ba070c0810b8503766578bbc81970f947ed86d48163002c49290991245029e00589d5128d029601f8872813f024402a400b8c96002a02ec05d1055026e03181d91d0901c601f8168801b2b1408280910bf62fbc36c844500ee00340e74069a0ee0202022c3cb0fe900860d380450a0a492c03880e32056467c03983910a6a00845c5809f08ce026c0588069014a029c0f94069803e023403485990b0e032c95280d10036298c1de83f10af23d62065c58703de457c62e40b1834e062c05880cb0e26448c64940cb91be0fc406540b18316069c05880a50c96032c1f885551221032e74d8d7d03563c9a058c18b034e029448383f11bd635f40a982ef1e25029e1f88f56814b1c4c891859a8137141402281a7249601c424e80a7233e141402281a700e605a4308924b00e200845c5849d01360bbc052864b2316084a052c64b0eaa3f444ef409b82d2184431940718a0a10ac2c984930d1e0662010c5050041011603881a7008901c60d381c3234d0116282919f234e45443f3905e808315f4068403189824324085905f0b96166a017c7790af50096326800b804a002c00f802e801700bc02080310016011442581d900e20bf40b440718082002c018804510960764012806300e20b3c0ca4071a0f21ee4668404590820094031932d0082002c17181d9004a018c0ca8a650f720582020c031001600940fa82a5005e018c01781a50c26010446d82a71082032c08d8b0714ae10dc35d80a48083006c420802f01d60712018c04100160094018807100360a9402280630cda0b3c47a407180620a94020802500c6011433682cf11c900c6020800b004a01c401890a5137501c6020800b00e2283c022802500c60b3c3368a0c80e3002c012801b0062274c17782b502fa03cc0ca8e1e808b002c1718031019633dc0f9403187fa4044020400b804a002c017801f056a00c41fe901100160094017801f056a018c1678031008a3fdc48b4045a54a33dc4874031804a002c017801f056a018c99682cf02d2065c53291ab12050096012800b064e0ad404692f1056600c40228169032e18448d5862f0af21d5408b8a57027e16645594045804a002c19382b5006200bc04682b314fa4b2c8ce89dd0af224642cc8912806300bc046800b25e20c9c19282b309de46b42ab85b90d4e068c60d8227053a268c4ee88ca804b00bc03888410136006c0128045016224fc2e0803101c23342058c01b108200bc2ab82731435011600d802f0b7e19b402280b101ba038627781a301a103764728f7d128102c600d80b0808b00bc336801b008a02c62ab8ff714810116017866d07fa2104077801b0b7e0ff44a0804506522632012c09b00e22104017884b0b7e00942ab82cf056a039c44840259096006c0178a3f073e05dc01280e10652037204dc071108202c404d8a5314c20abc66140e182fa133a058c071059a46b416484ef108200bc2048469183d026e0388841005e026c3368a4b2346295204dca5107fa16fc2ee857d03b501c6127802f013610040388197016211a428d40b1803610040388197014f46ac0684071849e05a41fe80a70036461424e84a314564674808857911c201c451940a7849e0ff48c2849d04ee4674808857903a223c204dc24f005e026c0cb8611014e106428e86a521ad029e8d581da8137093c0b0827314de468c52d403186260f0a017c0310136031c200864b1082002c07b802e813700c4325884101360bbc42c82bf0582038204dc7ad037100c60208031014e20aa018c5c1013620ec0188044814f174402080a704b6439443e409b8082026c19280a681370c9404d405d80ba20ba04dc841021e026c063864b01621f649788225058203d2058c613005e02c420c897a8137192c01783250136100442080f7821e1f640cb80b1235621b207ac01b01a103ce12782b5032a09a2077c4ef084a4bec2048c1e81d71004325823e81cf039c1178fdd14c1039e4a1801b129903764c781e681a30384068918b148d034606888e910be192c52280dd1422002c20089dd143d03760ec8f7d0ed609cc2e88a41235a46ec51840d190be0374068800b148228440bb91c5144d038642f80e1148a007c47481d90a3e0fd451340e19396217c32590c5148d037652386bf0c860c9c50840d181a228ec42f801f0c96100450f8a7d148903462859317143e192c52282cf146233dc51340c99a3606dc65440bb89662e2a058c4190c22065c00d877720ba2c1c220824105520ac48b540a9803e031a050c5a10535021e3f08ebb05963c3a03aca0500b606ac66d8e59051639a202dcd591aaa0a2c654405980f24c0a02ac27d00b203243aa825b00aa17f4185805b064e0414192907716b6202c32681a7219201d460d877b017501d606c864d034e432413e82090bf617bc5e6808700ea18a4050812908b614d425d80f3004d02860508199072e04740ae8d0e814305ac8718ff90ad9021e32681a7219218ac043816b096604b2043c58704161c4c334800e80b70c9c02c827d04b601542fe830b0bf6202c5e780c90eaa4324082864d034e137487b8cf500b633cc7878c811da23b9c0d6808680b3096c02a828310160c9c02c864d010617f41858445237e309c10d912b0331) (ReplayFast.packedGroup 6 0x10402f895c80cf479c13e405f8036002c5cd808523863eac64f807d2606040200ac7c1020a0462005c01b010a002c00a91c300ce04f4020912300be2fd200ac00b0082006c0428b9f034e026c020801b010a00540b8806305a1017e0d380628017006c020800b010a017c168808f8a22000428a405f810a05c40b9805f063a2742005c00b0082006c042809317ea066c04740938016010400d80852246024c0cd8131173d024e020801b010a023e08181d90012147a017c08f062e0c3c06e40158126039a005c0150c6e49d4020801b005e448c0058296805f010400d80190109005600d8041010a0054051811b01fa00bc89182968147006c0428015008202660d38b9e8127006c02090c5010a1ba44e9401b803e049c054801f018a03aa00bc085064e0ca40418093231604740938c1b0146006c126801724c1024e8c5811d053a006e053801b019502168c5811101e6021406d80de810b0acc00980b8801f2c3c00740478362077a00ac1b10029010e6788dcf036e39c201bcc9f004733d4163808a802f48940424011839241da005c1a7002243240058067054a010c8258037025d00460a391230282069c0118047002e0042023c107008e024a011d123179e2f3409781230ba606ba008c147224605040d38023025e2f3c0084023a24605040a381a7004600460858011008f07645944037879a05e2011d123179e2f340e3812316b6174c05b8099004600dc0744017a24601bc15980e9002e0c2c22a85a702f2011a0a3d12317ea050604b810503220c9476c4119a246025c2cd81a712ba018c269811880b7281402d82c719e63b441458ee68253023c18b812881b3268477c80d8827f1304002413d962e12ac12b413b8a2e00844e6413988de029a02bccc71d4d00a62e9909300ae00a2020c041024d017621a803f00b903ae1a380ea80830d1c36587010272006c38180410c1a16f42ee86310bbe18bc1fc83f3087504e609386131fa100c600c80310e250306060871281b7463405c408f94aa426406d400ba4e2002a008c011011d04c60d890c90b850076159801c80cf0b4c713400b8016019a041c00b01050276005809c8127002c049405f8016017a055c00b015502160058084811f002c047412f8016140a080c00b020104a60058212824f002c17c412580162cf2090c00b12fd01460058050823b002c4be411b80160782088c00b0d3d042e00583c08213002c6a4410780160e3a081c00b143903fe005878081fb002c98c40f98016148207bc00b14cd03d60058ac681e7002c47540f1801620e2077c00b10c103ae005887081d3002c27e40e780162a1a06fc00b11b1037600589de81b7002c52c40cb8016254a05cc00b125902c600589c0815f002c567408780162ad2034c00b15e5013e00588b28097002c573404980162afa00bc00b09fd002600581dc8007021c63840018a0a142400480b1000600040b791c48007002c2848505000205bc004890b1fe22442000c00b00060024296852b0002142428285170102336c74d8ea11c0e0e0400b8daf09163a541f2890b0196244200bc00b000600042968e9b0a563a841c0808119b6037c703850901d60024233851702b2005c37e81211d2a1a2c21a848909062e7c73a862d22923aa47278103030604ba001c00b001214b429580010a12119c28b804b034202e45cf8e371c7a037c864838102c63674027869100061a1409e82f11c39005e0248017046d012e005850900020204004852d0a5614142338517015e01a424590c90096052c14a833101b6332c69583e5087a10e448590131221036e0ce8ca907ca242c7b486d480d3002c2338509000214ac2968009015e377421f8e2501d2145c03440af8102145c13a8f511a122dc40b180db219237ac034d0190df9012e0408467091643240a58b7106ea01a40ce8d83009632a2034c3751c7a332c025c163096201243714009801600240008081001600240008509009500262828509032a0c9400580010a1201a4004804b8b8643245cf400980161414284800101e6002c282850902de00040348009250e012c2cd8091023202bc06e831d238a261206ec00b238a26f2057c00b13560c744c0404b801614242828195000201a41839287015e03ac004852d158a02fc6d7804b011a03c432f89a7247a26aa025c00b0a121414562800100d202bc94380bf18be00e42958ea11b5e05642968c1f16d2012c2338517240210d473a84a1047a302205fc1b712f1002600580010a1214140348009015f336c05780bf250e06ac0d68ca9158a307205fd0c901b902be66d85c31996432456940098016000428480690a0a030c057816f02e205cc2e18acb14be002486289e4815f002c284800100d2141405780bf2192170c0ca9201158a0c1c94384a918120a2c72c81b71b7d02fe00580010a1201a42828b9f032a4734184859b00ea088c6748b1a815f002c00085090a56141421a80bf076a02bc7038fe501ce03bc36940e78016141428491cd032a00042968e9b01d601a48648ac5250e1d8c1838c09029a0a2c314822b1cb102be0058435017e0ed4284800100d214ac28281b701ce43242e18ac5250e02bc61d40eb8f120af2073d0ad08ba166c121876f195e2e7a05fc00b017e030c296852b0002142428284670a2e039c0eb81b701d61a7413a8deb01e7))) (q (q (ReplayFast.packedGroup 6 0x3bbc01380910fd62f8c92c8006805f00c40148025034e000c0e7859a8037009400d801f004e0c9c0188091005d00c604c8024804f009c0124029804a069c2cd8025034e2e7c01280910052007c00d8327005f1984044402980f601e403b80ed010a417c0148025034e1c4c016c02500060c1c00686a68053024400492a90111005e014801680574a1c0424023801e03fc18f831301ed004e09f803c801f462c020800f0566004c027400f8012000c011800f0212047a007c00f018d008e016802b004500b60128009018e008c0108003063616f403088328057031c18d80090006020c418805d105e1e4c419811302720212011c009000603c43b9804e801f013c8c680ee801b066c0e5852d001a025c8918be50842033a006c1cb001a2cec0cd808519da00340e5819b00562f9401180771f5608740018b5916760214016875d1f72003a016c5db0a56010c3168281028500ae0e5800d03360004210802322b20f6c847858722520e4c846912d0ae246547d54023843a000c0e7400d833600040e580850b3649fc296852b00461fac00181cf068a33b4006842117a9008e2cd8091039600cc0448009031a023a00ec01d00e202ac0929182803b15cc011918b0039008e2aa8015033615cc2838505004603ec12c8117256a07b411480f4804702140708149173d00760b48229009100560108023003a001400a912300821f040828027834e166a00ec13b003a01bc0204023804e02140d380230e25009e011801d03a9008e00d84c10009007609d818b0081006e09d8327008100660ca80048023021473a801919e6004436d8e1d0366374a00cc085036a06dc70e84c11ba5002e0d38080800b001431c8041000a020c15e4005804a002c09b800500ae0212005c005010a0094298857b008e045c8598b9f01c5001604280052192002c0124005a246001400d802500320024010808d026e42b41c481270352043a00dc01b064a41a200dc005224600940cc8019852e038a002c025010a0014005c1a718510016002802521660662002c0050012002c01280ad18520212002c0250106001429b91230712010415981790b4e0c2a005c3250db50016041808d010a04cc6144003804a002c001801f010a001402a9123003204dc0184019803e021400c91bf034e1432002c00b0006007c000801d0982006c0cd852d0a5600140058003003e02146768b5904ca007c04282f7250e051411e80230bb200bc6a08ea11b5e00ec16383811e961ae48668320804735f40d58e9a801b176c021862d1ea10016296801d0336002c00f825b088a3eac082807705ea001422c912d07ee44bc5f24005803a002c7d5807700fa041412d84450a56066c0029303012202f4897400580020074005801f001a14ac12d84450336116c7d5807700fe006c2968b590982021401a87c5004649cc0fc9129000a33b40078bf1036e0392011c25b16b60d42006c00b1f5601f412d8445001a10a40169302803b00040cd800b003e021412d830b021a038200dc19b0016007c8918bf5002b0c9483b4003864e0c9400d80d50016031c12d800316b600fc055917910f9000e00a801b064e0c9441d8085004a002c063825b000601e403e86ed20be3eac6748247006e14b40114003802a006c19380250006008426083251076021400580c704b600742228fab00ee1bb404a8ce90a5a44b4011c09d05f6010c13685db0e0d007601084c1031a0c9441d80850016031c01b82f5007e0074052885503da030c17781351961007600580c7006e14ac0b6852d16b22d840d3851704b6174c05983f704fe00741c3805319d20dc45a18b2105ca20f401d809d12c5000e19383250f8a088c00a8ac5195e20ec042800b018e000c01185a88007002c0128327064a00545628002803b009c295816c8007066c001401580360c9c192802522ee0054005912300b2033200dc327064a0094005802d0036448c981807901a5006e192801b002b0c9400581a7010a04c4001c0c7002a33a4001401b805600b441d800b018e027c04b809103364c0c13e807d19d204ac02d4015818e016c41d400b864a0acc1938085001603e45f980f9219a02c404381e3015d002e1939299064a0094005818d003a17ec0419077038e01b42968b590a560084315875d19d21d54864818f010a023405e81510ab60054068804b0b7a006a025c04b08de01a200dc005219a04d40344015810615f4007400b864e4a647f28755020a2b140148055011e03e4159803f17e621f2004c01b00162e6c0ca80410012134c00a82591836014460f85db17d6019c005801b020a1f048e1808502024a1a02fcc37036e3062028c52d0049005600480150016006c3f59123070608740ca84d317360104042806523ce001a00ac00b00361fac8918383012208740ca800909a60104042801524d202d42108006802b00246e380150012002c00d87eb0f12448c1c1821d032a136c2698041010a001c63481230659001e5ea800717e200be0d580c8800f001c5e885db18c900566e3800b0036448c1c1821d032a136c2698041010a018c296852b02da4a1c2b9801b00161e24891821d00820144114802f0ba602cc1ec8123048a01d409040098036002c0208085002a08741c19123193e022c0d58713006e069c75789bb00123a7200ac05f0036002c00a804080bf) (ReplayFast.packedGroup 3 0x307c0068019064a41dc2608011002e317c05f8c1c80230094295851700022734260820b010a14b40d38c1f001a2f9400e843500320c9483b8c1b01b200e400d81ad04de004c008804d1d42029c11e81350941006e01285170002273426081a70055006601285170002273404284c1000e04140d387c1250e04a41f88022802f017c62b4001800e2cec0128007017600040108105034e066400c801f00e604b400b8332803300940008007017606640d38018802f06c41938661002d00660608084800f009400d8007002a00bc00c40078062006c0428029004a069c29680010a5613040178009032a4aa404684db0496)) (q (ReplayFast.packedGroup 2 0xe000800b004900060038025034e145c0828001139a13040428003002a01aa001c0250a2e00044e680090006023a004c0250a2e00044e68007020a00b43f5400389b2001c08280250a2e00044e6852d0f12069c5f2800d00061dfc13e80090f820cb405081fb03050036012851700022734042852d034e) (ReplayFast.packedGroup 1 0x78001000e00940d3800301ae121c0708084800700940d3800117ea001c002801f022a023400181d5174212cc84580450331))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27118 : (runProg 6 (evenMask 217) (s27118,get4 s27118 0) p27118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h60 h63 h64 h78 h91 h95 h96 h103 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u95 Z1636 95) 96) 128)
  have u92 := (R u128 (R u96 (R u95 Z1639 95) 96) 128)
  have u88 := (R u128 (R u96 (R u95 Z1641 95) 96) 128)
  have u80 := (R u128 (R u96 (R u95 Z1642 95) 96) 128)
  have u53 := Z2719
  have u117 := Z2720
  have u55 := (R u63 (R u56 (R u53 Z2808 53) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u191 := (R (R u63 (R (R (R (R Z3232 u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s27118 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z885,Z5401,Z885,Z885⟩,⟨(R u56 Z2047 56),Z6654,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2940 121),(R Z7300 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4847 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1125 u88 88),Z5564,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2225,(R (R Z6835 u46 46) u92 92),Z2225,Z2225⟩,⟨Z3418,(R (R Z7448 u80 80) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z404 1),Z4995,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1472 u61 61) u157 157),Z5958,(R (R Z1472 u61 61) u157 157),(R (R Z1472 u61 61) u157 157)⟩,⟨(R Z2399 u78 78),(R Z7013 u47 47),(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨(R (R Z3989 u78 78) u91 91),(R Z7671 u88 88),(R (R Z3989 u78 78) u91 91),(R (R Z3989 u78 78) u91 91)⟩⟩,⟨⟨Z619,(R Z5197 u103 103),Z619,Z619⟩,⟨(R u4 Z1836 4),(R Z6298 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u60 Z2681 60),Z7161,(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4745 u78 78) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R Z5452 u91 91),Z942,Z942⟩,⟨(R u57 Z2102 57),(R Z6733 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2978 121),(R Z7356 u94 94),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z225,(R Z4874 u78 78),Z225,Z225⟩,⟨(R u56 Z1192 56),Z5670,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u60 Z2245 60),(R Z6891 u94 94),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3498,(R (R Z7479 u46 46) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z464,Z5029,Z464,Z464⟩,⟨(R Z1522 u32 32),Z6046,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7054,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨(R Z4024 u78 78),(R (R Z7745 u47 47) u94 94),(R Z4024 u78 78),(R Z4024 u78 78)⟩⟩,⟨⟨Z655,Z5251,Z655,Z655⟩,⟨(R u53 Z1883 53),(R Z6362 u94 94),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2737 117),(R Z7189 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z4392⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4778 u78 78) u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5482 u91 91) u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2159 u46 46) u170 170),(R Z6767 u88 88),(R (R Z2159 u46 46) u170 170),(R (R Z2159 u46 46) u170 170)⟩,⟨(R (R (R (R Z3181 u46 46) u61 61) u64 64) u190 190),(R (R Z7392 u46 46) u47 47),(R (R (R (R Z3181 u46 46) u61 61) u64 64) u190 190),(R (R (R (R Z3181 u46 46) u61 61) u64 64) u190 190)⟩⟩,⟨⟨Z290,Z4912,Z290,Z290⟩,⟨Z1290,(R Z5717 u103 103),Z1290,Z1290⟩,⟨(R Z2291 u124 124),(R Z6920 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3632,(R Z7526 u94 94),Z3632,Z3632⟩⟩,⟨⟨Z523,(R Z5094 u91 91),Z523,Z523⟩,⟨Z1726,Z6138,Z1726,Z1726⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7078 u46 46) u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z4080 u103 103),Z7810,(R Z4080 u103 103),(R Z4080 u103 103)⟩⟩,⟨⟨(R (R (R Z731 u31 31) u47 47) u143 143),(R Z5301 u114 114),(R (R (R Z731 u31 31) u47 47) u143 143),(R (R (R Z731 u31 31) u47 47) u143 143)⟩,⟨Z1954,(R (R Z6456 u88 88) u94 94),Z1954,Z1954⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z7224 u47 47),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,Z4508⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4811 u78 78) u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R Z5535 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2186,(R (R Z6790 u47 47) u80 80),Z2186,Z2186⟩,⟨Z3359,(R (R (R Z7424 u80 80) u88 88) u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z345 4),(R Z4956 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5769,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2345,(R Z6961 u94 94),Z2345,Z2345⟩,⟨Z3727,(R Z7628 u46 46),Z3727,Z3727⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5142 u103 103) u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1788,(R Z6222 u47 47),Z1788,Z1788⟩,⟨Z2648,(R Z7123 u92 92),Z2648,Z2648⟩,Z4151⟩,⟨⟨Z780,(R Z5363 u103 103),Z780,Z780⟩,⟨Z1975,(R Z6550 u94 94),Z1975,Z1975⟩,⟨(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),(R Z7255 u94 94),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184)⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4666,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z901,(R (R Z5420 u91 91) u103 103),Z901,Z901⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6674 u46 46),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2945 121),(R (R Z7304 u47 47) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4852 u78 78) u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,(R Z5572 u114 114),Z1129,Z1129⟩,⟨Z2232,(R (R Z6844 u46 46) u94 94),Z2232,Z2232⟩,⟨Z3425,(R Z7461 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z422 65),(R Z5003 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1487 95),(R Z5982 u88 88),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2434,(R Z7023 u46 46),Z2434,Z2434⟩,⟨(R Z3996 u78 78),(R (R Z7683 u46 46) u88 88),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩,⟨⟨Z640,(R Z5202 u114 114),Z640,Z640⟩,⟨(R u68 Z1851 68),(R (R Z6310 u80 80) u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R Z7167 u46 46) u47 47),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4754 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u91 91),(R (R Z5462 u91 91) u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u121 Z2119 121),Z6740,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3039 121),(R Z7360 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z250,(R Z4881 u78 78),Z250,Z250⟩,⟨(R u57 Z1242 57),Z5678,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u60 Z2256 60),(R Z6897 u46 46),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3546,(R (R Z7484 u46 46) u80 80),Z3546,Z3546⟩⟩,⟨⟨Z482,Z5037,Z482,Z482⟩,⟨(R u96 (R u95 Z1587 95) 96),Z6074,(R u96 (R u95 Z1587 95) 96),(R u96 (R u95 Z1587 95) 96)⟩,⟨Z2485,Z7062,Z2485,Z2485⟩,⟨(R Z4031 u78 78),(R (R Z7756 u47 47) u94 94),(R Z4031 u78 78),(R Z4031 u78 78)⟩⟩,⟨⟨Z663,(R Z5261 u103 103),Z663,Z663⟩,⟨(R u53 Z1891 53),Z6382,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2742 117),(R Z7195 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z4413⟩⟩,⟨⟨⟨Z88,(R Z4791 u78 78),Z88,Z88⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5501 u91 91),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2167,Z6774,Z2167,Z2167⟩,⟨(R Z3209 u94 94),(R (R Z7401 u80 80) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z306,Z4930,Z306,Z306⟩,⟨Z1302,(R (R Z5726 u103 103) u114 114),Z1302,Z1302⟩,⟨Z2295,Z6926,Z2295,Z2295⟩,⟨Z3641,(R Z7564 u47 47),Z3641,Z3641⟩⟩,⟨⟨Z541,(R Z5104 u103 103),Z541,Z541⟩,⟨Z1736,(R Z6158 u47 47),Z1736,Z1736⟩,⟨Z2576,Z7087,Z2576,Z2576⟩,⟨(R Z4100 u114 114),(R Z7823 u46 46),(R Z4100 u114 114),(R Z4100 u114 114)⟩⟩,⟨⟨Z746,(R Z5320 u91 91),Z746,Z746⟩,⟨Z1962,(R (R Z6478 u46 46) u88 88),Z1962,Z1962⟩,⟨(R u53 Z2761 53),(R Z7232 u88 88),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4526 u103 103)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4818 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1084,Z5542,Z1084,Z1084⟩,⟨Z2193,Z6801,Z2193,Z2193⟩,⟨Z3376,(R (R (R Z7430 u46 46) u80 80) u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4960 u91 91) u114 114),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),Z5781,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩,⟨Z2376,(R (R Z6972 u88 88) u94 94),Z2376,Z2376⟩,⟨Z3823,(R (R (R Z7640 u47 47) u88 88) u92 92),Z3823,Z3823⟩⟩,⟨⟨(R u68 Z581 68),(R Z5151 u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1813 u103 103),Z6238,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2660,(R Z7131 u94 94),Z2660,Z2660⟩,(R Z4167 u114 114)⟩,⟨⟨(R Z784 u32 32),(R (R Z5367 u103 103) u114 114),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R (R Z2001 u47 47) u55 55) u167 167),(R Z6562 u94 94),(R (R (R Z2001 u47 47) u55 55) u167 167),(R (R (R Z2001 u47 47) u55 55) u167 167)⟩,⟨(R u57 Z2927 57),Z7278,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4686 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z915 u114 114),(R (R Z5425 u91 91) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6694 u46 46),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u60 (R u57 Z2949 57) 60),Z7326,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4859 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1167,(R Z5654 u103 103),Z1167,Z1167⟩,⟨Z2236,Z6861,Z2236,Z2236⟩,⟨Z3469,(R (R Z7465 u47 47) u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z430 65),(R Z5010 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1507,Z6002,Z1507,Z1507⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z7032 u46 46),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨(R Z4009 u78 78),(R (R (R Z7694 u47 47) u92 92) u94 94),(R Z4009 u78 78),(R Z4009 u78 78)⟩⟩,⟨⟨(R Z646 u78 78),(R Z5220 u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u68 Z1859 68),(R Z6330 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z7175,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4759 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R Z5467 u91 91) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2126 121),Z6746,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u60 (R Z3074 u59 59) 60) u64 64) u188 188),(R Z7379 u46 46),(R (R (R u60 (R Z3074 u59 59) 60) u64 64) u188 188),(R (R (R u60 (R Z3074 u59 59) 60) u64 64) u188 188)⟩⟩,⟨⟨Z264,(R (R Z4889 u78 78) u114 114),Z264,Z264⟩,⟨(R u57 Z1254 57),(R Z5687 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2264,(R Z6906 u92 92),Z2264,Z2264⟩,⟨Z3583,(R Z7507 u88 88),Z3583,Z3583⟩⟩,⟨⟨(R Z492 u78 78),(R Z5067 u114 114),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u1 Z1668 1),Z6094,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u128 Z2492 128),(R Z7068 u80 80),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨(R Z4043 u78 78),(R (R Z7764 u46 46) u94 94),(R Z4043 u78 78),(R Z4043 u78 78)⟩⟩,⟨⟨Z705,(R Z5271 u114 114),Z705,Z705⟩,⟨(R u117 Z1914 117),(R Z6410 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2748 117),(R (R Z7199 u47 47) u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4470 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4797 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),Z5524,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2176,(R Z6780 u80 80),Z2176,Z2176⟩,⟨Z3321,(R (R Z7412 u80 80) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z330 u103 103),Z4938,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R Z1312 u154 154),Z5753,(R Z1312 u154 154),(R Z1312 u154 154)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6934 u80 80) u88 88),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3647,(R (R Z7584 u46 46) u92 92),Z3647,Z3647⟩⟩,⟨⟨Z546,Z5110,Z546,Z546⟩,⟨(R Z1761 u114 114),Z6182,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2613,(R Z7096 u92 92),Z2613,Z2613⟩,⟨Z4126,(R Z7833 u46 46),Z4126,Z4126⟩⟩,⟨⟨(R u95 Z750 95),Z5332,(R u95 Z750 95),(R u95 Z750 95)⟩,⟨Z1966,(R Z6506 u92 92),Z1966,Z1966⟩,⟨(R u117 Z2788 117),(R Z7243 u92 92),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4547 u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4824 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1091,Z5546,Z1091,Z1091⟩,⟨Z2216,(R (R Z6819 u88 88) u94 94),Z2216,Z2216⟩,⟨Z3384,(R (R Z7438 u80 80) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z373 68),Z4969,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u60 Z1403 60),(R Z5796 u114 114),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2382,(R Z6986 u92 92),Z2382,Z2382⟩,⟨(R Z3894 u78 78),(R (R Z7646 u88 88) u94 94),(R Z3894 u78 78),(R Z3894 u78 78)⟩⟩,⟨⟨Z602,Z5165,Z602,Z602⟩,⟨Z1818,Z6262,Z1818,Z1818⟩,⟨Z2665,(R Z7135 u94 94),Z2665,Z2665⟩,Z4190⟩,⟨⟨(R u1 Z823 1),Z5375,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u56 Z2033 56),(R Z6614 u46 46),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z2932 121),(R Z7284 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4740 u78 78) u103 103),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,(R Z5445 u91 91),Z935,Z935⟩,⟨(R u57 Z2089 57),(R Z6721 u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2953 57),(R (R Z7343 u92 92) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4866 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u95 Z1175 95),Z5663,(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨Z2240,(R Z6879 u46 46),Z2240,Z2240⟩,⟨Z3488,(R Z7474 u80 80),Z3488,Z3488⟩⟩,⟨⟨Z453,Z5016,Z453,Z453⟩,⟨Z1517,Z6022,Z1517,Z1517⟩,⟨Z2472,(R Z7043 u94 94),Z2472,Z2472⟩,⟨(R Z4016 u78 78),(R (R Z7728 u46 46) u92 92),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩,⟨⟨(R Z650 u78 78),Z5233,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u68 Z1864 68),(R Z6342 u80 80),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),Z7181,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z4382⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4766 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z5474 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2140,Z6759,Z2140,Z2140⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7385 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4906 u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1279 121),(R Z5709 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2275,(R Z6913 u46 46),Z2275,Z2275⟩,⟨Z3601,(R Z7517 u92 92),Z3601,Z3601⟩⟩,⟨⟨Z515,(R Z5082 u114 114),Z515,Z515⟩,⟨(R u65 Z1700 65),Z6118,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R Z7074 u80 80),Z2507,Z2507⟩,⟨Z4060,Z7801,Z4060,Z4060⟩⟩,⟨⟨Z716,Z5285,Z716,Z716⟩,⟨Z1937,(R Z6434 u46 46),Z1937,Z1937⟩,⟨Z2753,(R Z7216 u92 92),Z2753,Z2753⟩,Z4483⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4803 u78 78) u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),Z5530,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2182,(R Z6786 u80 80),Z2182,Z2182⟩,⟨Z3352,(R (R Z7419 u46 46) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z335 4),Z4950,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5761,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2334,(R Z6940 u80 80),Z2334,Z2334⟩,⟨Z3692,(R (R Z7593 u46 46) u94 94),Z3692,Z3692⟩⟩,⟨⟨(R u4 Z555 4),Z5131,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1765,Z6206,Z1765,Z1765⟩,⟨(R (R (R Z2639 u55 55) u59 59) u179 179),(R (R Z7114 u46 46) u88 88),(R (R (R Z2639 u55 55) u59 59) u179 179),(R (R (R Z2639 u55 55) u59 59) u179 179)⟩,⟨Z4134,(R Z7838 u46 46),Z4134,Z4134⟩⟩,⟨⟨Z762,Z5353,Z762,Z762⟩,⟨Z1971,(R (R Z6522 u47 47) u92 92),Z1971,Z1971⟩,⟨(R u56 Z2875 56),(R Z7251 u94 94),(R u56 Z2875 56),(R u56 Z2875 56)⟩,Z4559⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4841 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1108,Z5557,Z1108,Z1108⟩,⟨Z2221,(R (R Z6825 u46 46) u88 88),Z2221,Z2221⟩,⟨Z3412,(R (R Z7442 u80 80) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z392 1),Z4974,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1452,(R Z5826 u114 114),Z1452,Z1452⟩,⟨Z2391,(R Z6995 u94 94),Z2391,Z2391⟩,⟨(R Z3979 u78 78),(R (R Z7650 u88 88) u94 94),(R Z3979 u78 78),(R Z3979 u78 78)⟩⟩,⟨⟨Z612,Z5176,Z612,Z612⟩,⟨(R u4 Z1828 4),(R Z6278 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u60 (R u56 Z2671 56) 60),Z7152,(R u60 (R u56 Z2671 56) 60),(R u60 (R u56 Z2671 56) 60)⟩,Z4228⟩,⟨⟨(R u65 Z849 65),Z5390,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u56 Z2040 56),Z6634,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u121 Z2936 121),(R Z7294 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4650 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,(R Z5403 u114 114),Z887,Z887⟩,⟨(R u56 Z2050 56),(R Z6658 u46 46),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 Z2942 121),(R Z7301 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4849 u78 78) u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5566 u114 114),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2226,(R Z6840 u94 94),Z2226,Z2226⟩,⟨Z3420,(R (R (R Z7449 u46 46) u80 80) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z415 65),(R Z4996 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),Z5966,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩,⟨(R Z2400 u78 78),Z7017,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨(R (R Z3991 u78 78) u91 91),(R (R Z7674 u46 46) u88 88),(R (R Z3991 u78 78) u91 91),(R (R Z3991 u78 78) u91 91)⟩⟩,⟨⟨Z637,Z5198,Z637,Z637⟩,⟨(R u4 Z1837 4),(R (R Z6301 u80 80) u88 88),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u60 (R u56 Z2683 56) 60),(R Z7163 u46 46),(R u60 (R u56 Z2683 56) 60),(R u60 (R u56 Z2683 56) 60)⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4749 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u91 91),(R (R Z5454 u91 91) u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u121 Z2112 121),Z6734,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2979 121),(R Z7357 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z228,(R Z4876 u78 78),Z228,Z228⟩,⟨(R Z1203 u32 32),Z5672,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u60 Z2248 60),Z6893,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3501,(R (R Z7480 u47 47) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z466,(R Z5030 u114 114),Z466,Z466⟩,⟨(R Z1526 u32 32),Z6050,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2481,(R Z7056 u88 88),Z2481,Z2481⟩,⟨(R (R Z4025 u78 78) u114 114),(R (R Z7751 u47 47) u94 94),(R (R Z4025 u78 78) u114 114),(R (R Z4025 u78 78) u114 114)⟩⟩,⟨⟨Z657,(R Z5252 u114 114),Z657,Z657⟩,⟨(R u53 Z1885 53),Z6370,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),(R (R Z7190 u80 80) u88 88),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z4396⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4782 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z5486 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2161 u46 46) u170 170),(R Z6768 u92 92),(R (R Z2161 u46 46) u170 170),(R (R Z2161 u46 46) u170 170)⟩,⟨(R (R (R (R Z3182 u46 46) u61 61) u64 64) u190 190),(R Z7395 u47 47),(R (R (R (R Z3182 u46 46) u61 61) u64 64) u190 190),(R (R (R (R Z3182 u46 46) u61 61) u64 64) u190 190)⟩⟩,⟨⟨Z301,Z4914,Z301,Z301⟩,⟨Z1291,(R (R Z5719 u103 103) u114 114),Z1291,Z1291⟩,⟨(R Z2292 u124 124),(R Z6921 u92 92),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3633,(R (R Z7527 u46 46) u94 94),Z3633,Z3633⟩⟩,⟨⟨Z526,(R Z5095 u91 91),Z526,Z526⟩,⟨Z1729,Z6146,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7079 u47 47) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z4084,(R (R Z7812 u46 46) u47 47),Z4084,Z4084⟩⟩,⟨⟨(R u95 Z743 95),(R Z5313 u91 91),(R u95 Z743 95),(R u95 Z743 95)⟩,⟨Z1957,(R Z6462 u88 88),Z1957,Z1957⟩,⟨(R u53 Z2758 53),Z7225,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4515 u103 103)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4814 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1070,(R (R Z5536 u103 103) u114 114),Z1070,Z1070⟩,⟨Z2187,(R Z6791 u80 80),Z2187,Z2187⟩,⟨Z3372,(R (R Z7426 u80 80) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z346 4),(R Z4957 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1343,Z5772,Z1343,Z1343⟩,⟨Z2346,Z6964,Z2346,Z2346⟩,⟨Z3729,(R Z7630 u47 47),Z3729,Z3729⟩⟩,⟨⟨(R u4 Z564 4),(R Z5146 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1789,(R Z6224 u47 47),Z1789,Z1789⟩,⟨Z2649,(R (R Z7124 u46 46) u92 92),Z2649,Z2649⟩,Z4158⟩,⟨⟨(R Z781 u32 32),(R Z5364 u103 103),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1976,(R (R Z6554 u46 46) u94 94),Z1976,Z1976⟩,⟨(R u57 Z2917 57),(R Z7269 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4673 u114 114),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z911,(R Z5421 u91 91),Z911,Z911⟩,⟨(R Z2078 u103 103),(R Z6678 u47 47),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2946,(R Z7305 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4853 u78 78) u103 103) u114 114),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,(R Z5575 u114 114),Z1135,Z1135⟩,⟨Z2233,(R (R Z6845 u47 47) u94 94),Z2233,Z2233⟩,⟨Z3427,(R Z7462 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z424 65),(R Z5004 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1498 u94 94),(R Z5986 u92 92),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2440,(R Z7024 u47 47),Z2440,Z2440⟩,⟨(R Z4003 u78 78),(R (R Z7691 u92 92) u94 94),(R Z4003 u78 78),(R Z4003 u78 78)⟩⟩,⟨⟨Z641,Z5206,Z641,Z641⟩,⟨(R u68 Z1853 68),(R Z6318 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z7168 u46 46),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4756 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R Z5464 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2121 121),Z6742,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z7371,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z251,(R (R Z4883 u78 78) u114 114),Z251,Z251⟩,⟨(R u57 Z1248 57),Z5680,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u60 Z2258 60),(R Z6898 u47 47),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3547,(R (R Z7486 u47 47) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R Z487 u78 78),(R Z5042 u114 114),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u95 Z1593 95),Z6082,(R u95 Z1593 95),(R u95 Z1593 95)⟩,⟨(R u128 Z2486 128),(R Z7064 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R Z4032 u78 78),(R (R Z7759 u46 46) u94 94),(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩,⟨⟨Z664,(R Z5266 u103 103),Z664,Z664⟩,⟨(R u117 Z1903 117),(R Z6386 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),(R Z7196 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z4414⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4792 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R Z5521 u103 103),Z1023,Z1023⟩,⟨Z2171,(R Z6775 u46 46),Z2171,Z2171⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7405 u80 80),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z321,(R Z4931 u114 114),Z321,Z321⟩,⟨Z1305,(R Z5730 u103 103),Z1305,Z1305⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R Z6928 u46 46),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,⟨Z3642,(R (R Z7567 u88 88) u92 92),Z3642,Z3642⟩⟩,⟨⟨(R Z543 u91 91),Z5105,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1743,Z6162,Z1743,Z1743⟩,⟨(R Z2581 u178 178),Z7089,(R Z2581 u178 178),(R Z2581 u178 178)⟩,⟨Z4104,(R Z7824 u47 47),Z4104,Z4104⟩⟩,⟨⟨(R u95 Z747 95),(R (R Z5321 u91 91) u114 114),(R u95 Z747 95),(R u95 Z747 95)⟩,⟨Z1963,(R Z6486 u88 88),Z1963,Z1963⟩,⟨(R u53 Z2762 53),(R (R Z7234 u46 46) u88 88),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4528 u103 103)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4819 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1087,Z5543,Z1087,Z1087⟩,⟨Z2198,(R Z6803 u47 47),Z2198,Z2198⟩,⟨Z3378,(R (R (R Z7431 u47 47) u80 80) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z353 4),(R Z4964 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z5789,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩,⟨Z2377,(R Z6976 u88 88),Z2377,Z2377⟩,⟨Z3854,(R (R Z7641 u88 88) u92 92),Z3854,Z3854⟩⟩,⟨⟨(R u68 Z587 68),Z5155,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1814 u103 103),(R Z6246 u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2661,(R Z7132 u94 94),Z2661,Z2661⟩,(R Z4168 u114 114)⟩,⟨⟨Z811,(R Z5371 u103 103),Z811,Z811⟩,⟨(R (R (R Z2003 u47 47) u55 55) u167 167),Z6602,(R (R (R Z2003 u47 47) u55 55) u167 167),(R (R (R Z2003 u47 47) u55 55) u167 167)⟩,⟨(R u57 Z2928 57),(R Z7279 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4687 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R Z5429 u91 91),Z917,Z917⟩,⟨(R Z2082 u120 120),(R Z6702 u47 47),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R (R Z7333 u88 88) u94 94),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4860 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u95 Z1169 95),(R Z5655 u103 103),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2237,(R Z6870 u46 46),Z2237,Z2237⟩,⟨Z3470,(R Z7468 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z431 65),Z5012,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1508,Z6010,Z1508,Z1508⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z7034 u47 47),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨(R Z4010 u78 78),(R (R Z7719 u46 46) u92 92),(R Z4010 u78 78),(R Z4010 u78 78)⟩⟩,⟨⟨(R Z647 u78 78),(R Z5224 u103 103),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u68 Z1860 68),(R (R Z6334 u46 46) u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),(R Z7176 u88 88),(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R Z4363 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4760 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R Z5468 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2128 121),Z6748,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R u60 (R Z3075 u59 59) 60) u64 64) u188 188),(R Z7380 u47 47),(R (R (R u60 (R Z3075 u59 59) 60) u64 64) u188 188),(R (R (R u60 (R Z3075 u59 59) 60) u64 64) u188 188)⟩⟩,⟨⟨Z270,(R (R Z4892 u78 78) u114 114),Z270,Z270⟩,⟨(R u121 Z1268 121),(R Z5693 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2269,(R Z6907 u94 94),Z2269,Z2269⟩,⟨Z3585,(R (R Z7509 u47 47) u88 88),Z3585,Z3585⟩⟩,⟨⟨Z493,Z5074,Z493,Z493⟩,⟨(R u65 Z1689 65),Z6106,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2494 128),(R (R Z7070 u80 80) u88 88),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨(R Z4044 u78 78),(R (R Z7766 u47 47) u94 94),(R Z4044 u78 78),(R Z4044 u78 78)⟩⟩,⟨⟨Z706,Z5275,Z706,Z706⟩,⟨(R u117 Z1917 117),Z6418,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2750 117),(R Z7200 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z4472 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4799 u78 78) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),Z5525,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2177,(R (R Z6781 u80 80) u88 88),Z2177,Z2177⟩,⟨Z3323,(R (R Z7413 u80 80) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R Z332 u103 103),Z4944,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1322,Z5754,Z1322,Z1322⟩,⟨Z2325,(R (R Z6935 u80 80) u92 92),Z2325,Z2325⟩,⟨Z3651,(R Z7586 u92 92),Z3651,Z3651⟩⟩,⟨⟨(R u4 Z548 4),Z5113,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1762 u114 114),(R Z6190 u92 92),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2623,Z7101,Z2623,Z2623⟩,⟨Z4127,(R Z7834 u47 47),Z4127,Z4127⟩⟩,⟨⟨(R u95 Z751 95),Z5333,(R u95 Z751 95),(R u95 Z751 95)⟩,⟨Z1968,(R Z6510 u92 92),Z1968,Z1968⟩,⟨(R u117 Z2789 117),(R (R Z7244 u46 46) u92 92),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4548 u103 103)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4838 u78 78) u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1093,Z5549,Z1093,Z1093⟩,⟨Z2217,(R Z6821 u88 88),Z2217,Z2217⟩,⟨Z3385,(R (R Z7439 u80 80) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),Z4970,(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨(R u60 Z1404 60),(R Z5805 u114 114),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2385,(R (R Z6988 u46 46) u92 92),Z2385,Z2385⟩,⟨(R Z3914 u91 91),(R (R Z7647 u88 88) u94 94),(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩,⟨⟨Z603,(R Z5166 u114 114),Z603,Z603⟩,⟨(R u4 Z1822 4),Z6266,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,Z7145,Z2666,Z2666⟩,(R Z4194 u91 91)⟩,⟨⟨(R u65 Z840 65),(R Z5376 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u56 Z2036 56),(R Z6618 u47 47),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2933 121),(R (R Z7287 u46 46) u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4742 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,(R Z5446 u91 91),Z938,Z938⟩,⟨(R u57 Z2095 57),Z6725,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2954 57),(R Z7347 u92 92),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4868 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1178 u88 88),Z5664,(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2241,(R Z6881 u47 47),Z2241,Z2241⟩,⟨Z3489,(R (R Z7475 u46 46) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z459,Z5019,Z459,Z459⟩,⟨Z1518,Z6034,Z1518,Z1518⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R Z7049 u46 46),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩,⟨(R Z4020 u78 78),(R (R Z7730 u47 47) u92 92),(R Z4020 u78 78),(R Z4020 u78 78)⟩⟩,⟨⟨Z651,(R Z5247 u103 103),Z651,Z651⟩,⟨Z1865,Z6350,Z1865,Z1865⟩,⟨(R u53 Z2732 53),Z7182,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z4384⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4772 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5475 u91 91) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2151,(R Z6760 u46 46),Z2151,Z2151⟩,⟨Z3158,Z7386,Z3158,Z3158⟩⟩,⟨⟨(R Z280 u78 78),Z4907,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5710 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2279,(R Z6914 u47 47),Z2279,Z2279⟩,⟨Z3602,(R (R Z7518 u46 46) u92 92),Z3602,Z3602⟩⟩,⟨⟨Z517,Z5086,Z517,Z517⟩,⟨Z1706,(R Z6122 u88 88),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7075 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z4064 u91 91),(R Z7804 u46 46),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨(R (R (R Z728 u31 31) u47 47) u143 143),(R Z5286 u114 114),(R (R (R Z728 u31 31) u47 47) u143 143),(R (R (R Z728 u31 31) u47 47) u143 143)⟩,⟨(R (R Z1945 u46 46) u166 166),Z6442,(R (R Z1945 u46 46) u166 166),(R (R Z1945 u46 46) u166 166)⟩,⟨(R u56 (R u53 Z2754 53) 56),Z7221,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,(R Z4490 u114 114)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4805 u78 78) u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R Z5532 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2183,(R Z6787 u80 80),Z2183,Z2183⟩,⟨Z3353,(R (R Z7420 u47 47) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z339 4),(R Z4952 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5762 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2336,(R (R Z6942 u46 46) u80 80),Z2336,Z2336⟩,⟨Z3696,(R (R Z7594 u47 47) u94 94),Z3696,Z3696⟩⟩,⟨⟨(R u4 Z557 4),(R Z5132 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1770,Z6214,Z1770,Z1770⟩,⟨Z2644,(R (R Z7115 u47 47) u88 88),Z2644,Z2644⟩,⟨Z4136,(R Z7840 u47 47),Z4136,Z4136⟩⟩,⟨⟨Z771,Z5356,Z771,Z771⟩,⟨Z1972,(R Z6526 u92 92),Z1972,Z1972⟩,⟨(R u56 Z2878 56),(R Z7252 u94 94),(R u56 Z2878 56),(R u56 Z2878 56)⟩,(R Z4566 u114 114)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4842 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1121,Z5559,Z1121,Z1121⟩,⟨Z2222,(R (R Z6826 u47 47) u88 88),Z2222,Z2222⟩,⟨Z3413,(R (R Z7445 u80 80) u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z395 1),Z4977,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),Z5830,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩,⟨(R Z2396 u78 78),(R Z6996 u94 94),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨(R Z3984 u78 78),(R Z7660 u88 88),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩,⟨⟨Z614,(R Z5181 u114 114),Z614,Z614⟩,⟨(R u4 Z1831 4),(R Z6280 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u60 Z2675 60),(R Z7154 u46 46),(R u60 Z2675 60),(R u60 Z2675 60)⟩,(R Z4230 u114 114)⟩,⟨⟨(R u65 Z854 65),(R Z5391 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u56 Z2042 56),(R Z6638 u46 46),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2937 121),(R (R Z7295 u80 80) u88 88),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4622⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4652 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z888,(R Z5406 u114 114),Z888,Z888⟩,⟨Z2052,(R Z6662 u47 47),Z2052,Z2052⟩,⟨(R u121 Z2943 121),(R Z7302 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z175,(R (R Z4850 u78 78) u103 103),Z175,Z175⟩,⟨(R Z1127 u94 94),Z5567,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2228,(R Z6842 u94 94),Z2228,Z2228⟩,⟨Z3422,(R (R (R Z7450 u47 47) u80 80) u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z418 65),Z5000,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1484 95),(R Z5970 u80 80),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2428,(R Z7019 u47 47),Z2428,Z2428⟩,⟨(R (R Z3992 u78 78) u91 91),(R (R Z7675 u47 47) u88 88),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨Z638,Z5200,Z638,Z638⟩,⟨(R u4 Z1838 4),(R (R Z6302 u80 80) u88 88),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u60 (R u56 Z2684 56) 60),(R Z7164 u47 47),(R u60 (R u56 Z2684 56) 60),(R u60 (R u56 Z2684 56) 60)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4752 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,(R (R Z5457 u91 91) u103 103),Z966,Z966⟩,⟨(R u121 Z2115 121),(R Z6736 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2982 121),(R (R Z7358 u46 46) u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z248,(R (R Z4877 u78 78) u114 114),Z248,Z248⟩,⟨Z1235,Z5673,Z1235,Z1235⟩,⟨(R u60 Z2250 60),Z6895,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3503,(R Z7481 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z469,Z5034,Z469,Z469⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z6054 u88 88),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2482,(R Z7057 u92 92),Z2482,Z2482⟩,⟨(R (R Z4027 u78 78) u114 114),(R Z7754 u94 94),(R (R Z4027 u78 78) u114 114),(R (R Z4027 u78 78) u114 114)⟩⟩,⟨⟨Z658,Z5256,Z658,Z658⟩,⟨(R u53 Z1887 53),Z6374,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2740 117),(R (R Z7191 u80 80) u92 92),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4785 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5488 u91 91) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2162 u46 46) u170 170),(R Z6769 u94 94),(R (R Z2162 u46 46) u170 170),(R (R Z2162 u46 46) u170 170)⟩,⟨(R u128 Z3196 128),(R (R Z7399 u80 80) u88 88),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z302,(R Z4915 u114 114),Z302,Z302⟩,⟨Z1299,(R Z5720 u103 103),Z1299,Z1299⟩,⟨(R Z2293 u124 124),(R Z6922 u94 94),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3635,(R (R Z7528 u47 47) u94 94),Z3635,Z3635⟩⟩,⟨⟨Z532,(R (R Z5096 u91 91) u114 114),Z532,Z532⟩,⟨Z1734,Z6150,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7080 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z4088,(R Z7820 u47 47),Z4088,Z4088⟩⟩,⟨⟨Z744,(R (R Z5316 u91 91) u103 103),Z744,Z744⟩,⟨Z1959,(R Z6470 u88 88),Z1959,Z1959⟩,⟨(R u53 Z2759 53),(R (R Z7227 u88 88) u92 92),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4518 u103 103)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4815 u78 78) u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1076,(R Z5537 u103 103),Z1076,Z1076⟩,⟨Z2188,(R Z6795 u92 92),Z2188,Z2188⟩,⟨Z3373,(R (R Z7428 u80 80) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z347 4),(R Z4958 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1344,(R Z5774 u114 114),Z1344,Z1344⟩,⟨Z2347,Z6966,Z2347,Z2347⟩,⟨Z3732,(R (R (R Z7633 u88 88) u92 92) u94 94),Z3732,Z3732⟩⟩,⟨⟨(R u4 Z566 4),Z5149,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1799,Z6226,Z1799,Z1799⟩,⟨Z2656,(R Z7129 u94 94),Z2656,Z2656⟩,Z4159⟩,⟨⟨(R Z782 u32 32),(R Z5365 u103 103),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1984,(R (R Z6556 u46 46) u94 94),Z1984,Z1984⟩,⟨(R u57 Z2918 57),(R Z7274 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4676 u114 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z913 u114 114),(R Z5423 u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6682,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7321 u92 92),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4854 u78 78) u103 103),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z5579,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨Z2234,(R Z6846 u94 94),Z2234,Z2234⟩,⟨Z3428,(R Z7463 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z427 65),(R Z5005 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1505,(R Z5990 u94 94),Z1505,Z1505⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z7028 u47 47),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨(R Z4004 u78 78),(R (R Z7692 u92 92) u94 94),(R Z4004 u78 78),(R Z4004 u78 78)⟩⟩,⟨⟨Z644,(R Z5214 u91 91),Z644,Z644⟩,⟨(R u68 Z1854 68),(R Z6322 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7170 u47 47),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4757 u78 78) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R Z5465 u91 91),Z970,Z970⟩,⟨(R u121 Z2123 121),(R Z6744 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u60 Z3072 60),Z7372,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z254,(R Z4884 u78 78),Z254,Z254⟩,⟨(R u57 Z1250 57),(R Z5681 u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u60 Z2259 60),Z6904,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3548,(R (R Z7501 u88 88) u92 92),Z3548,Z3548⟩⟩,⟨⟨(R Z488 u78 78),(R Z5045 u114 114),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R u95 (R Z1605 u91 91) 95) u127 127),(R Z6086 u46 46),(R (R u95 (R Z1605 u91 91) 95) u127 127),(R (R u95 (R Z1605 u91 91) 95) u127 127)⟩,⟨(R u128 Z2488 128),(R Z7065 u47 47),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨(R Z4041 u78 78),(R (R Z7760 u47 47) u94 94),(R Z4041 u78 78),(R Z4041 u78 78)⟩⟩,⟨⟨Z666,Z5269,Z666,Z666⟩,⟨(R u117 Z1905 117),Z6394,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2745 117),(R Z7197 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z4415⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4793 u78 78) u114 114),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),Z5522,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2173,(R Z6776 u47 47),Z2173,Z2173⟩,⟨(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R Z7406 u80 80),(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩⟩,⟨⟨Z328,Z4935,Z328,Z328⟩,⟨(R Z1310 u154 154),(R (R Z5732 u103 103) u114 114),(R Z1310 u154 154),(R Z1310 u154 154)⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R Z6929 u47 47),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,⟨Z3644,(R (R Z7568 u88 88) u94 94),Z3644,Z3644⟩⟩,⟨⟨(R Z544 u91 91),Z5108,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1749,Z6170,Z1749,Z1749⟩,⟨(R Z2582 u178 178),Z7090,(R Z2582 u178 178),(R Z2582 u178 178)⟩,⟨Z4116,(R (R Z7827 u46 46) u47 47),Z4116,Z4116⟩⟩,⟨⟨(R u95 Z748 95),(R Z5325 u91 91),(R u95 Z748 95),(R u95 Z748 95)⟩,⟨Z1964,(R (R Z6494 u92 92) u94 94),Z1964,Z1964⟩,⟨(R u53 Z2763 53),(R (R Z7235 u47 47) u88 88),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z4530 u103 103) u114 114)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4820 u78 78) u114 114),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,Z5544,Z1088,Z1088⟩,⟨(R (R (R Z2210 u47 47) u59 59) u171 171),Z6813,(R (R (R Z2210 u47 47) u59 59) u171 171),(R (R (R Z2210 u47 47) u59 59) u171 171)⟩,⟨Z3380,(R (R Z7432 u80 80) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z361 68),Z4967,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z5790 u114 114),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩,⟨Z2379,(R (R Z6978 u46 46) u88 88),Z2379,Z2379⟩,⟨Z3866,(R (R Z7644 u88 88) u94 94),Z3866,Z3866⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5158,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1815,(R Z6250 u92 92),Z1815,Z1815⟩,⟨Z2662,(R (R Z7133 u46 46) u94 94),Z2662,Z2662⟩,Z4171⟩,⟨⟨(R u1 Z814 1),Z5373,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2030,Z6606,Z2030,Z2030⟩,⟨(R (R (R (R u57 Z2929 57) u59 59) u61 61) u185 185),(R Z7280 u47 47),(R (R (R (R u57 Z2929 57) u59 59) u61 61) u185 185),(R (R (R (R u57 Z2929 57) u59 59) u61 61) u185 185)⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4688 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z922,(R (R Z5443 u91 91) u103 103),Z922,Z922⟩,⟨Z2083,(R Z6716 u80 80),Z2083,Z2083⟩,⟨(R u57 Z2951 57),(R Z7337 u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4861 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u95 Z1172 95),(R (R Z5657 u103 103) u114 114),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2238,(R Z6871 u47 47),Z2238,Z2238⟩,⟨Z3471,(R (R Z7470 u46 46) u80 80),Z3471,Z3471⟩⟩,⟨⟨Z436,Z5014,Z436,Z436⟩,⟨Z1509,(R Z6014 u46 46),Z1509,Z1509⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z7038 u80 80),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨(R Z4011 u78 78),(R (R Z7720 u47 47) u92 92),(R Z4011 u78 78),(R Z4011 u78 78)⟩⟩,⟨⟨(R Z648 u78 78),Z5228,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u68 Z1862 68),(R (R Z6336 u46 46) u80 80),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),(R Z7177 u92 92),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4761 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R Z5471 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2136,(R Z6749 u80 80),Z2136,Z2136⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7383,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4896 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1270 121),(R Z5696 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2270,Z6910,Z2270,Z2270⟩,⟨Z3586,(R Z7510 u88 88),Z3586,Z3586⟩⟩,⟨⟨Z512,Z5078,Z512,Z512⟩,⟨(R u65 Z1692 65),(R Z6110 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2497 128),(R (R Z7071 u80 80) u92 92),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z4052,Z7797,Z4052,Z4052⟩⟩,⟨⟨Z707,Z5277,Z707,Z707⟩,⟨Z1924,Z6422,Z1924,Z1924⟩,⟨(R u117 Z2751 117),(R Z7211 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4480⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4801 u78 78) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5526 u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2180,(R (R Z6782 u80 80) u92 92),Z2180,Z2180⟩,⟨Z3325,(R Z7417 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z333 u103 103),Z4945,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1334,(R Z5755 u114 114),Z1334,Z1334⟩,⟨Z2328,(R (R Z6936 u80 80) u94 94),Z2328,Z2328⟩,⟨Z3689,(R Z7591 u94 94),Z3689,Z3689⟩⟩,⟨⟨(R u4 Z551 4),Z5129,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1763 u114 114),(R Z6194 u94 94),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R Z2634 u55 55) u59 59) u179 179),(R Z7103 u46 46),(R (R (R Z2634 u55 55) u59 59) u179 179),(R (R (R Z2634 u55 55) u59 59) u179 179)⟩,⟨(R Z4130 u91 91),Z7835,(R Z4130 u91 91),(R Z4130 u91 91)⟩⟩,⟨⟨(R Z753 u80 80),Z5338,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1969,(R Z6514 u92 92),Z1969,Z1969⟩,⟨(R u117 Z2845 117),(R (R Z7245 u47 47) u92 92),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4556⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4839 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1099 u150 150),Z5552,(R Z1099 u150 150),(R Z1099 u150 150)⟩,⟨Z2219,(R Z6823 u88 88),Z2219,Z2219⟩,⟨Z3386,(R (R (R Z7440 u46 46) u80 80) u92 92),Z3386,Z3386⟩⟩,⟨⟨Z387,Z4971,Z387,Z387⟩,⟨(R Z1415 u32 32),(R Z5817 u114 114),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2386,(R (R Z6989 u47 47) u92 92),Z2386,Z2386⟩,⟨(R Z3976 u78 78),(R (R (R Z7648 u46 46) u88 88) u94 94),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩,⟨⟨Z606,Z5170,Z606,Z606⟩,⟨(R u4 Z1825 4),Z6270,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u56 Z2667 56),Z7146,(R u56 Z2667 56),(R u56 Z2667 56)⟩,(R Z4196 u91 91)⟩,⟨⟨(R u65 Z843 65),Z5380,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u56 Z2038 56),Z6622,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2934 121),(R Z7288 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4743 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,(R Z5447 u91 91),Z940,Z940⟩,⟨(R u57 Z2099 57),(R Z6727 u46 46),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2955 57),(R (R Z7349 u46 46) u92 92),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4869 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u56 Z1186 56),Z5665,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2242,(R Z6886 u80 80),Z2242,Z2242⟩,⟨Z3491,(R (R Z7476 u47 47) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z461,Z5021,Z461,Z461⟩,⟨Z1519,Z6038,Z1519,Z1519⟩,⟨(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R Z7050 u47 47),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176)⟩,⟨(R Z4021 u78 78),(R Z7742 u94 94),(R Z4021 u78 78),(R Z4021 u78 78)⟩⟩,⟨⟨Z653,Z5249,Z653,Z653⟩,⟨(R u53 Z1874 53),(R Z6354 u88 88),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2735 53),(R Z7184 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z4388⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4774 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z5479 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2152,(R Z6761 u47 47),Z2152,Z2152⟩,⟨(R (R (R (R Z3179 u46 46) u61 61) u64 64) u190 190),(R Z7388 u46 46),(R (R (R (R Z3179 u46 46) u61 61) u64 64) u190 190),(R (R (R (R Z3179 u46 46) u61 61) u64 64) u190 190)⟩⟩,⟨⟨Z281,Z4909,Z281,Z281⟩,⟨(R Z1282 u91 91),(R (R Z5711 u103 103) u114 114),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2289 u124 124),(R Z6917 u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3603,(R Z7520 u92 92),Z3603,Z3603⟩⟩,⟨⟨Z518,(R Z5088 u91 91),Z518,Z518⟩,⟨Z1712,(R Z6126 u92 92),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7076 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z4068,(R Z7805 u47 47),Z4068,Z4068⟩⟩,⟨⟨(R (R (R Z729 u31 31) u47 47) u143 143),Z5290,(R (R (R Z729 u31 31) u47 47) u143 143),(R (R (R Z729 u31 31) u47 47) u143 143)⟩,⟨(R (R Z1948 u46 46) u166 166),(R (R Z6450 u88 88) u92 92),(R (R Z1948 u46 46) u166 166),(R (R Z1948 u46 46) u166 166)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z7222,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,Z4506⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4806 u78 78) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),(R Z5533 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2184,(R Z6788 u80 80),Z2184,Z2184⟩,⟨Z3355,(R Z7421 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z340 4),(R Z4954 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1338 u92 92),Z5766,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2342,(R (R Z6943 u47 47) u80 80),Z2342,Z2342⟩,⟨Z3725,(R Z7620 u47 47),Z3725,Z3725⟩⟩,⟨⟨(R u4 Z560 4),Z5136,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1782,(R Z6218 u46 46),Z1782,Z1782⟩,⟨Z2645,(R (R Z7118 u92 92) u94 94),Z2645,Z2645⟩,⟨Z4142,(R (R Z7843 u46 46) u47 47),Z4142,Z4142⟩⟩,⟨⟨Z773,(R Z5357 u114 114),Z773,Z773⟩,⟨Z1973,(R Z6538 u94 94),Z1973,Z1973⟩,⟨(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),(R (R Z7253 u46 46) u94 94),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184)⟩,(R Z4568 u114 114)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4843 u78 78) u114 114),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5560 u114 114),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2223,(R (R Z6829 u92 92) u94 94),Z2223,Z2223⟩,⟨Z3415,(R (R Z7446 u80 80) u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z396 1),(R Z4991 u103 103),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z5838 u114 114),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩,⟨(R Z2397 u78 78),(R (R Z6997 u46 46) u94 94),(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R Z3987 u78 78),(R (R Z7663 u46 46) u88 88),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩,⟨⟨Z615,(R Z5193 u91 91),Z615,Z615⟩,⟨(R u4 Z1833 4),Z6286,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u60 (R u56 Z2677 56) 60),(R Z7159 u46 46),(R u60 (R u56 Z2677 56) 60),(R u60 (R u56 Z2677 56) 60)⟩,Z4247⟩,⟨⟨Z864,Z5395,Z864,Z864⟩,⟨(R u56 Z2044 56),(R Z6642 u47 47),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2938 121),(R (R Z7296 u80 80) u92 92),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4656,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z895,Z5410,Z895,Z895⟩,⟨Z2067,Z6666,Z2067,Z2067⟩,⟨(R u121 Z2944 121),(R (R Z7303 u46 46) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4851 u78 78) u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5570,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2230,(R Z6843 u94 94),Z2230,Z2230⟩,⟨Z3424,(R (R Z7451 u80 80) u94 94),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z421 65),(R Z5002 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1485 95),Z5974,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2431,Z7022,Z2431,Z2431⟩,⟨(R Z3993 u78 78),(R (R Z7678 u46 46) u88 88),(R Z3993 u78 78),(R Z3993 u78 78)⟩⟩,⟨⟨Z639,Z5201,Z639,Z639⟩,⟨(R u68 Z1848 68),(R (R Z6306 u80 80) u92 92),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),Z7165,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4753 u78 78) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),(R (R (R Z5458 u91 91) u103 103) u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 Z2117 121),(R Z6738 u94 94),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2998 u114 114) u124 124),(R (R Z7359 u47 47) u94 94),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨Z249,(R Z4878 u78 78),Z249,Z249⟩,⟨(R u57 Z1239 57),(R Z5674 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u60 Z2254 60),Z6896,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3505,(R (R (R Z7483 u46 46) u47 47) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z476,(R Z5036 u114 114),Z476,Z476⟩,⟨(R u96 (R u95 Z1582 95) 96),Z6070,(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨(R u128 Z2483 128),(R Z7058 u94 94),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨(R (R Z4028 u78 78) u114 114),(R (R Z7755 u46 46) u94 94),(R (R Z4028 u78 78) u114 114),(R (R Z4028 u78 78) u114 114)⟩⟩,⟨⟨Z660,(R Z5260 u103 103),Z660,Z660⟩,⟨(R u53 Z1888 53),Z6378,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2741 117),(R (R Z7192 u80 80) u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4400 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4788 u78 78) u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5497 u91 91) u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2166,Z6773,Z2166,Z2166⟩,⟨(R u128 Z3198 128),(R (R Z7400 u80 80) u92 92),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z303,Z4919,Z303,Z303⟩,⟨Z1300,(R Z5723 u103 103),Z1300,Z1300⟩,⟨(R Z2294 u124 124),Z6925,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3637,Z7540,Z3637,Z3637⟩⟩,⟨⟨(R Z540 u91 91),(R Z5100 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1735,(R Z6154 u46 46),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7085 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z4092,Z7821,Z4092,Z4092⟩⟩,⟨⟨(R u95 Z745 95),(R Z5319 u91 91),(R u95 Z745 95),(R u95 Z745 95)⟩,⟨Z1961,(R Z6474 u88 88),Z1961,Z1961⟩,⟨(R u53 Z2760 53),(R (R Z7228 u88 88) u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4520 u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4816 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1077,(R Z5540 u103 103),Z1077,Z1077⟩,⟨Z2189,Z6798,Z2189,Z2189⟩,⟨Z3375,(R (R Z7429 u80 80) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z351 4),(R Z4959 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1349,(R Z5777 u114 114),Z1349,Z1349⟩,⟨Z2375,(R (R Z6971 u88 88) u92 92),Z2375,Z2375⟩,⟨Z3756,(R (R (R Z7639 u46 46) u88 88) u92 92),Z3756,Z3756⟩⟩,⟨⟨(R u68 Z574 68),Z5150,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1805,(R Z6234 u80 80),Z1805,Z1805⟩,⟨Z2658,(R Z7130 u94 94),Z2658,Z2658⟩,(R Z4166 u114 114)⟩,⟨⟨(R Z783 u32 32),(R Z5366 u103 103),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R (R Z1998 u47 47) u55 55) u167 167),(R (R Z6558 u47 47) u94 94),(R (R (R Z1998 u47 47) u55 55) u167 167),(R (R (R Z1998 u47 47) u55 55) u167 167)⟩,⟨(R u57 Z2926 57),(R Z7275 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4590⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4685 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z914 u114 114),(R Z5424 u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6690 u46 46) u47 47),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7322 u94 94),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4857 u78 78) u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z5653 u103 103),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨Z2235,Z6857,Z2235,Z2235⟩,⟨Z3430,(R (R Z7464 u46 46) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5006 u103 103) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1506,Z5998,Z1506,Z1506⟩,⟨(R Z2450 u127 127),(R (R Z7031 u46 46) u47 47),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨(R (R Z4008 u78 78) u103 103),(R (R (R Z7693 u46 46) u92 92) u94 94),(R (R Z4008 u78 78) u103 103),(R (R Z4008 u78 78) u103 103)⟩⟩,⟨⟨Z645,(R Z5215 u91 91),Z645,Z645⟩,⟨(R u68 Z1857 68),(R Z6326 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7173 u80 80),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,(R (R Z4346 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4758 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R Z5466 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2125 121),(R Z6745 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R u60 (R Z3073 u59 59) 60) u64 64) u188 188),Z7377,(R (R (R u60 (R Z3073 u59 59) 60) u64 64) u188 188),(R (R (R u60 (R Z3073 u59 59) 60) u64 64) u188 188)⟩⟩,⟨⟨Z257,(R Z4887 u78 78),Z257,Z257⟩,⟨(R u57 Z1253 57),Z5685,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u60 Z2261 60),(R Z6905 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3550,(R (R Z7502 u88 88) u94 94),Z3550,Z3550⟩⟩,⟨⟨(R Z491 u78 78),Z5049,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u1 Z1663 1),(R Z6090 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,Z7066,Z2491,Z2491⟩,⟨(R Z4042 u78 78),(R (R (R Z7763 u46 46) u47 47) u94 94),(R Z4042 u78 78),(R Z4042 u78 78)⟩⟩,⟨⟨Z669,Z5270,Z669,Z669⟩,⟨(R u117 Z1907 117),(R Z6402 u88 88),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),(R (R Z7198 u46 46) u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z4416⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4794 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),Z5523,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2175,(R Z6779 u80 80),Z2175,Z2175⟩,⟨Z3317,(R (R Z7407 u46 46) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z329 u103 103),(R Z4937 u91 91),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R Z1311 u154 154),(R (R Z5741 u103 103) u114 114),(R Z1311 u154 154),(R Z1311 u154 154)⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R Z6933 u80 80),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,⟨Z3645,(R Z7576 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R Z545 u91 91),(R Z5109 u114 114),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1760,(R Z6174 u80 80),Z1760,Z1760⟩,⟨(R Z2585 u178 178),(R Z7091 u46 46),(R Z2585 u178 178),(R Z2585 u178 178)⟩,⟨Z4122,(R Z7830 u47 47),Z4122,Z4122⟩⟩,⟨⟨Z749,(R Z5329 u103 103),Z749,Z749⟩,⟨Z1965,(R Z6502 u92 92),Z1965,Z1965⟩,⟨(R u117 Z2787 117),(R Z7242 u92 92),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R (R Z4532 u103 103) u114 114)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4821 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1090,(R Z5545 u114 114),Z1090,Z1090⟩,⟨(R (R (R Z2212 u47 47) u59 59) u171 171),(R (R Z6818 u88 88) u92 92),(R (R (R Z2212 u47 47) u59 59) u171 171),(R (R (R Z2212 u47 47) u59 59) u171 171)⟩,⟨Z3382,(R (R (R Z7434 u80 80) u92 92) u94 94),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z367 68),(R Z4968 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u60 Z1398 60),Z5794,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2380,(R (R Z6979 u47 47) u88 88),Z2380,Z2380⟩,⟨Z3868,(R (R Z7645 u88 88) u94 94),Z3868,Z3868⟩⟩,⟨⟨Z599,Z5163,Z599,Z599⟩,⟨(R Z1817 u103 103),(R Z6254 u94 94),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2663,(R (R Z7134 u47 47) u94 94),Z2663,Z2663⟩,Z4182⟩,⟨⟨(R u1 Z819 1),Z5374,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2032,Z6610,Z2032,Z2032⟩,⟨(R u121 Z2930 121),(R Z7283 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4600 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4739 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,(R Z5444 u91 91),Z928,Z928⟩,⟨(R u57 Z2086 57),(R Z6719 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),(R (R Z7340 u47 47) u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4862 u78 78) u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1174,(R Z5661 u103 103),Z1174,Z1174⟩,⟨Z2239,(R (R Z6878 u46 46) u47 47),Z2239,Z2239⟩,⟨Z3472,(R (R Z7471 u47 47) u80 80),Z3472,Z3472⟩⟩,⟨⟨Z440,(R Z5015 u114 114),Z440,Z440⟩,⟨Z1510,(R Z6018 u47 47),Z1510,Z1510⟩,⟨Z2454,(R Z7042 u92 92),Z2454,Z2454⟩,⟨(R Z4012 u78 78),(R (R Z7724 u47 47) u92 92),(R Z4012 u78 78),(R Z4012 u78 78)⟩⟩,⟨⟨(R Z649 u78 78),(R Z5229 u114 114),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u68 Z1863 68),(R (R Z6338 u47 47) u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2725 53),(R Z7178 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R Z4380 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4762 u78 78) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R Z5473 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2138,(R Z6754 u94 94),Z2138,Z2138⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7384 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4905,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1271 121),(R Z5708 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2273,Z6911,Z2273,Z2273⟩,⟨Z3599,(R Z7516 u92 92),Z3599,Z3599⟩⟩,⟨⟨Z514,Z5081,Z514,Z514⟩,⟨(R u65 Z1698 65),Z6114,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2502 u80 80),(R (R Z7072 u80 80) u94 94),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z4056,(R Z7800 u47 47),Z4056,Z4056⟩⟩,⟨⟨Z710,Z5283,Z710,Z710⟩,⟨Z1925,Z6430,Z1925,Z1925⟩,⟨(R u117 Z2752 117),(R Z7212 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4482⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),Z5527,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2181,(R (R Z6783 u80 80) u94 94),Z2181,Z2181⟩,⟨Z3351,(R Z7418 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z334,(R Z4946 u114 114),Z334,Z334⟩,⟨(R (R Z1335 u92 92) u94 94),Z5759,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2330,(R Z6939 u80 80),Z2330,Z2330⟩,⟨Z3691,(R Z7592 u94 94),Z3691,Z3691⟩⟩,⟨⟨(R u4 Z554 4),Z5130,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1764 u114 114),Z6202,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R (R (R Z2635 u55 55) u59 59) u179 179),(R (R Z7108 u88 88) u94 94),(R (R (R Z2635 u55 55) u59 59) u179 179),(R (R (R Z2635 u55 55) u59 59) u179 179)⟩,⟨(R Z4132 u91 91),(R (R Z7837 u46 46) u47 47),(R Z4132 u91 91),(R Z4132 u91 91)⟩⟩,⟨⟨Z759,(R Z5352 u103 103),Z759,Z759⟩,⟨Z1970,(R (R Z6518 u46 46) u92 92),Z1970,Z1970⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),(R Z7246 u92 92),(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩,Z4557⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4840 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1100 u150 150),Z5554,(R Z1100 u150 150),(R Z1100 u150 150)⟩,⟨Z2220,(R Z6824 u88 88),Z2220,Z2220⟩,⟨Z3390,(R (R (R Z7441 u47 47) u80 80) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z389 1),Z4972,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R Z5823 u114 114),Z1447,Z1447⟩,⟨Z2388,(R Z6990 u92 92),Z2388,Z2388⟩,⟨(R Z3977 u78 78),(R (R (R Z7649 u47 47) u88 88) u94 94),(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩,⟨⟨Z609,(R Z5172 u114 114),Z609,Z609⟩,⟨(R u4 Z1827 4),Z6274,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u60 Z2668 60),Z7147,(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z4198⟩,⟨⟨(R u65 Z845 65),Z5388,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2039,Z6630,Z2039,Z2039⟩,⟨(R u121 Z2935 121),(R Z7290 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4744 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R (R Z5448 u91 91) u114 114),Z941,Z941⟩,⟨(R u57 Z2100 57),Z6732,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2956 57),(R (R Z7350 u47 47) u92 92),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4871 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u56 Z1189 56),(R Z5666 u114 114),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2243,(R Z6890 u92 92),Z2243,Z2243⟩,⟨Z3495,(R Z7477 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z462,Z5027,Z462,Z462⟩,⟨Z1520,(R Z6042 u80 80),Z1520,Z1520⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R Z7053 u80 80),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩,⟨(R Z4023 u78 78),(R Z7743 u94 94),(R Z4023 u78 78),(R Z4023 u78 78)⟩⟩,⟨⟨Z654,Z5250,Z654,Z654⟩,⟨(R u53 Z1879 53),(R Z6358 u92 92),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R (R (R u53 Z2736 53) u55 55) u61 61) u181 181),(R Z7185 u47 47),(R (R (R (R u53 Z2736 53) u55 55) u61 61) u181 181),(R (R (R (R u53 Z2736 53) u55 55) u61 61) u181 181)⟩,Z4390⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4777 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z5481 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2157 u46 46) u170 170),(R Z6764 u80 80),(R (R Z2157 u46 46) u170 170),(R (R Z2157 u46 46) u170 170)⟩,⟨(R (R (R Z3180 u61 61) u64 64) u190 190),(R Z7389 u47 47),(R (R (R Z3180 u61 61) u64 64) u190 190),(R (R (R Z3180 u61 61) u64 64) u190 190)⟩⟩,⟨⟨Z289,Z4911,Z289,Z289⟩,⟨Z1288,(R Z5715 u103 103),Z1288,Z1288⟩,⟨Z2290,Z6919,Z2290,Z2290⟩,⟨Z3613,(R Z7525 u94 94),Z3613,Z3613⟩⟩,⟨⟨Z520,(R Z5090 u91 91),Z520,Z520⟩,⟨Z1720,(R Z6130 u94 94),Z1720,Z1720⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7077 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z4076,Z7806,Z4076,Z4076⟩⟩,⟨⟨(R (R (R Z730 u31 31) u47 47) u143 143),(R Z5292 u114 114),(R (R (R Z730 u31 31) u47 47) u143 143),(R (R (R Z730 u31 31) u47 47) u143 143)⟩,⟨(R (R Z1949 u46 46) u166 166),(R (R Z6454 u88 88) u94 94),(R (R Z1949 u46 46) u166 166),(R (R Z1949 u46 46) u166 166)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z7223 u46 46),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,Z4507⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4807 u78 78) u91 91) u114 114),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R Z5534 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2185,(R (R Z6789 u46 46) u80 80),Z2185,Z2185⟩,⟨Z3357,(R (R (R Z7423 u80 80) u88 88) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4955 u91 91) u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1339 u94 94),(R Z5768 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2344,(R Z6944 u80 80),Z2344,Z2344⟩,⟨Z3726,(R (R Z7627 u46 46) u47 47),Z3726,Z3726⟩⟩,⟨⟨(R u4 Z561 4),(R Z5140 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1787,(R Z6220 u46 46),Z1787,Z1787⟩,⟨Z2647,(R Z7122 u92 92),Z2647,Z2647⟩,⟨Z4150,(R Z7844 u46 46),Z4150,Z4150⟩⟩,⟨⟨(R Z779 u32 32),Z5361,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1974,(R Z6546 u94 94),Z1974,Z1974⟩,⟨(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),(R (R Z7254 u47 47) u94 94),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184)⟩,Z4581⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4844 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5561,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2224,(R Z6834 u92 92),Z2224,Z2224⟩,⟨Z3417,(R (R Z7447 u80 80) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z398 1),Z4993,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z5855 u114 114),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩,⟨(R Z2398 u78 78),(R (R Z6998 u47 47) u94 94),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3988 u78 78),(R Z7665 u88 88),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩,⟨⟨Z618,Z5194,Z618,Z618⟩,⟨(R u4 Z1834 4),(R Z6294 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u60 Z2680 60),(R Z7160 u47 47),(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z4258⟩,⟨⟨Z882,(R Z5397 u114 114),Z882,Z882⟩,⟨(R u56 Z2046 56),Z6646,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2939 121),(R (R Z7297 u80 80) u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4643⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27118 ok27118)
