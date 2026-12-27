import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s28668 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 90117) (lf 90117)) (node (lf 11611234467) (lf 1135026961187029044) (lf 11611234467) (lf 11611234467)) (node (lf 51132458688581) (lf 124806918537272) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980517101) (lf 999889287967916068) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476770955) (lf 8926462004) (lf 11476770955) (lf 11476770955)) (node (lf 7583703081) (lf 1135009369001230394) (lf 7583703081) (lf 7583703081)) (node (lf 52232641372183) (lf 828739303424589836) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 7969840206738331500580) (lf 1728691) (lf 1728691))) (node (node (lf 963853893275631750) (lf 1135024762902249558) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717040758936) (lf 139652339056726) (lf 101717040758936) (lf 101717040758936)) (node (lf 52232909938767) (lf 7674728318260832927758) (lf 52232909938767) (lf 52232909938767)) (node (lf 9408965512754617893054) (lf 1044938474623041596) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1335331) (lf 139649520484396) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 1022401787740766228) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 7969786155846221561878) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473719))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 90671650296583557193433100) (lf 119858981978166) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062963875027697860) (lf 124807723843652) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194343) (lf 882806692772347960) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 963872583899070522) (lf 1171471) (lf 1171471)) (node (lf 12282388643) (lf 981896877006602316) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 720658413281001486) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800679) (lf 7969840213335401267248) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393365) (lf 1135033558995271782) (lf 12416393365) (lf 12416393365)) (node (lf 9224227823600260169882) (lf 15301804132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139653010940118) (lf 8191048004439824875540) (lf 139653010940118) (lf 139653010940118)) (node (lf 3547567) (lf 8191291226307494019142) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044227608580) (lf 837769590141796404) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630279) (lf 1044959918186889238) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 8191210135125922136086) (lf 66528037642341) (lf 66528037642341)) (lf 3359043))) (node (node (node (lf 122887) (lf 3408255) (lf 122887) (lf 122887)) (node (lf 130304812884133) (lf 918836583800078394) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192783) (lf 1044959923018727518) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 999903581619077182) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940557) (lf 126452897726542) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 16107044942) (lf 1499191) (lf 1499191)) (node (lf 52233044189211) (lf 747685508603494414) (lf 52233044189211) (lf 52233044189211)) (node (lf 113643491687329514818043960) (lf 8191210153817619808312) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 120409073868939) (lf 6863008545114027376684) (lf 120409073868939) (lf 120409073868939)) (node (lf 138551150198956) (lf 9371972927815693402198) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709622460577) (lf 828743701471100948) (lf 123709622460577) (lf 123709622460577)) (lf 3195157)) (node (node (lf 127005875314855) (lf 1135009369000722484) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416071) (lf 124807187529788) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 972865490777735194) (lf 892971) (lf 892971)) (lf 3244369))) (node (node (node (lf 1187973) (lf 1080958476085460999) (lf 1187973) (lf 1187973)) (node (lf 16040468623) (lf 125356808634426) (lf 16040468623) (lf 16040468623)) (node (lf 1080987069898621072) (lf 1044923083876270092) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811059) (lf 118757993971800) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 16107217008) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1144037459110920270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817037) (lf 8191102044336818536462) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020088513050138345532) (lf 7305766440476973973564) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 103364428988556) (lf 9298077842039919706156) (lf 103364428988556) (lf 103364428988556)) (node (lf 4228358201) (lf 1022413881831981068) (lf 4228358201) (lf 4228358201)) (node (lf 107598678076773038304280612) (lf 8191048005539336503318) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162407)) (node (node (lf 7046897705) (lf 131948912164916) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 124805576359972) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 7674701303260138422298) (lf 2056395) (lf 2056395)) (lf 3375457)))) (node (node (node (node (lf 548871) (lf 3408241) (lf 548871) (lf 548871)) (node (lf 1532075) (lf 1144037459110920244) (lf 1532075) (lf 1532075)) (node (lf 59929625468997) (lf 1022424880169648188) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906676941) (lf 999890387479543846) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624270987) (lf 139647037456436) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 981896874993238092) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 846753701934104588) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 999889283538714660) (lf 8121131109) (lf 8121131109))) (node (node (lf 1253401) (lf 1080983766396960858) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 131956025983066) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376087631) (lf 8191246159524894654478) (lf 6376087631) (lf 6376087631)) (node (lf 16980517089) (lf 8191327250706466537534) (lf 16980517089) (lf 16980517089))) (node (node (lf 87650737709102135901454371) (lf 9371909854331165917228) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 55530505150531) (lf 1022420479438716948) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 7674674279463350894614) (lf 131407143297191) (lf 131407143297191)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 12214796342) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 1022435875957178438) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958119) (lf 101165807927352) (lf 1958119) (lf 1958119))) (node (node (lf 1140973581) (lf 112159246368844) (lf 1140973581) (lf 1140973581)) (node (lf 837769598262853778) (lf 8486529206778466173004) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103972048137830297584074776) (lf 7010438366023221690382) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798647) (lf 8191246178216592326704) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139161) (lf 819749693805723692) (lf 14564139161) (lf 14564139161)) (node (lf 8389107771) (lf 15436021862) (lf 8389107771) (lf 8389107771)) (node (lf 53332690051153) (lf 846764700808478740) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227913) (lf 8560262136579375169606) (lf 3227913) (lf 3227913))) (node (node (lf 774711505958748292) (lf 981884780365135924) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217785703672605851654) (lf 1022420479841370138) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388489) (lf 8191291199919214952470) (lf 132506789388489) (lf 132506789388489)) (lf 3293509))) (node (node (node (lf 1171591) (lf 3539327) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486564) (lf 8855355991966666555450) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901283135817486237712) (lf 8191020978444014092300) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057660081) (lf 107762877694020) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7674638256168252850316) (lf 138547525812302) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407855654) (lf 1026938369496236110) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 855771899660582926) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1040507) (lf 7674737348549831868472) (lf 1040507) (lf 1040507))) (node (node (lf 12684894363) (lf 7527109346167288709164) (lf 12684894363) (lf 12684894363)) (node (lf 8523341883) (lf 8486529214475047567450) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 846758099980615700) (lf 827491) (lf 827491)) (lf 3326229)) (node (node (lf 15503646887) (lf 981896874993221684) (lf 15503646887) (lf 15503646887)) (node (lf 5973286981) (lf 124808529707088) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 6789194537325686030362) (lf 614443) (lf 614443)) (lf 3227993))) (node (node (node (lf 1253521) (lf 1144008872278605868) (lf 1253521) (lf 1253521)) (node (lf 12819161231) (lf 138550948364346) (lf 12819161231) (lf 12819161231)) (node (lf 6107586579) (lf 8191093036038052151308) (lf 6107586579) (lf 6107586579)) (node (lf 2056437) (lf 127554087092316) (lf 2056437) (lf 2056437))) (node (node (lf 10182836929063844724740) (lf 16912523388) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 1144039658134208590) (lf 1515577) (lf 1515577)) (node (lf 1567320846489067610) (lf 7010591488410552565774) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1139548161054703804) (lf 8191210156016643063868) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6375563287) (lf 1026915279751987244) (lf 6375563287) (lf 6375563287)) (node (lf 1441185969646010416) (lf 1044959917515800588) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 134705543946405) (lf 846764700942696470) (lf 134705543946405) (lf 134705543946405)) (lf 3375405)) (node (node (lf 15637749927) (lf 14630469684) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 1022431475763118118) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 8560145018799807512602) (lf 1941613) (lf 1941613)) (lf 3490145)))) (node (node (node (node (lf 548899) (lf 3506545) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 1144052852273938484) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 124807186972732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906480301) (lf 855780696961564720) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887652990688889487364) (lf 981884783385329718) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030833321) (lf 119860458373196) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804653068439) (lf 8191246158425383026700) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564533) (lf 8560118003799113007142) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410069) (lf 1144034161180262490) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 125359358771296) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523604055) (lf 8560226076996030562318) (lf 8523604055) (lf 8523604055)) (node (lf 17047617760) (lf 8191246189211708604484) (lf 17047617760) (lf 17047617760))) (node (node (lf 12013854883) (lf 8855446056262632734764) (lf 12013854883) (lf 12013854883)) (node (lf 11953940561512800755716) (lf 124804502618132) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076843046387410583718) (lf 7010609507207108591638) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522875))) (node (node (node (lf 172037) (lf 3391869) (lf 172037) (lf 172037)) (node (lf 95119232770189) (lf 981884782378696758) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784527) (lf 1022435876628267088) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992464) (lf 936852087324147772) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 1035940073541779532) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 1035940072535146572) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159866687688) (lf 675618015605342222) (lf 123159866687688) (lf 123159866687688)) (node (lf 17114783927) (lf 7674692312553558081592) (lf 17114783927) (lf 17114783927))) (node (node (lf 50031738707987) (lf 963864884029063212) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094074925) (lf 138554572243056) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 972865490375082004) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195149) (lf 8191327260602071187536) (lf 3195149) (lf 3195149))) (node (node (lf 1026915284316102788) (lf 918836583665713204) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127008023044291) (lf 1022431474957811738) (lf 127008023044291) (lf 127008023044291)) (node (lf 8855486620552901755048) (lf 999881586957320214) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342663))) (node (node (node (lf 204817) (lf 837764092583575557) (lf 204817) (lf 204817)) (node (lf 8707709976289488437388) (lf 981886979388588090) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353741) (lf 6789095450437302304780) (lf 132506252353741) (lf 132506252353741)) (node (lf 16174948529) (lf 972886381901316166) (lf 16174948529) (lf 16174948529))) (node (node (lf 5570207763) (lf 14630821978) (lf 5570207763) (lf 5570207763)) (node (lf 105015777091735) (lf 1144031961552699470) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 972865489972428814) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089211) (lf 7969930289725995352120) (lf 2089211) (lf 2089211))) (node (node (lf 10805747853) (lf 8043618180232095678508) (lf 10805747853) (lf 10805747853)) (node (lf 69823216705591) (lf 9372081016405773746266) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 8191291198819703324692) (lf 1876195) (lf 1876195)) (lf 3490079)) (node (node (lf 3288670247) (lf 1135019264605519924) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 124809469231198) (lf 7047159881) (lf 7047159881)) (node (lf 2056429) (lf 7674674281662374150170) (lf 2056429) (lf 2056429)) (lf 3359067))) (node (node (node (lf 1646745) (lf 9060335668) (lf 1646745) (lf 1646745)) (node (lf 1071961176731369638) (lf 963872582892437562) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14698569923) (lf 792710506405560332) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 6936804524210208047140) (lf 2023651) (lf 2023651))) (node (node (lf 83572884127876) (lf 17046683655) (lf 83572884127876) (lf 83572884127876)) (node (lf 8120639543) (lf 138546787582030) (lf 8120639543) (lf 8120639543)) (node (lf 69825498701915) (lf 8191183109130111352846) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902398014) (lf 8191246184813662093372) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4228046863) (lf 117659287601196) (lf 4228046863) (lf 4228046863)) (node (lf 175925887434800) (lf 1022424877082640398) (lf 175925887434800) (lf 175925887434800)) (node (lf 9003056068993060733092) (lf 972865490509299734) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309873)) (node (node (lf 12416589993) (lf 16107044916) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 1022431476434206768) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 8191327230915257237530) (lf 7584194605) (lf 7584194605)) (lf 3391845)))) (node (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 9371783759039157452854) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 1022431477373730878) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211023) (lf 999895885037682736) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758472331) (lf 1135007170716205110) (lf 13758472331) (lf 13758472331)) (node (lf 3691421747) (lf 131955086458956) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 720657313769357326) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 7969822198936891752496) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780631) (lf 1144039658604183652) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276699) (lf 138553498501216) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862871) (lf 720658413683654676) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260675) (lf 8560262135479863541828) (lf 3260675) (lf 3260675))) (node (node (lf 55528894341157) (lf 8855473077860397006892) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 1022424877619511318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 8191201127926667378710) (lf 66527500755045) (lf 66527500755045)) (lf 3440961))) (node (node (node (lf 1220741) (lf 3506557) (lf 1220741) (lf 1220741)) (node (lf 103915728511117) (lf 1035927977907241014) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644899552838074382) (lf 124809066020952) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312604388730732592) (lf 891817190561988670) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879456911) (lf 117656804573262) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 14630469710) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008925627905540248) (lf 7010456380421731205134) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 66527500640313) (lf 7305766438277950718008) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 1080958476085526572) (lf 12550627467) (lf 12550627467)) (node (lf 12685107373) (lf 139654889193596) (lf 12685107373) (lf 12685107373)) (node (lf 15101321425) (lf 7674584206371291693076) (lf 15101321425) (lf 15101321425)) (node (lf 3162383) (lf 999917870841036888) (lf 3162383) (lf 3162383))) (node (node (lf 10847144912192706764806) (lf 1008908577555300404) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1035945575462789254) (lf 124805576917028) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909421) (lf 846764701211131930) (lf 909421) (lf 909421)) (lf 3457359))) (node (node (node (lf 1187975) (lf 11543085063) (lf 1187975) (lf 1187975)) (node (lf 11879637135) (lf 102262635085882) (lf 11879637135) (lf 11879637135)) (node (lf 1080987069898653896) (lf 882793497290637324) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 958515) (lf 972891879459455056) (lf 958515) (lf 958515))) (node (node (lf 14161191059) (lf 15301910628) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 1135026961187029070) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126021967331868826) (lf 6789140487533087719438) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329366109) (lf 8191327247407931654200) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 846764701211852940) (lf 9371783753541599313964) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 140200551866551) (lf 1144039658134372452) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 6936669408524805292054) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 3825541157) (lf 119852807864372) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 1022418281489170468) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 7010609509406131847194) (lf 1958091) (lf 1958091)) (lf 3539291))) (node (node (node (lf 1812045835) (lf 119855827861556) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176328683662) (lf 9371954898024021098554) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 52232775721031) (lf 7231952416195958210572) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056403) (lf 828752497564123172) (lf 2056403) (lf 2056403))) (node (node (lf 100615582834835) (lf 1026938371845161046) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717040758936) (lf 126458199326806) (lf 101717040758936) (lf 101717040758936)) (node (lf 6510338135) (lf 8191201123528620867598) (lf 6510338135) (lf 6510338135)) (node (lf 17114783935) (lf 8560226102284798001212) (lf 17114783935) (lf 17114783935))) (node (node (lf 1288081174635429910) (lf 126455380754476) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 97322144410151951708749891) (lf 1022435872199081998) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029942616103) (lf 6789140491931134230550) (lf 61029942616103) (lf 61029942616103)) (lf 3473717)) (node (node (lf 3959791659) (lf 1026938369496236084) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 855785090914435128) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 828752502127525924) (lf 8389501005) (lf 8389501005)) (lf 3408231))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 286725) (lf 286725)) (node (lf 12550774955) (lf 1144034160575987764) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140421) (lf 999900278990553144) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177933) (lf 1044925284241702948) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624254603) (lf 9060679732) (lf 13624254603) (lf 13624254603)) (node (lf 7583703057) (lf 1144016568390189114) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038389123694614) (lf 8191183108030599725068) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9224480056518695862450) (lf 846766896073637924) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7896026202252887867526) (lf 1144031962157006934) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416516248) (lf 123159932829786) (lf 12416516248) (lf 12416516248)) (node (lf 69825364451415) (lf 8191237152325639897102) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114833137) (lf 8191246185913173721150) (lf 17114833137) (lf 17114833137))) (node (node (lf 2617548835) (lf 8043744281021662281772) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 124805308383252) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 6936804516513626652694) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178809))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 123157516910646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 936861435992506508) (lf 1022439174357893188) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114734831) (lf 891813892027105336) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961593089371192508422) (lf 1008908580172857402) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12282388627) (lf 9298140910026889052236) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 6124994650483552600078) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523800663) (lf 7969849220534656024624) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877013) (lf 1135039056553410672) (lf 14563877013) (lf 14563877013)) (node (lf 1548349) (lf 138553766936676) (lf 1548349) (lf 1548349)) (node (lf 139652943790294) (lf 738678309751390228) (lf 139652943790294) (lf 139652943790294)) (node (lf 3383707) (lf 8560226107782356140102) (lf 3383707) (lf 3383707))) (node (node (lf 95119098552483) (lf 918834384642424884) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630687899719) (lf 124805308432410) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 7674737329858134196246) (lf 66527500738633) (lf 66527500738633)) (lf 3195205))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 112162668904506) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 720654015100207116) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177961) (lf 1044939577892864062) (lf 16175177961) (lf 16175177961))) (node (node (lf 11879587985) (lf 131950321729614) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930791) (lf 983118) (lf 34638441930791) (lf 34638441930791)) (node (lf 51133398278171) (lf 792721504877281294) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872496543862660726840) (lf 8560145035292481929272) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 981886983751221386) (lf 100067101294636) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 9371981935014948159574) (lf 1564735) (lf 1564735)) (node (lf 15101272225) (lf 7010609506107596963860) (lf 15101272225) (lf 15101272225)) (lf 3227925)) (node (node (lf 12282290339) (lf 1144016568389681204) (lf 12282290339) (lf 12282290339)) (node (lf 5973286983) (lf 124807321747518) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 87971265740826) (lf 909387) (lf 909387)) (lf 3342673))) (node (node (node (lf 1253509) (lf 94566926450732) (lf 1253509) (lf 1253509)) (node (lf 12819194023) (lf 126456320278586) (lf 12819194023) (lf 12819194023)) (node (lf 8855446076609772716176) (lf 6789140486433576091660) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 679987) (lf 999917875270238296) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 16107233392) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 1080989262411497550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 68725987057755) (lf 7674638246268285353998) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852565098911132447113276) (lf 7674701321951836094524) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103364831641740) (lf 9371864818334892130348) (lf 103364831641740) (lf 103364831641740)) (node (lf 4228358193) (lf 1022424876948422668) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076771388835266596) (lf 747685509140365334) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211559)) (node (node (lf 11342766245) (lf 8053702708) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 1044959919126413348) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 7969849208440028119066) (lf 2056363) (lf 2056363)) (lf 3408225)))) (node (node (node (node (lf 286731) (lf 3441009) (lf 286731) (lf 286731)) (node (lf 1400971) (lf 1144039658134208564) (lf 1400971) (lf 1400971)) (node (lf 51132458639373) (lf 1022425979681292348) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676909) (lf 1044926383753330726) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476885643) (lf 100064618463286) (lf 11476885643) (lf 11476885643)) (node (lf 16174686381) (lf 1026932871938031692) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415255) (lf 8560136003903971360780) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131061) (lf 6789194543922755797030) (lf 8121131061) (lf 8121131061))) (node (node (lf 1677910037) (lf 119855828107354) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 14630715482) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523604059) (lf 8560181040999756775438) (lf 8523604059) (lf 8523604059)) (node (lf 139654890127584) (lf 999903577189875774) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 11208532131) (lf 8265123224305089069100) (lf 11208532131) (lf 11208532131)) (node (lf 11953832472922519257092) (lf 1022424877485293588) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394310) (lf 7969822184643240591382) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440955))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 103915728511147) (lf 138550679928886) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062963875027648652) (lf 124807858061382) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2089199) (lf 999900283084193848) (lf 2089199) (lf 2089199))) (node (node (lf 3288473615) (lf 13691297868) (lf 3288473615) (lf 3288473615)) (node (lf 33538661834789) (lf 8855464088253328293964) (lf 33538661834789) (lf 33538661834789)) (node (lf 12691900407449987383320) (lf 7305586271203111387150) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 7986667575) (lf 936845485690978352) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969822190145161576596) (lf 837764092583641132) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064504365) (lf 138553901154406) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690018385) (lf 855771900063236116) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260681) (lf 999907975236386886) (lf 3260681) (lf 3260681))) (node (node (lf 8412490009117514285188) (lf 1008906378532012084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 1130507970409906202) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388457) (lf 972859989058846742) (lf 132506789388457) (lf 132506789388457)) (lf 3342661))) (node (node (node (lf 1237127) (lf 94561490010117) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 918836586618650682) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901350691461164236816) (lf 720658413146783756) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175145169) (lf 999906880153960516) (lf 16175145169) (lf 16175145169))) (node (node (lf 1204243) (lf 139647037456462) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1080981565829988430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 882793497424855054) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007707) (lf 7969885253729721565240) (lf 1007707) (lf 1007707))) (node (node (lf 10403094669) (lf 837764093925867564) (lf 10403094669) (lf 10403094669)) (node (lf 516151) (lf 8855473103149164445786) (lf 516151) (lf 516151)) (node (lf 843875) (lf 8191201126827155750932) (lf 843875) (lf 843875)) (lf 3162391)) (node (node (lf 8486322021408760414342) (lf 1008918473160097844) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 124809066578008) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 7969786158045244817434) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277145))) (node (node (node (lf 1384593) (lf 100064484048948) (lf 1384593) (lf 1384593)) (node (lf 16040386703) (lf 139650460008506) (lf 16040386703) (lf 16040386703)) (node (lf 14698602707) (lf 7010555458514021908492) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 1044957170078908510) (lf 2007267) (lf 2007267))) (node (node (lf 1243006692703223812) (lf 16912539772) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 3825655861) (lf 126451891093582) (lf 3825655861) (lf 3825655861)) (node (lf 1567320846489067596) (lf 7305739393590442262542) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 2089087) (lf 8560145037491505184828) (lf 2089087) (lf 2089087))) (node (node (lf 4228079631) (lf 1035922479140945964) (lf 4228079631) (lf 4228079631)) (node (lf 175926021685304) (lf 124805308334094) (lf 175926021685304) (lf 175926021685304)) (node (lf 9003074085041039229124) (lf 855771900197453846) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440941)) (node (node (lf 11879653541) (lf 15033172020) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 124805710577702) (lf 5302231115) (lf 5302231115)) (node (lf 7584194661) (lf 8191246166121964421146) (lf 7584194661) (lf 7584194661)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 102266795671606) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 1022439173821022268) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 936845490254381104) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 1008906381149601846) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132503030833297) (lf 123158993305676) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571270) (lf 7969930265536739541004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549861) (lf 8191246172719034187814) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972893717) (lf 1035951068658057312) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559987) (lf 126458870415456) (lf 105016045559987) (lf 105016045559987)) (node (lf 8523604047) (lf 8191327224318187470862) (lf 8523604047) (lf 8523604047)) (node (lf 16913400032) (lf 7969930296323065118788) (lf 16913400032) (lf 16913400032))) (node (node (lf 8338730055520019054755) (lf 9298167914032467279916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 1044959918052671508) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 7305757412386998288406) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3350935))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (node (lf 103915460059277) (lf 9298140897932261146678) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232104501263) (lf 124808529150032) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992432) (lf 972880884343177276) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436219409) (lf 1144026464464650316) (lf 5436219409) (lf 5436219409)) (node (lf 33538661720085) (lf 1135019264605880396) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008925627905540248) (lf 8191029986742780477454) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781975) (lf 7969840217733447778360) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738707979) (lf 981879282806980652) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107765) (lf 139654083887216) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457315920) (lf 87970863087636) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244301) (lf 8560262142076933308496) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 102259816349748) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 1022435873004388378) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1049465172316979368) (lf 8560289131788860375062) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457357))) (node (node (node (lf 335889) (lf 837764097616855084) (lf 335889) (lf 335889)) (node (lf 12819243179) (lf 1008908577555464250) (lf 12819243179) (lf 12819243179)) (node (lf 123709085556881) (lf 7010456379322219577356) (lf 123709085556881) (lf 123709085556881)) (node (lf 8892402629997261095088) (lf 108862389321798) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10134659219) (lf 14630838362) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1008926169741606990) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 87970460434446) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056411) (lf 936849883737489464) (lf 2056411) (lf 2056411))) (node (node (lf 12684894357) (lf 8855274919476792344620) (lf 12684894357) (lf 12684894357)) (node (lf 8523341883) (lf 8486529217773582450784) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 999880487445692436) (lf 1892579) (lf 1892579)) (lf 3359011)) (node (node (lf 3825541159) (lf 1144026463994478644) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 138003608764510) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 828747000005984282) (lf 1941707) (lf 1941707)) (lf 3391835))) (node (node (node (lf 1646761) (lf 1089588) (lf 1646761) (lf 1646761)) (node (lf 1071953479747289230) (lf 8855419042361449857082) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14698569875) (lf 8191147079233580695564) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 7010591500505180471332) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 17046757502) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 1144052852273938510) (lf 8120639541) (lf 8120639541)) (node (lf 6510338139) (lf 8560117990604973473806) (lf 6510338139) (lf 6510338139)) (node (lf 14093884496544365527102) (lf 7969930291925018607676) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6375530511) (lf 119858310889516) (lf 6375530511) (lf 6375530511)) (node (lf 1597507) (lf 1022425976594284558) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 87970997305366) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375413)) (node (node (lf 15637815465) (lf 983092) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 124806381666352) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 999883785980575770) (lf 8389501029) (lf 8389501029)) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 33538393350157) (lf 112162400469046) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724033677) (lf 1022425980218163268) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 1044931881311469616) (lf 8523735143) (lf 8523735143))) (node (node (lf 11611021453) (lf 102263641718842) (lf 11611021453) (lf 11611021453)) (node (lf 3959857203) (lf 13691191372) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061472918) (lf 6789068429939049660430) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 8191183127821809025072) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393367) (lf 1144039658738401380) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 139653010145376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699612375) (lf 8191029990041315360788) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293443) (lf 999906875724759108) (lf 3293443) (lf 3293443))) (node (node (lf 88253503491431971867082756) (lf 9371981911925203976236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026930679425286276) (lf 1022425977131155478) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498697) (lf 7674701301061115166742) (lf 57731273498697) (lf 57731273498697)) (lf 3473729))) (node (node (node (lf 1351813) (lf 3539325) (lf 1351813) (lf 1351813)) (node (lf 130304812916909) (lf 1135007169977974838) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712209) (lf 1044959922616074328) (lf 1712209) (lf 1712209)) (node (lf 16175194345) (lf 936853186835775550) (lf 16175194345) (lf 16175194345))) (node (node (lf 14026940559) (lf 119855827861582) (lf 14026940559) (lf 14026940559)) (node (lf 93091568007182266614972436) (lf 15033172046) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123159866572952) (lf 7969687072256372719630) (lf 123159866572952) (lf 123159866572952)) (node (lf 13872496543863466164312) (lf 7674701319752812838968) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14698111115) (lf 94566053478444) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021037) (lf 8855419057754612645974) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025113761) (lf 738671708923527188) (lf 123710025113761) (lf 123710025113761)) (lf 3211535)) (node (node (lf 10847144912192639614982) (lf 1026922976333217844) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575395639430) (lf 124805711134758) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893027) (lf 855771900465889306) (lf 893027) (lf 893027)) (lf 3490127))) (node (node (node (lf 1253511) (lf 11543830572) (lf 1253511) (lf 1253511)) (node (lf 16040468647) (lf 117660227125306) (lf 16040468647) (lf 16040468647)) (node (lf 1008921229187940496) (lf 936836692819181580) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974947) (lf 114359947460688) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 1144034160575987790) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331803290) (lf 6789149494732342476814) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14020088513050675347548) (lf 999900278654992440) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 87971266199692) (lf 112161729380396) (lf 87971266199692) (lf 87971266199692)) (node (lf 17114325179) (lf 9372081021903331885156) (lf 17114325179) (lf 17114325179)) (node (lf 59930430971941) (lf 7010456384819777716246) (lf 59930430971941) (lf 59930430971941)) (lf 3260709)) (node (node (lf 7046766629) (lf 123151745400884) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 1022420480512458788) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 846761398515499034) (lf 1958059) (lf 1958059)) (lf 3244381))) (node (node (node (lf 1812062219) (lf 123154362794036) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 1026922977675739194) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 7305739392490930634764) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056371) (lf 7010609514903689986084) (lf 2056371) (lf 2056371))) (node (node (lf 118209782161559) (lf 1035945571099918422) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416630952) (lf 131955757547606) (lf 12416630952) (lf 12416630952)) (node (lf 69825498701903) (lf 7969849201842958352398) (lf 69825498701903) (lf 69825498701903)) (node (lf 17114718431) (lf 972880879779774524) (lf 17114718431) (lf 17114718431))) (node (node (lf 15100813465) (lf 131952938975276) (lf 15100813465) (lf 15100813465)) (node (lf 13356277955) (lf 124804099964942) (lf 13356277955) (lf 13356277955)) (node (lf 65427989127239) (lf 7305658333195195957270) (lf 65427989127239) (lf 65427989127239)) (lf 3359031)) (node (node (lf 3959775267) (lf 1080981565829988404) (lf 3959775267) (lf 3959775267)) (node (lf 981896882577490058) (lf 1022421581366280248) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8389500973) (lf 846766900637040676) (lf 8389500973) (lf 8389500973)) (lf 3424615))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 1080987063388209204) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 1044959920468590648) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177901) (lf 828753601639153702) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403045515) (lf 138547525812276) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914660876304) (lf 9372080998813587701818) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441748119) (lf 7010609501709550452748) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 8191201135623248773156) (lf 2007157) (lf 2007157))) (node (node (lf 963870386017198214) (lf 1008926172358901850) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1531963) (lf 125358956118106) (lf 1531963) (lf 1531963)) (node (lf 6376087639) (lf 7674737325460087685134) (lf 6376087639) (lf 6376087639)) (node (lf 17114833121) (lf 7969930293024530235454) (lf 17114833121) (lf 17114833121))) (node (node (lf 3422855203) (lf 8486466138791496826924) (lf 3422855203) (lf 3422855203)) (node (lf 14161633475) (lf 1022407285298987028) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 7010591492808599076886) (lf 135805324288167) (lf 135805324288167)) (lf 3277113))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 125356540198966) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 1044959921273897028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974511) (lf 936849888300892216) (lf 1974511) (lf 1974511))) (node (node (lf 79174434898054) (lf 102263642062906) (lf 79174434898054) (lf 79174434898054)) (node (lf 12550824099) (lf 9371927886321861476428) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210438467608) (lf 6789077437138304417806) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800631) (lf 7674728336952530599984) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458905) (lf 138547525812344) (lf 12416458905) (lf 12416458905)) (node (lf 4094124085) (lf 139653278580836) (lf 4094124085) (lf 4094124085)) (node (lf 1843297) (lf 792721505279934484) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 972886377337913414) (lf 3178761) (lf 3178761))) (node (node (lf 125905424130211) (lf 100060793061428) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687948871) (lf 1022407285701640218) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404901) (lf 891795195766030358) (lf 132506789404901) (lf 132506789404901)) (lf 3227973))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (node (lf 130304812884109) (lf 8043699252721969889338) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843418129) (lf 6789041407241773760524) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177937) (lf 891820489096872004) (lf 16175177937) (lf 16175177937))) (node (node (lf 14027071633) (lf 131950455947342) (lf 14027071633) (lf 14027071633)) (node (lf 31339772698647) (lf 16912449614) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909905947) (lf 828750301896310798) (lf 52232909905947) (lf 52232909905947)) (node (lf 13872496542763149099064) (lf 7674728341350577111096) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805797013) (lf 7896026213243641315372) (lf 10805797013) (lf 10805797013)) (node (lf 4228341815) (lf 9372081014206750490710) (lf 4228341815) (lf 4228341815)) (node (lf 15101206689) (lf 7674692292762348781588) (lf 15101206689) (lf 15101206689)) (lf 3277077)) (node (node (lf 15503515811) (lf 112155421147188) (lf 15503515811) (lf 15503515811)) (node (lf 7047028807) (lf 124807724400708) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 999887088542007322) (lf 909355) (lf 909355)) (lf 3424599))) (node (node (node (lf 1384581) (lf 94567060668460) (lf 1384581) (lf 1384581)) (node (lf 11476983951) (lf 131953878499386) (lf 11476983951) (lf 11476983951)) (node (lf 6107619411) (lf 6936714439023520940044) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 1044953871544025176) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 1089656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 125352379449422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605901) (lf 8191147080333092323342) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980549821) (lf 7969849227131725791292) (lf 16980549821) (lf 16980549821))) (node (node (lf 1812127759) (lf 11543363628) (lf 1812127759) (lf 1812127759)) (node (lf 4228325425) (lf 1022431474018287628) (lf 4228325425) (lf 4228325425)) (node (lf 134705812644005) (lf 792721505414152214) (lf 134705812644005) (lf 134705812644005)) (lf 3309863)) (node (node (lf 11879653543) (lf 138546787237940) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 1022420480646676518) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 855768597770256410) (lf 1663147) (lf 1663147)) (lf 3440993)))) (node (node (node (node (lf 548875) (lf 3457393) (lf 548875) (lf 548875)) (node (lf 12550758563) (lf 138546787582004) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947140) (lf 1022431477239513148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484301) (lf 828759099197292592) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624369291) (lf 12214902838) (lf 13624369291) (lf 13624369291)) (node (lf 16174686377) (lf 112158239735884) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631447) (lf 8191210129628363997196) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566565) (lf 8560081975002093977638) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410071) (lf 1135026961925505114) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 138553095848026) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364418639) (lf 936826793993306126) (lf 69825364418639) (lf 69825364418639)) (node (lf 17047716080) (lf 8560289153779092930622) (lf 17047716080) (lf 17047716080))) (node (node (lf 11476967587) (lf 9298140892434703007788) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 1022425976996937748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 828744800982728726) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 139650191573046) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784583) (lf 1022439174492110918) (lf 52232238784583) (lf 52232238784583)) (node (lf 1974385) (lf 1044936279357980728) (lf 1974385) (lf 1974385))) (node (node (lf 5435957263) (lf 13691314252) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 1026932873280389196) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709622509769) (lf 7674521152677973508110) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783975) (lf 8191291214212866113584) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 94563234906156) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 139653412798566) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555800657) (lf 882793497827508244) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293449) (lf 8560289158177139441734) (lf 3293449) (lf 3293449))) (node (node (lf 1026913085091496068) (lf 1135007169977434164) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217821735768226848774) (lf 1022424877887946778) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080992019110461640) (lf 8191327228716233981974) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211591))) (node (node (node (lf 1368199) (lf 94561490010119) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 9298077849736501100602) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556937) (lf 6789077436038792790028) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175145137) (lf 1044942876427747396) (lf 16175145137) (lf 16175145137))) (node (node (lf 1543675923) (lf 14362386518) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 117655797940302) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584816600607743361050) (lf 891800696679612430) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007675) (lf 891813887463702584) (lf 1007675) (lf 1007675))) (node (node (lf 12684845205) (lf 102266124582956) (lf 12684845205) (lf 12684845205)) (node (lf 8523341879) (lf 9298194960918998990938) (lf 8523341879) (lf 8523341879)) (node (lf 811075) (lf 8191210134026410508308) (lf 811075) (lf 811075)) (lf 3211543)) (node (node (lf 1384489) (lf 1026932871938015284) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 15235022940) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 6936804518712649908250) (lf 1958125) (lf 1958125)) (lf 3293529))) (node (node (node (lf 1646737) (lf 102263507337268) (lf 1646737) (lf 1646737)) (node (lf 16040583311) (lf 8043744288718243676218) (lf 16040583311) (lf 16040583311)) (node (lf 14430134467) (lf 7231916387398939181068) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 7010555471708161441828) (lf 2007251) (lf 2007251))) (node (node (lf 10182836929063844724740) (lf 17046683653) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136309) (lf 1135033558256894030) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 7674674275065304383502) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 8560172059089269456956) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375563279) (lf 1080958476085739564) (lf 6375563279) (lf 6375563279)) (node (lf 175926021685296) (lf 1022408384407977998) (lf 175926021685296) (lf 175926021685296)) (node (lf 9003074085041039229092) (lf 882793497961725974) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457325)) (node (node (lf 12416524453) (lf 15301640244) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 1022418282294476848) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 7969930273233320935450) (lf 8389533805) (lf 8389533805)) (lf 3539297)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 33538393350187) (lf 7896044233139708969014) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724082829) (lf 1044959920737026108) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211047) (lf 972874287273410608) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797121270329483268) (lf 1026920779524898870) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1080961228892078224) (lf 125358016593996) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8191327264458147414166) (lf 8191291194421656813580) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16913440996) (lf 8191291208715307974694) (lf 16913440996) (lf 16913440996))) (node (node (lf 5973155865) (lf 1035953267547095140) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559979) (lf 131956428636256) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025195735) (lf 999877188910809102) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162371) (lf 8191291225207982391364) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 9371954890327439704108) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 124805308399638) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 7969840199041750106134) (lf 1908841) (lf 1908841)) (lf 3375425))) (node (node (node (lf 565253) (lf 3441021) (lf 565253) (lf 565253)) (node (lf 103915728511141) (lf 1026920778652483638) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465414) (lf 1022439175163199568) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510795824) (lf 103364831182908) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731956877) (lf 1089614) (lf 9731956877) (lf 9731956877)) (node (lf 93089501971846011145191444) (lf 1144026463994839116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159866687640) (lf 720660612304289806) (lf 123159866687640) (lf 123159866687640)) (node (lf 16577781943) (lf 846777891189915704) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 1008900880973856812) (lf 12550627475) (lf 12550627475)) (node (lf 8389107757) (lf 16912449656) (lf 8389107757) (lf 8389107757)) (node (lf 15101321433) (lf 999887088139354132) (lf 15101321433) (lf 15101321433)) (node (lf 3260685) (lf 999913472794525776) (lf 3260685) (lf 3260685))) (node (node (lf 10846928731713944436742) (lf 12482723892) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1035937878814244998) (lf 124804905271322) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080992019110232232) (lf 792721505682587674) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3490125))) (node (node (node (lf 598033) (lf 94567060324396) (lf 598033) (lf 598033)) (node (lf 11879669903) (lf 1026922976333381690) (lf 11879669903) (lf 11879669903)) (node (lf 132506252353737) (lf 792721504743063564) (lf 132506252353737) (lf 132506252353737)) (node (lf 974965) (lf 999907979665588294) (lf 974965) (lf 974965))) (node (node (lf 10403094675) (lf 15033475168) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 1080983764853276750) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 999887087736700942) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056379) (lf 8191291218610912624696) (lf 2056379) (lf 2056379))) (node (node (lf 12684894349) (lf 837764096744439852) (lf 12684894349) (lf 12684894349)) (node (lf 8523341879) (lf 8855464099248444571744) (lf 8523341879) (lf 8523341879)) (node (lf 1859779) (lf 720660612841160726) (lf 1859779) (lf 1859779)) (lf 3457315)) (node (node (lf 7046766631) (lf 639028) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 127558583844968) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 8191183115727181119514) (lf 1941675) (lf 1941675)) (lf 3440987))) (node (node (node (lf 7379454317793767374980) (lf 1105972) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071961176731369614) (lf 981886981401952314) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1761367) (lf 6936804511016068513804) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 7231952429390097743908) (lf 2023603) (lf 2023603))) (node (node (lf 5838921751) (lf 981902375571374166) (lf 5838921751) (lf 5838921751)) (node (lf 8120639513) (lf 119861129461846) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001999) (lf 7010609502809062080526) (lf 53332690001999) (lf 53332690001999)) (node (lf 115457101795695841518534718) (lf 936852082760745020) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6375858199) (lf 123156845821996) (lf 6375858199) (lf 6375858199)) (node (lf 4765294659) (lf 936826794463068174) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 999887088273571862) (lf 1892455) (lf 1892455)) (lf 3391797)) (node (node (lf 15637881001) (lf 16912449588) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 1044959919931719728) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 747687708834709540) (lf 7315693645) (lf 7315693645)) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 59927477755949) (lf 918834387595395126) (lf 59927477755949) (lf 59927477755949)) (node (lf 130306155323533) (lf 1022431477776384068) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927759) (lf 846777895753318456) (lf 7449927759) (lf 7449927759))) (node (node (lf 13758734477) (lf 12483338298) (lf 13758734477) (lf 13758734477)) (node (lf 3959873587) (lf 138552156323916) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 8191020979543525720078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 8560118009296671146032) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563877015) (lf 1080990363332509798) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150619963546) (lf 126459138850916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123160269373654) (lf 720660612706942996) (lf 123160269373654) (lf 123160269373654)) (node (lf 3416479) (lf 7969930297422576746566) (lf 3416479) (lf 3416479))) (node (node (lf 88255274378863047984037892) (lf 1144008871808794668) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878448541828) (lf 1022431474689376278) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498665) (lf 7969849206241004863510) (lf 57731273498665) (lf 57731273498665)) (lf 3522881))) (node (node (node (lf 1613957) (lf 3359103) (lf 1613957) (lf 1613957)) (node (lf 130304007577741) (lf 1144014369366933558) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412365) (lf 124809468690524) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194321) (lf 972881983854805054) (lf 16175194321) (lf 16175194321))) (node (node (lf 10805715085) (lf 123154362794062) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 15301640270) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1794139) (lf 693632414114856974) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 7969849224932702535736) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698373275) (lf 1135001672419278892) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 9298140915524447191126) (lf 16980091067) (lf 16980091067)) (node (lf 15101321377) (lf 7010591491709087449108) (lf 15101321377) (lf 15101321377)) (lf 3244303)) (node (node (lf 11342766243) (lf 1080966172666970164) (lf 11342766243) (lf 11342766243)) (node (lf 1646665) (lf 124806382223408) (lf 1646665) (lf 1646665)) (node (lf 1007725) (lf 882793498230161434) (lf 1007725) (lf 1007725)) (lf 3178833))) (node (node (node (lf 1384583) (lf 1026915279751708677) (lf 1384583) (lf 1384583)) (node (lf 12819243151) (lf 119859250413626) (lf 12819243151) (lf 12819243151)) (node (lf 1080978823225868432) (lf 87970326216716) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974931) (lf 999913477223727184) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 15436128358) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1026943867054456910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020317460381850) (lf 7305658328797149446158) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14020088513050675347516) (lf 8560289150480558047288) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 103364831690900) (lf 8043699245025388494892) (lf 103364831690900) (lf 103364831690900)) (node (lf 17114325175) (lf 1135033558257041510) (lf 17114325175) (lf 17114325175)) (node (lf 57731139018789) (lf 7969687076654419230742) (lf 57731139018789) (lf 57731139018789)) (lf 3309861)) (node (node (lf 3825606697) (lf 125351037091892) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 1022424878559035428) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 8191201130125690634266) (lf 1859787) (lf 1859787)) (lf 3342685))) (node (node (node (lf 9597722763) (lf 126452897726516) (lf 9597722763) (lf 9597722763)) (node (lf 3288702993) (lf 9371972912422530613306) (lf 3288702993) (lf 3288702993)) (node (lf 48934106488855) (lf 7674674273965792755724) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 7231970443788607258660) (lf 1859795) (lf 1859795))) (node (node (lf 118209782145171) (lf 1080981567373705302) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416630936) (lf 14362280022) (lf 12416630936) (lf 12416630936)) (node (lf 6510338127) (lf 8191210130727875624974) (lf 6510338127) (lf 6510338127)) (node (lf 17114718399) (lf 8191327249606954909756) (lf 17114718399) (lf 17114718399))) (node (node (lf 15100813457) (lf 11543707692) (lf 15100813457) (lf 15100813457)) (node (lf 13624713411) (lf 1022439170734014478) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 8191102048734865047574) (lf 57731273252903) (lf 57731273252903)) (lf 3408183)) (node (node (lf 3959775243) (lf 1008926169741606964) (lf 3959775243) (lf 3959775243)) (node (lf 1679437) (lf 1022424879901212728) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 936838893184614436) (lf 7315497005) (lf 7315497005)) (lf 3457383))))) (node (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 1135030259721961524) (lf 1400995) (lf 1400995)) (node (lf 51132727140365) (lf 1022421581634715708) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484325) (lf 936839992696242214) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 139646903238708) (lf 11476787339) (lf 11476787339)) (node (lf 11879686313) (lf 13690847308) (lf 11879686313) (lf 11879686313)) (node (lf 122610110881943) (lf 7969840193544191967244) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389599349) (lf 8191291207615796346916) (lf 8389599349) (lf 8389599349))) (node (node (lf 963870385950048390) (lf 1035947770123173978) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638710399003) (lf 126458467762266) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364451407) (lf 891790797719519246) (lf 69825364451407) (lf 69825364451407)) (node (lf 17114734817) (lf 8191291221909447508030) (lf 17114734817) (lf 17114734817))) (node (node (lf 2886000675) (lf 8855401020266358947884) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1022418280415428628) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 7305739397988488773654) (lf 128108608413863) (lf 128108608413863)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 131953610063926) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062963875027697804) (lf 1022431477910601798) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718439) (lf 972878685319921720) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 1135009369739460666) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 8412724216084984234060) (lf 12550824083) (lf 12550824083)) (node (lf 12691900403601495359512) (lf 6936651389728249266190) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986798679) (lf 882802290162434096) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942553) (lf 1144052852743716988) (lf 14563942553) (lf 14563942553)) (node (lf 4094124077) (lf 131956831289446) (lf 4094124077) (lf 4094124077)) (node (lf 53332690051161) (lf 828750302298963988) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211529) (lf 8191327255104513048646) (lf 3211529) (lf 3211529))) (node (node (lf 125905692565667) (lf 12214255668) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 1022418280818081818) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404841) (lf 8191246163922941165590) (lf 132506789404841) (lf 132506789404841)) (lf 3260741))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 8265060181606887161914) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553310987325458780586000) (lf 6789068428839538032652) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177905) (lf 936856485370658884) (lf 16175177905) (lf 16175177905))) (node (node (lf 14027202705) (lf 9060679758) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 17046683726) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 846764700405825550) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1024123) (lf 882806688208945208) (lf 1024123) (lf 1024123))) (node (node (lf 10805797005) (lf 8855256905078282829868) (lf 10805797005) (lf 10805797005)) (node (lf 516155) (lf 9371954915616207143002) (lf 516155) (lf 516155)) (node (lf 1013431976446263456) (lf 7969840197942238478356) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293461)) (node (node (lf 127005875298467) (lf 13690830900) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416069) (lf 124807858618438) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 1044923084815794202) (lf 811051) (lf 811051)) (lf 3211609))) (node (node (node (lf 1646725) (lf 1135001673158066220) (lf 1646725) (lf 1646725)) (node (lf 12819193999) (lf 12483231802) (lf 12819193999) (lf 12819193999)) (node (lf 6107586627) (lf 7010501415318493364236) (lf 6107586627) (lf 6107586627)) (node (lf 2023669) (lf 122056528871516) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 1106040) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1135032458745249870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057741) (lf 6936804512115580141582) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980484285) (lf 855787289467928636) (lf 16980484285) (lf 16980484285))) (node (node (lf 4228079639) (lf 963864884029276204) (lf 4228079639) (lf 4228079639)) (node (lf 4094107697) (lf 124803965747212) (lf 4094107697) (lf 4094107697)) (node (lf 128108474179749) (lf 828750302433181718) (lf 128108474179749) (lf 128108474179749)) (lf 3326247)) (node (node (lf 12416524455) (lf 14362001460) (lf 12416524455) (lf 12416524455)) (node (lf 8560262142083443769540) (lf 1022424878693253158) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023323630321834) (lf 8191210137324945391642) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473761)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 12550758539) (lf 139646433427508) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 1022435875286089788) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484269) (lf 846773497706807344) (lf 16980484269) (lf 16980484269))) (node (node (lf 1155085) (lf 12214919222) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 117661435084876) (lf 16174686353) (lf 16174686353)) (node (lf 122609976533143) (lf 8191237151226128269324) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 8191183122324250886182) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893719) (lf 1144034161046044762) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 139652607492186) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376054863) (lf 8191291195521168441358) (lf 6376054863) (lf 6376054863)) (node (lf 17047716064) (lf 7674737355146901635140) (lf 17047716064) (lf 17047716064))) (node (node (lf 12013838499) (lf 9371927868729675431980) (lf 12013838499) (lf 12013838499)) (node (lf 11953940559313576148996) (lf 1022431474555158548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8781695141208057757862) (lf 8191183113528157863958) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506491))) (node (node (node (lf 106501) (lf 3375485) (lf 106501) (lf 106501)) (node (lf 103915460059301) (lf 963870383869182006) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523106831) (lf 1044959921408114758) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 855787294031331388) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 981896878013235276) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 8855473095452583051340) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709622509721) (lf 7969669057857863204878) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783959) (lf 7010609525898806263864) (lf 17114783959) (lf 17114783959))) (node (node (lf 6107389979) (lf 11543150636) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 16107110512) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585320401457348696) (lf 936836693356052500) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326217) (lf 972891874896052304) (lf 3326217) (lf 3326217))) (node (node (lf 1026915284114751620) (lf 1144014369366392884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118210990497987) (lf 1022425977399590938) (lf 118210990497987) (lf 118210990497987)) (node (lf 1080992019110461608) (lf 8560262110191096102934) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3227975))) (node (node (node (lf 1630343) (lf 94567060111404) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 12482887738) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178579145) (lf 8191029985643268849676) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506789224625) (lf 936857584882286662) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 1135024762163740750) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825607806998102042) (lf 936836692953399310) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072827) (lf 8191246182614638837816) (lf 2072827) (lf 2072827))) (node (node (lf 12684845197) (lf 7896044227642150830124) (lf 12684845197) (lf 12684845197)) (node (lf 1040447) (lf 1135026961187274842) (lf 1040447) (lf 1040447)) (node (lf 811043) (lf 8191246162823429537812) (lf 811043) (lf 811043)) (lf 3277079)) (node (node (lf 2751782949) (lf 1080976068271767604) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 16845635676) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 7010591495007622332442) (lf 1941731) (lf 1941731)) (lf 3342681))) (node (node (node (lf 1384601) (lf 112159112134708) (lf 1384601) (lf 1384601)) (node (lf 855780697633505422) (lf 8412679170193105797178) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14430134419) (lf 7674638245168773726220) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 8191147092427720228900) (lf 2007219) (lf 2007219))) (node (node (lf 1243022086067363844) (lf 17046741118) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 3825655833) (lf 1144040757645852750) (lf 3825655833) (lf 3825655833)) (node (lf 53332690034767) (lf 828740402936217614) (lf 53332690034767) (lf 53332690034767)) (node (lf 14093884496544902529086) (lf 7969885255928744820796) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375858203) (lf 94566053691436) (lf 6375858203) (lf 6375858203)) (node (lf 175926021652528) (lf 1022420479036063758) (lf 175926021652528) (lf 175926021652528)) (node (lf 8707908163813707907236) (lf 936836693490270230) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211569)) (node (node (lf 15637749925) (lf 15435874356) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 1022424879364341808) (lf 6107553867) (lf 6107553867)) (node (lf 7584194637) (lf 8191291202118238208026) (lf 7584194637) (lf 7584194637)) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 837769594302578742) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 1022424880303865918) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523751535) (lf 96767761416240) (lf 8523751535) (lf 8523751535))) (node (node (lf 11610988683) (lf 1080963975053443126) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 126457528238156) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 999876089399181324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 8191327237512327004198) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 1035953267681312868) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559963) (lf 15033368672) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862875) (lf 8560289127390813863950) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227907) (lf 8560226106682844512324) (lf 3227907) (lf 3227907))) (node (node (lf 55528894275619) (lf 9371972904725949218860) (lf 55528894275619) (lf 55528894275619)) (node (lf 918844288368394372) (lf 1022420479572934678) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243941) (lf 846759199492243478) (lf 62129454243941) (lf 62129454243941)) (lf 3408193))) (node (node (node (lf 1155205) (lf 3473789) (lf 1155205) (lf 1155205)) (node (lf 97318390243469) (lf 8855473083357955145782) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 1044959922079203408) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488242360368) (lf 999902482107449404) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805715087) (lf 1105998) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 14362001486) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311374549144) (lf 6789095451536813932558) (lf 119311374549144) (lf 119311374549144)) (node (lf 16577650871) (lf 8191201146618365050936) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 1035922479140732972) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810925) (lf 17046683768) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025179297) (lf 1044923084413141012) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326221) (lf 8560289163674697580624) (lf 3326221) (lf 3326221))) (node (node (lf 10847144904496058220550) (lf 963872580610506804) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466154191170060422) (lf 1044959918455324698) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992018976014504) (lf 828750302701617178) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3408207))) (node (node (node (lf 79791760605869320014184452) (lf 11543814188) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819243175) (lf 1080966172667134010) (lf 12819243175) (lf 12819243175)) (node (lf 132506252353681) (lf 828750301762093068) (lf 132506252353681) (lf 132506252353681)) (node (lf 958547) (lf 1044943975939375174) (lf 958547) (lf 958547))) (node (node (lf 12013707411) (lf 15033491552) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 119854821228622) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126021967331868874) (lf 1044923084010487822) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2072701) (lf 8560226100085774745656) (lf 2072701) (lf 2072701))) (node (node (lf 12684796045) (lf 9297996777246626889772) (lf 12684796045) (lf 12684796045)) (node (lf 12819325111) (lf 8855473106447699329120) (lf 12819325111) (lf 12819325111)) (node (lf 1859747) (lf 6789095455934860443670) (lf 1859747) (lf 1859747)) (lf 3178789)) (node (node (lf 3288670245) (lf 117653516173364) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 1022413883442593828) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 8560117997202043240474) (lf 1958115) (lf 1958115)) (lf 3490139))) (node (node (node (lf 1006739467) (lf 117656804573236) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176731336846) (lf 8855446063959214129210) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 48934106587159) (lf 7010591487311040937996) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056419) (lf 7674674287159932289060) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546404981246148614) (lf 1008923973335646294) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94300641405253634983526424) (lf 125358687682646) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825498701911) (lf 846754801445732366) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114783967) (lf 8191291220809935880252) (lf 17114783967) (lf 17114783967))) (node (node (lf 6375858191) (lf 125355869110316) (lf 6375858191) (lf 6375858191)) (node (lf 5570601027) (lf 1022431474152505358) (lf 5570601027) (lf 5570601027)) (node (lf 65428391796839) (lf 1044923084547358742) (lf 65428391796839) (lf 65428391796839)) (lf 3424565)) (node (node (lf 1400875) (lf 17046683700) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 1022420481854636088) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 792723705108496420) (lf 7315693613) (lf 7315693613)) (lf 3359079)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 100063611830326) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 1022435875822960708) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 855785095008075832) (lf 8523735119) (lf 8523735119))) (node (node (lf 7527046280383705464964) (lf 12483354682) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 139651667968076) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 5682272792713718054926) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 7010609521500759752752) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805780629) (lf 126452897874022) (lf 10805780629) (lf 10805780629)) (node (lf 9224218816401005428890) (lf 131956697071716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139653010940122) (lf 7010456383720266088468) (lf 139653010940122) (lf 139653010940122)) (node (lf 3514795) (lf 936857580318883910) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 9372080991117006307372) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878649892996) (lf 124804636835862) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642343) (lf 855766398747000854) (lf 66528037642343) (lf 66528037642343)) (lf 3547567))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 9372080996614564446262) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434573) (lf 127558583386204) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194289) (lf 104464342810686) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456909) (lf 125353386082382) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593222676) (lf 15435874382) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52233044189267) (lf 8191048001141289992206) (lf 52233044189267) (lf 52233044189267)) (node (lf 13872496543863466033208) (lf 855785090444673080) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 120409073868947) (lf 1144008871808237612) (lf 120409073868947) (lf 120409073868947)) (node (lf 16980091053) (lf 9371927891819419615318) (lf 16980091053) (lf 16980091053)) (node (lf 15101272273) (lf 7674674278363839266836) (lf 15101272273) (lf 15101272273)) (lf 3178773)) (node (node (lf 100616656707747) (lf 102262634922036) (lf 100616656707747) (lf 100616656707747)) (node (lf 4899528773) (lf 124806919094328) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 936836693758705690) (lf 893003) (lf 893003)) (lf 3211601))) (node (node (node (lf 1646727) (lf 1035922481355735084) (lf 1646727) (lf 1646727)) (node (lf 16040583345) (lf 123157785346106) (lf 16040583345) (lf 16040583345)) (node (lf 1080987069898653840) (lf 999887087602483212) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974899) (lf 1044949473497514064) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 15436144742) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1080987063388209230) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 7674593210272011567118) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675216444) (lf 7231979464182001549372) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 103364831690892) (lf 8265060173910305767468) (lf 103364831690892) (lf 103364831690892)) (node (lf 139650796044470) (lf 124805308317708) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076773038304280644) (lf 693636812161368086) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326245)) (node (node (lf 7046832169) (lf 126450682937396) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 1022431475628900388) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 7305766421785276301338) (lf 1859755) (lf 1859755)) (lf 3318163))) (node (node (node (lf 10403029131) (lf 131950321729588) (lf 10403029131) (lf 10403029131)) (node (lf 7583703085) (lf 9372026955618059157562) (lf 7583703085) (lf 7583703085)) (node (lf 65427317907527) (lf 7969822179145682452492) (lf 65427317907527) (lf 65427317907527)) (node (lf 1859763) (lf 7674692301558441803812) (lf 1859763) (lf 1859763))) (node (node (lf 819738705199775878) (lf 117656804851798) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717040758936) (lf 138552827412566) (lf 101717040758936) (lf 101717040758936)) (node (lf 8523620447) (lf 7305793436785970806798) (lf 8523620447) (lf 8523620447)) (node (lf 17114587327) (lf 999902477678247996) (lf 17114587327) (lf 17114587327))) (node (node (lf 123156108083344) (lf 138550008840236) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161584323) (lf 1044959917650018318) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 6789194535126662774806) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424567)) (node (node (lf 1417387) (lf 119854821228596) (lf 1417387) (lf 1417387)) (node (lf 44535388921869) (lf 1022431476971077688) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177957) (lf 90170691649572) (lf 16175177957) (lf 16175177957)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p28668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x424e14c82eb059142461e69079a0f2015a847c25504ba0c82846c05720f20252845c62504120d5c13c50898c421632843cf7d0f29421619c824ea107203c3fa472990361ca402b5065a0ca015a840c7f3104620d283fc11b00e91d2e415874aa0db049483648179066205c332472b8e56015a83ec7c70e8320b43a0507b879212aa83cc7310e4d41de27184e5152541d65868b1909c22a72839c45700e941c616588430eff208c3bf505f8d22206641188190cc91dd641987748e7320ac39c4b3da0e2417c59e50718a06143456c506f8f7e1cc64168730a0db030c03a506b818a01d2834c09b0499419e2718b049593140c2838ac88e571cac07588050e893f1e02b8fc70f95419683287288f931f24832c81b0f81418e7a48368a0c304a403a505f8a0e2b3a82ec1f9065e0c3282dc28b20b3189413a5057861a1e44267505588d60e0c1d94fd58da6136c26c85d91fa9414e81b84dd0bce11cc238820520a30804016504f818a05fc03884609eab0ce47aa504d829238fa3cfc2a7054a3fea3c8c7910f3e1f627bdc6cd06a21fa23e8cf7b0fa1412e0fc81fb03354126061817e8f8b208c3e247bb8fd61eea823c79f0f211ff640787fc907b20f43c386ef8d921bbc32f8308a08b0d1c77150439efa20ba820c63304f609c27eac6730e013e2636683451fa91f863668347025e1f8418585c91f1140fe366812f09e6132a81ec07305291f861a38f4a8e471f4439187e10a6140ee41987e29fb3152c7ec50398d42186c37650378bba19f426e5035874a15fa819c0b9014940c62d7902f83e20c0a7ffc6d51e860c7c7a282a5054e3ffa816cfc700ad3d0e36a85e5041a083c7a1502b8b0e16ca814c7230ed1200e30b86ec8b97200c2e550278c4a09c2812c6c70d461bc27fec6d50d020a941538ffd09bd408636a902109b1408e36a813d09b613642f290218d020c8238ec71d1061407e21f8634a03b1144213501b8e4620bc36e50198412179a80bcffb0bcd405636a820906b618ac38086750641404e36a820906b618ac18d86750e0140461048339201f184404e824ca01b20fc3e846f38d921bca805c61f0de5402641888330f2d1fa635286f08e3f1c7c3f444b581b6041a258c4b100e212d2803c6d506b61c0224dc1bd04f1125624d8673092940167ed90038d921a8430d86ee8b07152c2c147ff8e461ffc2e54f518aa219bc14f8f511f1e07a42b647d78e3e1f5a22fc50707de187c36486550cae1bb422f84c6a00320cc3e94fff87f23ff209fc08d027e3ff61fb802c9ff70fd41f8802c88bf117c3e94385811a0e14071802c9ff30cec30782489fef09fc3194ff58ff6210a7f9c5550aae00b27f8c6a30a1a1bb23d9c80f0f653fbe418883310113fb67a388069fd7185c7f4c6c90ddd3f9e13f86349fcb18242f34fe38aa21a4c303856c9fc3082413a4fdf8aa2182c7d24fdd813a092a7edcfcb10791fee41187fa85fb0bf42e54fd9874a160a7ebc09d049d3f5614e83089fa7047407f46ed8d921bb27e8c12906053f3e235849c9f9b1f447e5c83f105d3f2606980f09f8f20143954fc585461a0c06f82e09f870dec1da4fc18076078c0c581ac9f7f0b4417c4fbd88d6136206bc0d901ae1a0a7ddc0ff0d6e040279fc6b51e7d3ede1ea845c9ca33edc72883c11cb13ee67dc8e0d03c2386a7dcc1dd03be38b27dbc3c3079a393a7dac039024201d22c4c5530b12179a7d9c18b03553eae0278faa9f633e942f386d302853ebe0f281e304913ea67d48e4d078e397a722ce4507820efc7234e459c9e0f1c7224fad9f5a395c1df8e4c9f5b0f141e58e449f570e041d94fa9879e0f2c7234fa787a60f542104fa58daa080c2f34f9783fe3e5a000c00d00020e2a6facdf51c16073c7014df583aa076c6fa4fa3809a079c03a4fa18c560d7a7cfc14b029e34a27cec1ff0c223e6e1f985e69f330f542304f978c5209ca7cac04f07b201d27c9c64d060201c42da4759905a1d627c7c1e31f1d3e46092817e9f1f01340c581ca9f1b3e346e6814718e93e360aa814918a1113622680749f171b1c3c3878f0e461c7c41787d70992132c32b85bf0dc53e2633184cc9f0f1b2435283550de93e161f180749f0720bc3918787102a0c242e386649f0316ec2e0866506122064411878a9eff01a42594f7d907e1e1a7bdc83f0fc1117e38e884088b31164036845e9e833d0426f4f79887a14c27afc5490d2217dc7af4f7785d60daa2b5c5510ad53dd635b86829ee71b4c1f984dc9ee31b2430f83ef0dda19742634f6f8d9e18341f986e90cda13727b6c8490f3b0db4390c7210f390c4609783109ed73d1c3f04f6981ea05e27b3c68f0bf60cdc36e4f618d923d9a3c4c6c91ec21c8c4178f5b0f121c744208f678de21bcc32a85b90db93d6e18586591eb53d964208f6390661e227b0c6c90f0e20f4185865f0de13d7e0cc85629ebb0bcc1b54f5b861a170436e4f5987be16d27abc6c90fa21f4c391871d105e210436d85b90dd93d56101831c9003172c42082fd9066200217dc2fd00de0bea7a9c6870bf21b727a8c29f054a072a7a7c4a10d3a3d3634582f30d7d3d2e365812f06193d263ca8f47907e20f27a2c4dd0d020c7a7a1c4dd1e8311c4239802c9e7f154c31481c90b253cf635887009e7713d41f583a5086916be034806f052916b62d680730b5d) (ReplayFast.packedGroup 6 0x1b40bf51358b92133a899c125060144c623e8f2a904f1c7c413512f80d2118a896c513069e402a873c33921cd44ae2a2853f1cc5090612085e6a253046407f51278c561c02892c13d1ffd448e1f9910ea24304f47b9511f8c1e447619f86e8861b0c9c0fc830ca2371ec43c55119862e0d7a88bc34721fd4456104831ea0cb419422451138be61a3436d511187e6135a1bfc37f072d443e308809d084d44362fd83350db93d5e7ab84c70b7e170c36d8fdb0dd9442e1a786f0a21316e437651078b2a0e842c551059fb61b72881c18f035144061bd83b2a1ff1b74821830aa1fb0f942c550fb81b63eea87cd001098d43de1c587a300ad43d619e835e8f9f1f3c40e43958c120e542b550f3902e210286ac60721a943c638e881ea1df046c07f50ed825212ea875c1f50b6143a634485990d79439e101831e842b085417e50e583e20be2871c7270eba06d2870c27504ee081c0e550df83aa1ca286ec2090635436e26590d99f9a1b8a86bc0f70e961c6286ac6930ad5434e0429032a1a30214052508f89c240d2846c4e720db17e436d481b887a206a82ec68720af17e4272904b1f9a1b6a829c1f300e9412e23284e5206b0fb42634fd783e616c27dfc3ef098d3e7e06d80fe9f270fb42654f818a2a3dc623584d68cd317cc37142298aa215ac2b7866903d6179c11481a89eb7166435d4f51805e42327a2c6d320a53d0636690569e7707b417f483f8da63d022dec5bd1f0120ce3638f5a905b1a9c81a482b83e23e4a411c6d51e8920862838f7086231b34188481b8c3a3cea40ac6d5211d203e0f8906c901b00cc82548058d9a41723fbc04d1ea11fce08d8fbe8fe318447eb449b840e126a3f4c6c90fd11fae1e480008fbf051c7cf430d8d9a0c322afc5490abd15fe2a5857e833b00cc0ce419f8066067a0cdc03303350e3601a838c871700d41c5438f806a0e3a048c02f0121024e0178092812b00bc04a40f7808603da076c03101d9028e02080a2836f01140db41b5808a06d20ddc045037503be01880ee872300d41c841a1806606820dcc045037103ae01880ea8753011c1d443ab808e0eaa1d3c047074d0eb602383ac8de31b2437845818a9616023eec8330fe1199641f866486f320fc1bc472d907e1cb23e7c83f0fed1dee41f877a8027201400947a7900a1e9a3adc8050eb51cd640287348e2f206c38b47a590361e923a1c81b0e851ebe40d87ae8f6b1fac3da47518fd61d422e5c80f0b95062640781888f87203c40647b1904620823bbc8230eed1eae41187f28f271e4c3ee47a38f261eaa3d0c7930f9d1dc63c987c28ecb1e4c3d847618fbe1dc23aec7df0ec91d563ef875c8ea720b43d1471590561c52397c82b0ec1199640a866486f31e841bc41898eaa0622396c7530311015e39780568e4f1cb402b47258e4e015a38cc72500ad004e38c80128e371c6c00947178e2e004a3e9c50b06a604bc18586630d920c342e4865f0b8a1bd442088330fa6133a805c6c920150c26366830886171b34185430f8d9a0c3a36dc6c70db51b8e36386e28dc31b1c3704f538d8e3d4a37ac6c90de9132e36584ca899f1b2c26744c78d96131a264c6cb0991133636584cc8ac315242b045638a92158a861c04f2185430602490c09fa7012c7e95033809240ca844c5532111429630190a4a0ab013c82a4f558daa3d5282dc1ff20b53eee0258fba9f9300e47e44fc3809e3f0a7fcc2031ff112d602584b49fe3187c7f84fbd8da63ef27d9c1e31f65072e02681ca876f013c1db43bb809e0eea1dac04f07690ece02783b28773013c1dc47018da21c0279ec6d11e7906ae01d81aa89b71b4c26d44d98da61362190c6d50641137e36984de89af1b4c26b44dd8da613720c9c5570325164e2a985928203012c08041038096040a083c04b020d04160258104814b0124052409f806e027a078c03901e103fe02580fe8adb15442b645718aa215c22c8c5530b21163e2a9858e8b1b154c2c6458b8aa6162a0d4c03b035106c601d81b0835b00ec0d641af807606ba1ccc03d07310e5e01e8396873b00f41ce439b807a0e6a1cfc03d073d0c6e36a831a863b1b5418e431f8daa0c7a7b3c6c71ecd15be2a8856e8ae715442b946e98d9e1ba2862c049218942c601d90b0a12f181484b50378da640da38ac7150025433e04485e681d3015c07487410e4d43361db855507061a0a865c46d08de00b2864c02900420fea863c16302ba01fc04f50c581764302861c3810769430604480a4a17f08241ab8274a17b01240268272a177144c2888acea17317dc0cc8222a16f013c24a443787d610f421b50b584060ce40a3824ca167380469a82b11c5542c602e801d035938e671c8cc9085e38ea857c04b009a0b9a856cccb1ada05946de503b9b8635cc0b28cd2a0371b1c80d50299e8e1fba418d03b106120f6363883c8f0f40a43c350ab8d1a17cc36ec6c70db942a619a832910a5429e2728be08edb203c3b650a5806e00f4228842aa1471dfc41a50a1807200ec5c48bdb05622fda7a4cf4906d51b7e36386de9f9708ac2f3483d8dba3f2c41e4edf9dbe3baa3dcc80f0f713b7e2ae8edea00b0d3c802509f8a061bb280dd01b0f0d401636390050db9427614d82b6a1370adc3fac7f5101e1de284cc1f9064e3e2284bc03700760a2c84ac1ff04951dae3f988230ed5)) (q (ReplayFast.packedGroup 6 0x2e2a5b6c04500822db2971c62f0ec14b86038807306054b7e619862f17e548e62f59238a5bb10b423c8ab6a5b715442a98b2f25b32c842cb8b28a5af2a6c54b8599152926ae17889aa96af15442a981f50b6601c41814b558aa2155c9614b5396aa2d4c2d08b5696ab16642cf8b54a5ab3df43b94ba7974e2e941588b80a5a715745e24af78aa2154c57c859915ed4b46338867d0aa615541da8498a59f1bfc38852c7979a4b1c5e552cd8aa2155c0f781aca59715442aa839aa5933d8c18452c78a5a2f22962cfc104e14b0e0f681aca5831a442ae82b6a57f2efc5dc82b117054af63158f3ca5770f8c32792b9818e118295bc33f256b1a4c37452b3827604dc01652b1868a4264843836ca55f185c34c8fe8a0570f648154fc79f8e1292956c5cd0baa09d2955c60b0ad54aa608e8489020540ae0f4902aa54f0dec1cd47a78f4e1f2a952c3d7096d4a8e0f381ca9f93045c7e452a1831606a294fc1ad1f8207bc2c6529d854a083418d529b8ae607bc2b552998c22093a2afc6890abd4a5e32486410bcd4a561f984da9ffb1a047fe483f8bca0834107883ea52704b4948c465099d4a3e1a687e905e245368a68842a51b0d6479e528b81ea36c2944c6a51fd148fe91f881c9eaf1a8c2328f56a1b3133c3eb88471fe1412e82584e521b14a1e88286ec9eaf138c7ab482d8a9620b2942c171198d4a0e08c810089a31a042688f4306414a0636d8fcd1f7d49fe8868fef1fed49f622085ed09c61b6c41c871f0a6149ee28d8700a4f30f541dc52778236041293ac8370f8618c27fec4df07f23ff2939c46b0925427e351909ea4e31c7436e526f87d610d235dc5a10d7549b628a8fbca48b17dc1798199248949ae1a68fe8a4d3165c30a8ff6a4cf1454888452f89e614ba932cfe924c7171418452618d7a497e3d8880a844709fc111509d85e6427292ec6b30b15496e14f831a9fef17c47fb525985e60a6c40b881f0d79495e30b83490cb549561d28ff10a1a21143dc8434a4a70bc41a2909924a3421c1b4524f8f6a2042926c27f06d1492e0fc8308a473185c34c85a124723fa27b4c3551ed148ee13d923aa483490442247dd8fba2022924d1c91085491e2d092458ac2491435e455f8b42157a922c7dd103d45ae841916aa48703140bf52418f8618ca91fcf470dd948f6347832d0db948ee0ca8248a4733fb4318523792ea25cc271897ea46b0ac40cd523381be03743415231840e0714215c62904e1108e21585d3084548be152820d063d483e1df837501d6483c1c5522d8afa06da915c60b0ad948a60028092a44f1d943b352258e5e06d2911c5d50bca109a3f5c7eb0125488631387008ec31c9c3b08284a3f747ec3ab47a387161e8c39b521f80e646aa259c07300de12ca90ec2e508c54836093817ea26f049c89b920ca43717342ec8426a43316bc0bf521792fa12844b852158c22457a909c07102fd48460868f50a41f1e8c3a4520d824e12e2905cf7d24131e541b5520780e601ac2305205878a1ca2901c5ed0d1e0ccc36e52018d6a18a40e4858ca3ff174c2f2824885cb105420e85e685bb0b9433a82dca3fb044c066847d01ed47ee39781b6a39f02d48e751f981c21a0a8fbc0cd01d547d60c781ac85ab15940d642cd85aa0b3434151f38b0e16d28c7d18f01d547c62b3839aa3d747ac2f351ef819e03aa8f6c74101d547ae04380a4a3d3479407751e78e5e1d5a8f2c7550e8d1cee398873aa3c7182c2f382310ad9478603b80a2a3bf01f405a80a48ddf3d1c7be86eea3bb1e5c3ca8f631e8e1bba8edc67f0ce20b8a32dc6cd0cb6172c3c688450ddd196e32d866123b33fa48ebcf65061147560f581aca3a707b40d551d185320bac15b495781863e4249ec6d5233e1b54367895713820c9c49e49578daa1b3c198832512ad473e03e809ea39b2c4c2718b06a39711ac24b51c98f621af28e3c6910d1227ca8e2c4651619470e2dc8fe8a383199440e51bfa102157a8dec65f061146ee0558e12a373048418151b7815a330a8dac1d1037146ce1688104a36301ac0348302a35f2cdc34589f6a35b19d43408496a35701c418051a98d42400c87491a78f62210a8d2c1830335468e11b81aaa3430e6c210519f866a0ca4199892aa33b00f401b84249ed71bcc7b58530a33719bc18f518b853e462a8ccc1190209465e0b28cc8a32b1ddc15c51878696461a8c9c29f05c1464634386dea31f1cd43a2518d85360c94185518b86ae45f28c4c6990de1461e07a86ab22f14616104831ca30707241735173869e45ca8c0c5f90dc145fe06d8100a2fb0824190517b8cba170c263517985d60a64165517784060ce418d51758dd6147a8b9c84710721bcc37885b90caa1b6a8b8c12f068e45b2524ca57087a29228b7c5db064145b61948832a2d706542b0516987ca16da8b3c1990d2215828b2c3550fd1458e0ff824ca2c307fc13a515f83fe179a8aec12f061d401e0cc82b693c318ac80349cf939e10f44f04f7786663dda8adc2f10d7d456636d8fdb0de1454634785fb22a1455e0978a649f0f187c7c350d98bf243628aac11701fd454e359858ca2a30cdc371514f8d1e1b7a8a6c7b10d7d452e13d9010a29301cc03784baa28f04b426551458d0e42328a1c5e5049945062328afaa27f0a74185513d823a041289dc5950ad944e609384bb226f) (ReplayFast.packedGroup 6 0x49f627e927ca513185c94440ef822203ba835c04b20d54bee19f9396a3e704448f95235839e4bea916c1d5245944ae0ec9234a1d313fc8b2454f8a7244aa2a6c69b21d10de62a683788313153c0c4472d8a9e1cb295bc609256d4ef605f93bca6db07bc9b653a783de4e9a16ac1ef05a94d3e08b934ea34b073c8d2455f8bd6157a989c5cf26254f6609080f0905b187441651e1815247828d1c1eb234546ee05691baa36f02cc8db51b3823646ca7c3c5131f0d4a9e1e992a6a7af0f7496552218d5a48829eac3d521853f0e1e98fc29f6700ec7d948018a96200480153cd81c602340a153c986b2496a9e3cffb0f3e04d418f50518bd2414458a85eb0be217b45888975256e2c628a5c2f10d794276345909ca0a341448a589eaa0a34f1c8288a5f162217d4549828b2021452e9e3905114be0ce410186d50bd2235c46a855122962c6c31185e70e062c642fc8a930fe21e7c0d390e7026a3fea8a5d3c720a2297c19c914b256a2c6295ec12d21cd452e2dc93c720a2297c101833927922c5c34c8fe910921c8417985f906662a4c8a58368a0a34f1c9ea833f163217e454985f3162227ac347829b064a4af427685e911ae235458b82f3279a2c6c36886231e8a2c0c097829b0b7e1704187878b0f1e1ddc3d887d70572133c32e846508d21af435f83d120f93d1604e855107e63d1421485e7026e04ec1c99050a7ab27ac9e385e927aa2c6c3818b190bf22a4c04e93d18516458a95ec9eb257a4f448c68f7d0f2a1e2c3bb829b064a4f1c2f493d516362c5c179868b056e06543818b190bf22a4c1b4809d04f642529eac29b064a4f3295ec343068a0d2451192bd16354f4e7be8308a7a304b49e8812f16054f469e39295152617e42fa8b1916224f3e19f92b4a79b0d248ec8699162d4f2e9ad858aa7930d0c1a6831b053e288a9e3c9750bf617dc58c8b110e062c5c58d8699256a0c8c19e89eb14be0a6c1a491d98b7217048ec53c58d6a164a9e1c3e5097541860f89060a78318a42c753bf8732009404f53bd83d608dc14a53bb83d606a29dcc3e30c9e07cc2db537d872e4df41cd53b78c1a1ba29b6c3df26d94ed6039806d046e468c011809ea767010c0878728a76307542ae818303394ebe00680a2a75b082c13590cea757013401681c701fd4ea605d90d0a74f159c0d653a5819e044c07553a38c0a194a004c0350f4a1ca4004838a81df0ac4077538581824e127c2c1f31f094e86046808b0bcd41ae08c906a8f4f1e9c1c5539f86660bcc85590f121d1494e1939252a73b439c7d2939b827204d47f953999fde18d259fc5550aa619f4338849315a30f541da427784ee2b442848b3e84ef143c2828ada84df09dc2ed826ea56b181c95a5397a2ee183c33786e8a72b2124379539389b613742358520a723344c23e8d089ed314447b4538f853e43729c6c0b721a14e2e235851b09ad3da68b28f6927131d444234f318bda48f2793cd131e6210bc79353458c42162a8fbc10b23ed0e9e9a2842d074d4e1e08d82d101fd4e1620d809ea3f315040bf40e381c647e29c1c40726ff01dc9bf538180de01ac0bf537f8152024a9bec6090ad908c611885e685f310b417c537b830606d29bcc3d700e94dde29e817ea6eb14ec0bf537387fa024a9b8c53509614dbe0ff8248a3db0084052425181760292123c2470baa0942253c4a723da1f1a9b6c5670b651e9e3d384a4a6d70f541d9536982520c029b3c3df07354d961ec83b6a6c702dc052536183524aac0d6535f82520f9425b535d87b20eca9adc37b07a60e5a9acc41b08b54d5e058840501254d560588407269701e404943a78f821efc3d7873126960be61e083a683cf079c17c535387ae0eca9a8c40307154d3e0698100a69b07bc7ca534b801a024a902c04724094d2600b801b00e94d1e00a801900e94d161e0842d088d4d0e2058092a68301a403684baa67f0df41cc533d808e0dd487b52a183ea16ca041c0810106179a8f8c3df23e1078e0f192a08e5700c4395533b823a45fa99cc3e10a7e118a99bc6870db91bbe1a481f90ddd41de352834d05d6418c7f45075a0ee41d458184e7152141de83b9074a66b095413085e6a667033c907533181821054041809ea3e7033c15880ec844f01bc03891f2844308842e08226a65f060c996c04521c54cae0158027073601c40785329805606b2993c0cf20fb044c075907d09494c9624680df02014c8e06d8fd29eff01b47bf5321839e060c0cf531f83ea07b42b6531d88c2116c98dc603085144061e991009f0b031c7c25319806a0f2481653178d2606b25d0c47d17414c560428ff2a627177c9894b87809601348ed4b85970a2f645fb82b3170d4c4e12792f104994c463178bc8a61f2e0c0898bcaa23b183c335911ca61b167c58e530b80be016c25d53098aa2154c47388db0b32237a48dc9172006246a983c25d16e14b6e2a8855326024b6c58e85512602167c58f530587c212ea980c55326024b6a981c59715614c062d08599164d4bfe0728ff2a5fb4ba461283c7186d4bee15991a4a5f319342d652f78e8a03aa97ac03b006e093a979c07901214bc62a8855723a94bbe09184baa5db02cc0558b7697130acc4f64b85a5da2e241568b84a5db0abc1588bdaa5d700d40198bdca5d30f3c1e58c1ca5cf469c8014af795ee2bf2972c031006a))) (q (q (ReplayFast.packedGroup 6 0xfcc9c554ff8da218ac7ce54fd89ae19cc3805009a0120daaa7dc5a50ca551f61f98f73206e11c6238847328fa179a8cec067007a00dc030931d233953e61459464a9ef0654349913aa9eb20a4a79c72106d54f960108069013d3c0675a93e51e0151b6179946ca9e30cf4a77c203279153b619e938ea9d707fc3f854e986b64372a73c6270b15457e307911d22bd53961ee839ea9c71f0c3f354e18f32535a2b9c6070ae5537e01e803b0ae553761a5836ea8db0cc4a3654db8d5e124aa6cc35b1d5d535e1a5836a93570bcc4d554d5887e3aea8adc69f22b5355e0b98d56a1db4b8487654d3811a43240a154d1a8720d2c37f8e1ea99f0d6c97d54cda64650e2a65c451224550060d39400a99307fc8b0942323be532209fd423038604faa64c18b0495531e22894c58c06530e1f98426a983169490054bf906a4432a5ec7430f8152ee08d902e9f070ce49c746c785e2114c1b4859504f6194a2dec3290d8e0d1414e86ab0b7a3e0c36e54b98a72443a330c5c70cc20c22a5bceff0a7a38d2a5ac0f303660b9aa59c0370072056aa58c5af22fd52be821910ca95b059468a54ab832a09ec0fb8248a953165490054a7809a013c2c954a58bca092aa0ac6152829528e178834506d552863f0882ea93f1abc28c89e0a93b0ccc757549b87da103aa4cca4b087e2962a4bd06f088d525619c9124a9270d2c757549183160b8aa47c6150b3e160634d8580a49b4434804924ca91b182c2b7548b853e0d648bb5489827a49b2a43c3651c7d52162cf869b0d7945be14f835922de4a32926c3352499520e21f89b2a9030d1c184471b8eba1c6aa3fc2a128011e463c8918ca8fb082c103802ca8f70e1c0478422a8f34a9c211511ba132446c2295477868e492a9f3c33f06be4f9a964c46b0d051f868068f7d0fc104ae07d84af0255498e1b492630f2e1704964529b80560e4c94d5475854600b2931c3690f361e5c3e18f6324c618caa39c61928cd4276192909ca8e30e6c211540b83920b7a63ed20128163cfa63ccc7d080631e2a37c07100de16daa36c5f1033251ae2d091e10ac2197c84d54698bd616843185467887e18c23eec7dd0c6151960ff900ea4a30c9c928924aa8c70c949f354178c2a167ca0b50418c2a16842f5854d283220940d987c32081518631386ad0b19517e06a80f0a8bb0f741cb545b9cd6335c0b98d76a56309fc958525384fe494aa2cd1df02bd0db613f836ca8af081c0e28192a8ab178407185e70416050aa29c03b006e091aa28c14301aa058aa27c62b06ba3cf2a26c1b30b190ffe1ff8634a8971ec422954498052050a640ced3080a32027cdc6031f35511e9ad856ea88b02fc04f4ccb999605cc6b654439ae205cc6685441998e35a40b98e36a87f036c9c3543d86fa0feaa1dccd31ae605cc73354399c56359c0b98cc4a86f02740b154359b6e38ac0b48d66a867346469a81731931312e62f8c4302e6312a80fc619203d50c60358069060150562cf86329aff05a46bf4a0da82a28341758a3aa82b0bc4a0a441f86b6461220bc417083e179a8bec35b22f9491e3e18634a3c317ac923473b8e7647823bdc77b103950be0b180bf218d4e3e1ab938e947b0df41cb4a0f8b2a06542b649af935e283c1758a3ca85b048c07843b1809e0ec4016542b80e612da87ec4b7254a43f2a14c1eb282549a62f5859724d21f748b35427823a0402215c1c90855460e35a91829d97389c1b28e149b173b646c584811d9526be17982f1135d3a861b28ea0a84b031c14a5021a042179426d542384e240cc13c54219fa61272a0fc5b50ad950760f18f58a8374a6c03983df035215b2a0cc69b0c2a167c2c087cf0d7908962f88224a82f3fdc92f8452a82b0bcc4d64f598ada3d642b9541381720a5294dc573253606a2a08c6990d462bf2812c34f0a224092944c34d2511503e1a7850b0de150361a7850b0de543e684f84650a0643e4420516b8b421a242f59241255e09ec422916b0491502e0fa83d90b6d50260e4929905ce0b7c014940782360402a02d40506920d14516540594d60d3450954038d4a3d1c7be8fe90b8a3e22a00c2070386064a82ad2011e7e0f6482a8fab09b94ffe34c86a514514ff62f9868d0ac14fee2d08452a3871a6434387970f2a1c747a391c30db94fe69f992b309b2136c23993f787f200b29fac1c703254fce23883f709ad452e1f9809d0c2210a2229c69f22951136229844ca7e317ac2d090830f86157c2018630a7df490434c836727d54fb6302820304914fae2d093e9a4924aba9f2d2e103ea16da920c6170bd64abc2d09240a5ab0c940cc924b25aa42723c3c3250bd64f943c3924aa0ef185c198827f20ed4f9e17583451d5d4f960cc81f904454f8e31492010392165482053e186521b744178f7d06921a947c485c522094f7e88293d3905e17149e953dd83fe18142f34f418a1604bc37986f10b8a170c32e8f40a5333cfc9ae9200a4cf11ac93351d58c224a648ea824ca1b70fb427290daa4c3498431953dba34e4aba882d1051fd141ce22a9072a79b142c584524b85360cac925530d8b424c329cbc2ed0d3e1af290ec0c12439200636488008bc317849e647a787921e9a1d3c0b1074d129e08984a6a67b0efc99e528f8d324a3a922c6912489478e2a891e2a19b013c86646ef864e1bba92ac61f24a9) (ReplayFast.packedGroup 6 0x139454d521380da484a76fcedf1cf556b6283900aa84319b43339421092556ae30b86f2ab531c7c7bc53e18d4a4f82ad3c6251f3545c641c9170a81719bc333940aab4b0d9c31955a38c064f9aad0d1c306d5567e24384b0ab3b0c9c3e952498d324924401559b8c5a1c3296cd30d25b15666232812f099d565e1eb83b69ef313f47bc50698c0a41a2acac34f1e924622ac9c0c305295646289900aab1f1144211558d85e61a2c35e558b88823f9a82bc50320ad1bb634c86ecab130d3c957526b8d4a49aaac3c6530c021c3aac2c3dd007a012405c9060941f1a2c3bb87b123a2283c8b5558382d23632ac0c2a7064155fe05f8294aafb180c32984510e1d55ee17894d6aaf314ac758554daa9a20d2889d3fd2102444aab3c0cd0e5515b62b695218d0e0d1417883291f121e5c1b54f8986523e22a57d4af2131172e1f685caaa133f8c0f1858ca9f71a1c8ad881f1f133d8c38e8f890b821b72a7bd0f1215515b62b682bb235d1f4e1a987d2833f073c0cf53f5867a54829f3c6d52a114cbea929298a537182494d4f9b8da63e6a7abc4f11ead498e2ff94faa33b42948ce45838d42160a8afc6cf22bd459e15093f48bef17dc8b34823867a04f418f866f2ace208a91dc033265d15b615d856d1671478603585b6a2370fb4270840e8adb0aec14e82f1068a478430089f7064a48ec4c0911b21324b542ca878b164a1ddc2b6523b857627dc19282c105f60c149f351e185760d14178869f053a53dc599833f0c1e07fc9e789f7164a0c942d091e12476498a84dc5f722ce066484d556b8c06189404e828b03fe092c211936d274553de15d8b3324a62602a73c32513ed1b063bb87b1056e53dc36048198516532222dc3e108b51f5635694e68b8f1f543ec8819208e171c18755558876109aa6fc0712aa915b62b682b6a8a7181ca6f4f45a8a61b4c7a2556980d2116aab3c5d30dd155962d086bb24be4702aaac06908b951a62f690fea38318642208630a03f15248e086ba9ef7029413947c78bde407a1a8c619088251a215dc35105764abc34f8fe90c3e1f1c7bd870915813dee15d8f7b06a21a7c7f4861f09fe2aea3e3c7c705760d4434f8fe90c3e2b12844c28b27450aee1a882f110823d8c84c82bb10921c84844892ea72f145423595550dd11f3658184a115e90aee15d860f2ace1f3434286e8a1130c941b54bf9864a0ada3e6c8430efe0d4414e869f05e20b240d987b105820bec15d860f2ace1bac3668305256a1ba433387cd0e120d7c5fc8eaf10320c94ab447cd88a61654375871121120bc49cb854d0f9a27ba9cbc9ed0f9b0c94ab242bb85761f1e194956a8577210c3bf83510d3e0a7415d957a85970dec1cc42bbaaf211d44fa88411ec6210c3d8877f0eee0d4434f829d05da1a2c925939705960b2435f83d103aa043c25287cd0f8e1d048fb819d057555ee17882cb01ea2bfaabcc6eb0a4a1c3aabbd4311f2155d622086349f3b1b4c2a986291f3949be21e926ea9f71884a7d495d89c6139c4ae55738bb210a28b5c68b272d3d068b589ec930f06ccaae89868d771a2435d4a8b8882110c54549c5888627120cec18303391f4e3e98f651e8155c617882caaadf07fc312828b04e155b63128272aad71a7c34393e0a3f7167c416419f830647ec0cf419d8eba1d540db854d033955a634f89f105e2456c22982cb059252142ca8477036627bcaae89e6aacf0c8cab2c35128060bc4904556381661c92ab0c12302b54f8614e835127c1557e0ff8272aabb1acc314858caab70354a16458f8c42163aaacc09907ea109aaabc6b3092d44168ec9104a4bb18a492e456d832a15b2aaac667092d162e31086b30b4a162aaa9c0dd020d554618490430dc5553e078806f0359403e2ec82729e8b403c7a2544d8c4e1ab4a26554d8eee0ada8cec6032339552e2f686daaa9307c47da5195a32a20d2aa3c3f3276e19b426b510787d618c48838434aa8b180434993caa17348cc0834f8f9f1e09c22bfc59f0afd200e34c88028ed71dac85c47f58fea0af2aa1c353249555062f28274aa7f028413c47ef9efa1fbaa9ec6250da6180ca3e553b8bb609322b5c5ff0ad554e6302824aaa6f070c16f53f7a7e64fdc26b52659e8e3df4932553582760fe426f55338386508a807c5db201d160e30d8582a7bf0a6c8ec93df247954c61ce83e6a83f05740b1807f0285506e0d4941b283d54a6a9489caaa5f04f48735475854251d2a95c60f0da607fc312828b22be42f4124824d2a563f048ef8272aa57447430786d30d26069c34182a32a5554b61a48788aa5717941fb83f925ea00b22b6c6930ad954a6502843f13b5549e35786828ed31bbc3b4551f8bfa547a53cc347069e29e2330cf630cc20bf2a8dd51b0e01549628d944eaa4711ac28d84deaa4304f418f85e509b9547e30f83eb0cb549461799250aa3b18ac93dc6af24f5546e3118712a79718842d293cb0ad554660f89132aa2f147c75b55158f6252129f0d1d927c13f9e2f88fe688e340dc23884dcaa271ad48445511827a462aa87c13d252954361f99392968f185c2f6910495c31e2c421926495a72b84289850b15a52b865a3850915c1542ea858a070662264aa85c333066a24d2a84c6252031541e2fd8335220954161ef92caa7bb18949ee446d892e125423683b4aa071b443159018aa03)) (q (ReplayFast.packedGroup 6 0x28b42b68b3696db22cc17d4b6183e250924e9c5df0cfe58923f7c5f70fde492a4cec3e5278601bca4d48b3ac5622ca4cbc3e5132d22ce2a888b3223a154c5928b37165a26044fb869b2489266e0fa95fe932f07cca4d498f8aa2155cb06490f96c6101c60e48b39672243c4598323131e0ba44e949198aa2154c4ce89971232266a459c8b3006e58ac60a833316af0ca419a85d70bba19fc2e789c311124e7449f49d38aa2154c4e9490f96ae263a459c8b3121d280eb0492ca93a72c945968b371233274c855490f931e58acae285df0b9e2d545ab961f06822dbc8cf8c1491675714338867f06ae462c85788b32736425c43448b38ce219fc1ab90af2316263cae285dd0aa204f49cd919d16aa221c4938919121e22cc0cc90a693a743c42a6498f96da303cb088b8716c200dc0a79617179a304c4c78a11127e280c04e84e513a5263eb15963316da303cb0895c5170e263c5b0814f182600dcb0b8ba7203a0ce4587812f14d540762a88553132e266c4cf899d1ef71a6c9cf4c138422462c1a04b61ac662db460785df0b9e092c4c0899598262ef24c7d6110bba177c2e7803902ae585c5e6824b16c2267c4ca898f09ca40744b14b61979a17742e78c1317ea2d84325842717e2101c54f4c13abbe2ee2607cb6d2c5657143268bd4981b0f94a4d4b6dab8a304c1458b6d06822f6e0a4918a96db57146098b6d0516095cb19962b0bbe496c5b7919f0c9a30525b7c551133e586c5084b6dac6619fcae28c130ce20b7cb158b872c460464824828d2056030c160828b2c264e3c7bd807520e658e41de8b6d182a2f6c5fb8be516de30341f2803303b2060c0da80ad181e1cbc08a8718a05705541ab962106813dee493888721524282609c5cf2c66177cb1a82492b8a19c433f870f2c62304c171902b293601ac7bd95cd2c1d3dee2eb85df250600847bd502b8a8a17742e7806d07b20f7cb07842125064d3c01080db013e0582609c70f0a7a177433e84d72b8a58c42e796330bbe58d412485512056583c9c78277182658e68cf8b38ac6b58cc2ef867f0b9e58d40aa814904960c841a0563780da01aca4d56358bbe173c0aa824b06ae0d02b0ecbf317c208645b3561b950a586cb0e5633ac56571497892cd0e1e2f54b18c5d70b9e15143294995932a263c2718bccac5f154c2aa8489076d58b61ed92caac57154459285532c532cb42cc8b36ac4f1c841b85625a7360c7ab11c6710cfe0b8412b91daa5a74b4c5dc56218bbe173cb0fc28b049558761958bdaac372d6c0cc899e813317742e78098ac2f155c2aa9616ac330a6c19682b6ac2b173c33581550dd157362a985552b995716b0a85510aa65712b0bd2b3206d585688e870cac2719c433f825d04b20b7ab08cbc1177e0d9c5de560f8ce219f429e8543092558360f581aaa5bf4b7c61f531197aa4c445de560b97c2157461056098bba15442e7855507b6581e213839ca62b036c98a4e83855e0ac4741560585320b22b01d3412c030f8423055ff87c6526aafec625217d47261f0907309753fd68e488348b0740e47fa8582abf737fc70b821918b957e62fd9336ab8b27dc5968981166649a459241c78056071c1da55a589e6132a7bac3290dc13caea3a8f7495bf199c3368ade9a2b3cd468a842f1e5554fe357846b15bd3d6e34d8f5a8ddb187c37654a78c4e1ab4a5353af80b6017c25b4e539ca610bc72d534d9cd615f472a50238d0e17b430b869920464d341b0836324c14d3681186870bda185c34c92af27d2569442250238bda1a1cae29336959700ec9a64a7f8d4a0d348494a5794ae408c53f948915952b7e025804f0939230e46288c300592b2e59984ff0a262b7a53fd023166614442898aca94af408c53f851314ad408e532835b14ca13b4811515581a645529bcc04f26f11d9630786e88e7b06cca9f43a9823645fa02bc0570e521d9439e93af0751200630d81f90bfa20028cdc60f0676080c8cd86e8abef139483655f5a2ce15942c655f38a2e4fe2570c77715c157c61ea83b6aaa30a6c3479550abdf196436e4fd98d4e3f6237ac6a10de9026604c8428a037406c187549b8aa615442d951d78bf21394a4d483d83f20cbc1a4883d2bde19648eb55ef9fd2195441e55ed8bda1b72af5c659061d57a62fa868d09ca1b8aaf3c5930b1a0e049ae55e583de06aaaf1c2a5041a0c82af0c3f12b45577e10c8b5e9fb318747ec513b8dce44ec31954d588b25352aeec34b1eed576e03f802ca5931b4c96455d98c5a1c429e9c3530a261bd28ecc6630cba195c19491058692476488293d30db9575e0138106abab33440b88d70aba703d46b855d186ba284aae7cab9152241d47bc515d865253ea264c12f22ba198c264527f8c3249fa7eec6111fb920161978805208642aa84cc3272132421ca6b54678c32519aae6c3d907694f4630293d0ab97180c22895c987e61082a25d44b1069571e2848b50a7b713f456d46bb8d324f6c35d52e7869a4b9c22955c58c2e1a6441b8835105e1f0c3d88f470c661af41b292aeab87297c15d8a22a8cf1684a3355c18a1656fe2888af4ab4b1f0cad255bd86522942addc53f0a863972adcc1c92add43e69f890f8ab6f1a64a0755b58d32200c8d386baa2171a6488555b389fe0d248dec6f30de217148de54b5a25a2b5a241d4b5090556c62718b16ab5f) (ReplayFast.packedGroup 6 0x2c3ac801117ce2f740618b6305ef0bdc604821f24690bde5b1800b0eb200445f382850e6205245d68c21121e4d2a061c155172e030c6044285983a15442ab80b3015a02c45f78b7116c62f140aa91a3172e30245ee80c3842248d2008c0c3183a004405980ad17de09645b840c3877a030a008c011181e0b4c5cc80cd02160b3c17b82c10062175c2ef902d21ae1d3c5b6871917ca308c13a8bc5016e4dda008cc0f059e305c1698b9900222fbc12c85a2802315440eb8fc117b9002e2eb85df0016303c16982cf0e322e6460b827502ce2f149c68bac80172f9c5fd8b9902161e140188045050a1c9405383a30022002c60e401181662fbca8c8bc48017002c5b18bfb050a2e645f387630f5a19dc1f083d507c6307c60d8c2508fa48b42be8011075519de01b8be717f62e640858785006201143a682850e4a039c338867d0cfe19dc2a9866b0ede307c96890cd183647f41638c170f062fbc0558bc516e2012403e814725fd1dbe09491f917890a162a98555077a030c4cd8c25078a09f61da8c1a80172f9c5fd8b9902161e14022803104fa002c0928bc484fb01b40538725018603145e240c38aa2154c602400b97ce2fec5cc810b0f0a0114018800b17de02bc39283bd0ede15442a9882b184605a45d68bc502fe0524604821b050a18b4875854525f9002e5fd8b990016030c5b8400b97f62e640058783182d002e5f38bfb1732042c3c283a3008a1d8c01882c7036a060c0b38bdd175a00ec13e93a900161c925fdcc0717f62fba603c5d70bbe09ec1398c07016e2f12603c11b0746177c2eb827b04e647b407f4c05a5424bf25fdc11b21ca0e8e5f3876305820e8c1688c05184a07545fd4c058bae177c2a8855325f209c25fdc1b503062fde5aa8bdc8f0b07440ea8bef0f0a30921d1c2c117ce01143b1874d006219c433f86770aa619ac5cc82e70216033407b84750f062fbc0e88b6d18462f94415806d014e43343928c1b074646d25f2c10b019a03dc23a86710cfe19dc2a9866b00e204a48668c1f23fa306a415cbc5105605fa5b6c4750aa6155423d8481183e565c60d482b8a6e14ec60f8c1d079a558a3c1d307018705cc5e28c23024a030c9bb471983e2154c2ab81cb04ae0b4c12c8c171732168e0b88b708b3701140ea872485ef01140218be705a62e6213ec1ed0aa609f44158c2484fb305497483c5018e4de460d400b81623072001c003021204545e28c1f0a864122001c27d00060bdc0e980450aa2155c2cd898f234608445b1802f0e4a1c64398872f036a002c048459b808a2f74975818321c5000e00182c1058a45545cc42f78aa2154c1de8b6d077a309497e8c15018e194429f84608007000c5e242efac5e306a001d2f105de0b145cc8b8b17ba0ac40c1811125ca074c0d980450186301400b801b019604640bf8be501da1cfc3a2872f0eb606dc609827d000640b47c2859b18490bbe5c5811125ca074c0d9804517ba060c15881b50ec61cbc3ac878318260bdc13e87850e32168c61240e9819a03a2001c0c304fa0bbc0014be58f0a309435c8a378a86307a3c2c5510aa64be2001cc1d03a6011417b87830f0a1cbc0da8003030640b45ee92fd078200ec0f58f9518350bbe06181d3008a0b141778c051732005c00d80cb01a62e2c97280ed0e8a40b41de905325f909f60e9805500a22fdc5ee818317ca2fbc13e8bc50e5e2d640da8b9905820b0c1788c050232305c06980db20922e2c5d68525020a11d48f987490f4212a460f825d0a822dc40568c1c84fb1d5c5fb8bdd04fa2dc405480ad16c6307451b8bfa980b0b04162912917312fee5e280a70a8a194490c4a37842208e48d282ad181109f65e2875704fa1e0c5fb8bdd00a2074c12e8c1705860d8417b8c090562054c5c5427d97ee2f741798a37234a2e6413e8bef178a029c2a8811917f62dc40568c1d2772309435c817f0a82307a5fdc1192092477c5b180b10a8a30725fbd2f117de2f960578367178a2d8c5ecc155181128de17481b301e6476c17882f317ba304c8d2821104fa2fbc51b8c1d01622d8c5cb80ad16e12e5e2ee85cf0842473a51bc5510aa64ee461285990b42194451b4b6d83e619342d84b5983a60b140da4b578b9e19ac3744a8583d257fa49fc5990b2e2cba459c6331fde57b2434c869069622cc5164869916621a451649278aa6155c0f281ca9233049c824486990d227da444cb9502ca2daa434c88910d22db42a88557127e24645ad8a85067206bc5f2899e923324645b688b3135e58ac6024919924e21a419c92cd0b2a1a3c1918b6d0aa20bac5ec891903324434a258b5892b300e42ab8555010a0354016493f860a249e1758b6d11660d7c5fd488996da22245fd8869116643d2444c8b3135d221e2a9855703d2072a434c869180e2db45fb8889124e221c85089d2910f2db45fb8889110e274a493c8b306bd2226025804d172d21a65b6855110d2006c02d90b1111203c45c24869924e44744348887127e0c9c4e989c290d30cc4192886913a62562493cb57124e284419289d315092d5e1998b5697cb0bac0cc8bd8972f2e5c1628be497d32fa4613502ba0562f1a5f4cc370afa2fa2815cbbb0afa2f5280ec3fd073930561e583d1183d304e5ee932117cd303e2a9855725452e9e2a9855507692d5e4438b56970f14fc25d4b6f94d6)))) (q (q (q (ReplayFast.packedGroup 6 0x15442a992f117be0ac44ef89dd0b32278a3a7cb8f0e9e095c5f48553157d1d3e61b80410142175c2e7865317e24bb40ef874f27ae30c4089874d0e562e7406593868e9f4f5c5ff8c370aa2154c61886b915d624fc572474d8216559a3a5c11902fd01ee2a8855300f51ce6b168bc880f7193c7eb407780ee2f3403b8003087601ec2d943dfa4264b2a03dc5dd0bbe19fc0a3961502aa054418f8c1117221d0488785510aae06bc39c8be080ef17741d0843b078202b402080030b9e01ec03b85b3028e05445c087412ab2443c1ef92ca8e730acc4d989e5065e24b21efc03d0aa2155c2aa805f00e60f7c1ee802d03562edc5d980cb174a044c0ed872a8b6717742a885cf0aaa581a03bcba30b6602b421d85dd0aa2173c2aa842716be0e6403b840701260f7439b8bcb0ee214b422345b3807a173c2ab85550cd616c40a78b950dd216cc46492b302e605c45e88bc30ce219f437f851f0a4614d424c45b38b622e540a58b83015a155c2aa85b325661ce427284e323ee52f422345b38aa2154c02f805d009a23042d9902a8e73053c5e088bb273656f203dc5dd0cfa04b426e807b0e72138c55c473980f614b429485250bba10ec2e78741084e2b1433e85dd025a137405096150e711d062a8855507391ce64448bcb17a2028e243851c80f715442aa901d078202b403d84470f7a1ce405147358aa24a9a38ccc35085e30b233bc11922fd16c602580db0b350e8e2188433184d0bbe1eb962e80072f1461082ef00062e2c2ee867d0bbe19fc2e78151028a054c26e8429175a30245ab831f0746243c2d8853d184613041948a448b632a8c0978a4c8747151417742f78ce219f4025804f09310bbe5e28c2100062e2c2ee867d028a1374007428592c225744af400f8bba173c335800e81ef473459540c5818a2c5a007c15102a610a400740c58aa2154c5a940118c9616b2007c6e920e9002e0248958800f154c2aa95f08007000c0058bfd03ba07645f792f117b9000e0088c1d00162ff40888003173203340078b63018a03b43a280070eb602cc1428bef17ce588c49340c580162ff42a8855705620abc5ee8c09047e06ba007c003173203340218011183a002c5fe8111006215442ab80b1000e03b41588bdd25e24b340d78bef184a4bf40074007819a010c60e800b17fa044401885530aaa1cfc3a2874b205a0ef497e83c118360edc23a80f705820b144438be68007004460e800b17fa0444018804b018a0bbc3a28003000e2dc402087250e620bdc5ee82b123e603b45d680cb0746166e2ab8555006e576a17bc011183a000c062800705ee2dc21d1cb6307464dfa17bc00b25e22fbc0208bfd022200c42a88557259a06bc612800f84224b8a003c011183a000c1778745018a012c0058bfd022200c42a8855705ee2fbc0038bdd00764c545d680cf01da0abc7e092cd035e30245f38c25042208fc2cd8b630e6209f2003c2ef0e8a0bdc5f78011183a000c062804b00162ff40888031056247cc0768bad000e003c98a8725006e1d645b1821903350bde025800b17fa04449788bdd056247cc0768bad01964c54031961301fd000e0058bfd016602b45f78b7100060bda177c011183a1d6c17780b3015a0a145f78b7105ef09645f342ef80223074062800b17fa044401885d70b9e40b402380450082306c5f38b7105de0f5c1ec8c1f184a096435c8bef0ca618bc59742ef8062004460e80c500162ff4088902d008e2e9c60d40c5877a0f341e082ef183d00465e2800b17fa0314008800317ce249cb118119018715140bf40118b622f740618bad019e002c5fe8111002203b43a2873517de0bdc5b1821904f90bde5f7800b17fa055417b45b181862eb4067800b17fa044400880ed0e8a1cd42a8855725e206bc5f7821104fa2d8c11f82f786ce302213ec079015e0242008c0c3175a002c5fe8011022200c42a885530aae155415882af17ba302497881ad259a06bc11f8bef00e630941088b63015e4bcc399920504f9030e0058bfd178a030c15781491811030e3a08b6301862f7433b8c092626087c49740c3978a1d042ef85510b9e155c97881af02920932008c5510aa607340f081dd184a2fbc32783e30b61002e5e2871917de030c008800b0e6205240a38c0916c6086c05782f68e83051c5e24719978a0494817467782922f1217bc09100ee4ea45b840c380161cc45d680c316c60bdc33b8bee85ef02bc17b92f28cef2f140088125175a002c3a090490a824e9460f40c3975a2f140618bef0cee2f64067800b0e8203b41598bf68cef049400880c1006e002c3ac81130216307c5cc83e11f4641ac5f381ed17ba055460482172469030e0088037019e002c3a081f1018603b4089810b183e2e641f0906a8187155c2a891a317ba0acc5ec401180222f1204ac407012900460618bef00161d640088be7050a1d0439885dd0b9e19dc5b18147175a58546108421206e4e9451b90748cef023c17b83a301290bde2a88557042208648e98bdc8187002c3ac801117ce0a1439880c316e219dc5b18077178a0244108898f05ee2f7233bc67702aa2f1233bc5570aa2468c5ee80c303e200445f3800b0eb21d042eb85df18120acc91a82110cee01fc5d680cf01da042c5cc87f304f119de2ee85cf084251122d1c2b301d9030e5aa80c317890e8e4878c208187) (ReplayFast.packedGroup 6 0x257c47247478d12005434c874692c31a2400a869900ca018c03080670ede20ac1a486f110861ec43a3c6bd0a9a16543a3495f8fe6236400a87c929da215c44e887312b30d2496a48638f92218a493c2e104ae0b8a488cf670dba0cbc436490f8332444a376c4fb0dd923be2a4905e91bb086c73744c9a07e172426448d58bf2436a468c16d02ca35d2466ccd502d2328245acdf905663872455c2f105e621aa444cdbb232e35aa443cdfd1cbe15747234571868e38e20cec2091045005e19392b0802b23bc2b8819d025a239444e8015289e223400b88d5111a22d4472806300c2019403382f10602221c47487030fe6238423088d90b6e11042d08ed6910f239436b8687295e1c4c84b8856802f0a74382870711d223843438345065251a200ac8b511ca018c0308037007a019c00a85170a36134c25d88d5119a4c742508423115610f47978c9308163c4a00ac017002a050a430c6af239506762b8819c8e8f480446e419d913a2394031801700ca06741ae86ff111a0c0407f82f10e8e1c14a9088e88e8f018c030817f2869067644e88e50c560194033819d111a20ac3a387030fe6238446c85b70d1216842f5920111ba1a6c30a904124c207fc13f88568e8f239444e819d111a20aca2783470e8d20ae17988728e8f2274474832900c601941818eaf0e8e1c4c84b83408e8f14f4a59419d91ca018c01c803b00ca0b0434f82f1053a0d141808e731a7a373c41588e9065253ec3438f89022652bc3be881f23de0b243a381cf033920ae472806500ce1c0c3f988e111b216dc2d08ec28ae323bc1ad882b111a23944308209063a0c84337829710e61a2c19182f1007600f47aa833d10ae23a488688350eee1ec415b8453033216542b888d890c320ac446806300ca018447282f106020d6c01c8017007621cc07f834b1ce634f41598eaf02924344a68478586761e12415d18b06b6018c030806511ca20ac8bf949f2a3a05fca7688d511a223a4181887309c60bcc714482b86b61ac414f806300ca0c0c170476b8bee0cac3b5476f8ede01d4276944f11de144c45a47f38d26514a3e4c33f0f0b07fc30792f48edf13b4a278785119613b4a2787850edd1ef602680490bca176413c47858f0a1eb6288851311711e16027804b09da1adc24e846b0f07142c28988ba8edf013c02584ed0a12143c48889030d6e3f3a3acc1f10c9a16dc97c8c7d23551d3e9bf842f292d0b2e1e982ca8e8344ac8f291f28e731ce478a842f1e211ce621984311e1d1cd65f980ab16f51c962ae8b888e3317742e784288b67154c2aa8ad080f70f8c03d459d83be07840ed859d17d900462a885530021168e2a88557039a075c0d68be08b3b2d545eb459ba0fa4c9c065859b176d14de1e684470f9212921efc47d1f8d028658985991621002e61d8ba1185d000e00180a10015034e2a280a38ca21c4a03bc07d010a0582005c00b00ee000c338867d07be15142a1853d16ee1cd45bc8b7d09264b745b9400b80ee000c2a8855516d64d9cb168bd50a6e2ee40ed803317920f3c05193d71796002c5de93110166034c9d9859c81a702cc3e08bcd27ae2f2c2a885550a5a4074225400b9792002c0588b5f00fa40ca005c537177209645dd818301464f5c5e5800b17aa2f241e781db0066012401e85570aaa168c5af807d005a034c5ca810f265a0b041628bbf024243922d1cbbb008a2e8c5ea8bc9079e2ee40ed80330aa2155403c85a30e4a1cc49b9839c8b474f5c5e5810f0b3b3f245ca40a397aa2f241e78b8301462d7c058859d0b4604440898bbf2b0a2f2a2d1c537177209645dd8183008a2f540ed8033007a15442aa87250e62168c5d1901d2695168e12c8bbb00924c545ca932d058e09745e1459d9792028c5af80b117062f541e785371772076c0198049007a175c2ef85cf2622194c4ca824b10c2167498a8b95021615442aa901d1ea116764308b5f17062e8c97987330b3a1ca2051cb8301461676089859c814701242aa8557007a01f401680cb17062f245ea85371772076c2a885b301662ef412c8bbb030609742d1871901da1cfc397922d01451c66a5d92be8b472f0c5dc82591776060c0658b830cfa19fc5ca80e5058e053c9128bc10e7e168a2d9c5550aa20e745ea85371772076c0198bc9079e16cc81687cb0e521f041fe93d7179a0f3c2a88553179614b4225930d095516ce2a88047014516769eb8bca8a6f2f5429b8bbf03c258b45e483cf0aa2155c2aa93d71796045435c859d2346263c5af8211073a4a9c05883fd178e011c7a8459d8bae173c9888653165d14deb1685510aae07b40d585dd221e1d021d1c1f51f6902868ef8a0280ef000c2a980771f86028496583db07461c6429e83df000502862a98fc3178e10bc39c40778006154403b80a101474a9c5e340a1800658b400185510aaa4d9c3a780a10bba19f42ef867f0aa2154c39a8c2f171a16cc3a083fd028e02740aa961509ba2ebc605831f0a6e028c5768a63065e25aa29bcae712d20cbc52a40a380620f3c05680410b2e1674832810b02262e6c614816d185a14dc05140a18aa24a9c6134077800601dc39c962d01421d3e0a885b281435414b168c37078a0e842eb80a10bbe1d3c60c87590ede09e449382d302e22e723b7c0a10bae177c13a475998322ffc3ac836517e11d665ff8b8f186e)) (q (ReplayFast.packedGroup 6 0x4cd255fcf7f26712a8e33e86730cf219b485c491d846e06a229bc10f08fa10bc29b48198c0a2062488c5fb12390496092891094ab047c8244a53865a5542526c5eb28cd291634f9570946f1a3cb0c4a038bb2579a4f2c61f27a51b0634486c093bb0cd4afc448987ae12220e7c1cf26f5218628d8860932b1554af0496b8a3654fa40cc6251031236e01194c89187075c91d48838c123d1235ac6b52811219614d8bf8900b17fc9e547f38d1651b2111c5f104451edea438e168f131a249f747838d324fa2360c69927d5181e34493fa8bc30d34a01455f8bba1782049c0352679001620280090e66024c002800d0fe50206060944526620a540409296886f1c747b1829b247a1704184440986ba18ac8b041418d46441206fc2e705be037ca03413f802a05042ec813e8757200c814855e85ff0cf495a41bb91a6138c475418780b2006419f809e80cf23cc03381871159019e033878307e64e4c09e9123025a1b040dd42fd82e235ba0ddc8eb11b6216c303889e830f235c45b84fb0c3e019c364804f009a007c024805f07fa10f41f5839905fe1e2421b8d0f1a0a337c5ba8d010f6e1ee4290840906ea0efc17e884508ea061c7c390390756489c0dd4789887a012c3c489611add1e2621e82ff09ce0ff427d861f00b601640b8900b108a211c3dc871f24de14cc24f847d11d61e24402840b02fe391a3c4c05900321e2404f480580b601640bf8c5a8f13013c025911f119e1266333866d09310bfe02482fe8ddb317472d84051c911b063c1801f00be0fcc30691a08c0f0d4c402406791ae1e0c033860710e21a3c36088410e3a42347b388a922462152360c4ff009e459481c88c11e7e222a303c8d700ce1e0c27d860710ea1b0402d805913291b0623588ad1ee61b040968353065a1e22360cf73027a227a303c8d700ce0124273843d05ff343402d8059009e05fc72942c980b601644c7406780ce0b2495a89248593019c463892511ae0cf445288830d2613ec1a9900b10823d8c925911f10c9019e46b8783009e012c03388c910e24ad498582c9094222e423584990cea1adc44593f50576226a164c32309fe1a6417f888b059213fc026801b0032007400f80491e8e018c401889b2116230a17fc68b0c0e1a648b282ed05321b0442142c9903a3d32033c8d70dda210c3d8877f09f61a643c1805b009e012c02e896b110a1a2c4ee846b00ce126435b86b311320bfc490835505da45ac14c86bf059215f4764852d1d99277602d804f0092017c290890109721284793496b91ae13ec3c1805b00b225ac4cac521131f05fc4af496b8dda210c3d8805b009e012c02f846b0976126435b898f0b2a25ac43a498fa56a181c349801d003e017402f90d526fa0e5c0d4823f298525ae8b5888e8f07147c3c188f292d3369c2178da892c3016c02c817e8f07016c02c817f0f0622dc4afc04f0092397466a842f1ca925662968e5c923b07e419795eb0db9245616c86828e83060c3a04487890e44f2488d1b102fd23be05b8f90859b046c99282cd01fe0414248923291d300547e2901691cb0dd41df838e91c30dd49a848d980da01ac2da48ab802a3e1432785ae8acf488c90d84230496159c9d1489d8d0e2c2a44bc6870d1e27ca44ac5eb0d3a1284ab2488d8c321f0c3dc843f220d1fbe3d8877f0d3e0bb48b582c90b2a51323b9c35d2b711dae592829b06560c1459281990b2a1dac3b98f7d249650143cfd2012c511dae84e8b3686571a4419581f90ed6426c1b287ee8cf7005433d879f203122060fc8327290121fe193924b05e6482a439c29905da1d32437c3c9071521b6221843f14a521ae1ab8625041209c2431c247049a06340d64857802a113488748539c4a33142178e2290570054025907e891312249548029076d1fce01a8405078e43da3e4c1711ac91e1615883708edf0fb4270903e8e9b1a4480347398e723404681842d19fd1d1e2038ea480cf127c7a64065853223ba031cf7d1e8e56ca030c34d04fe418c944403d8c2e18ca01dc20906ae10aa01cc6171fed00de021874c802b00dc47286870072005401d888d10e63d9c19b819905da0a64aa6403b802a239401d88350f6220ac3a3403b806e00e42fd88e50d0e1b74191938f1221005601c8015006e2394343869900c601840328067221a20d441787b11e8e1e143b78803207200ec2ca882b0d7900ee01d803d2402247448a85ff0add1e1600a803711ca00e4343910d10761c8441a87b1066a1a643c287c905e20d341b547c9807600f444a88970bfe15bc2ca88ab0d791e1600a80370dae1bacacd403991ca00dc00a803b007a215c84b88e1204616542d0948d11b100de01b88e910c600dc47480390f0a215a01cc8e90fe600dc01c87c910a500e600a82bb12c2236201bc8e9002a257c4b488e5006e25644af896911ca019403180370606066401d803905e60cc47384039867a227201bc881002a018c0308039006e1a64344896b10de263c436938f10d622ac1a693eb10fe058c852817e931f005434c806300c200e401b806500ce0aec1a4886b0ede1bc44208f63061a04b40b0496b92d60cf4436496b802a0aec4b0c961111925a63f988d892bf23a44af87f3002a018c01b803b007a01949ff88e511b22234344887305fe0bb41a693eb11c2425c42b819918c639d42058e7892bf) (ReplayFast.packedGroup 6 0x11044e24dbda40e50926dcc51b02850e9e24083a69adb18b42a985ad2621358e6de8e4b02d235b2004c40b0011316e02280431ac50b5e6dc80b3015e316a154c025289106460c882d7055126ae4d58b169a57335c6bb81711c85326668c8d2b02e2326270dc027028534066808cce9c07039457347df829e052c3ef4d659aca18bc6bb4db59c2e18bc7344c2d985a338a651c0431945347668e84eb1c36391470182811b6a330c0b68e189c071cac01b80cf1aa930b67d48fb9185a380a2b9c5b50b5a07bc2b94c5d9c2631747124d7b808635ea681c4331d912456910862b289e4382444c889122a32d40b88d5499c7340c69744eb89d6338a3efc8b50fbd394e18c8b7d028531ce6b795bb02d236fa3c9c1d703ba37e2275c0b318e500363c984ea8013002472980350e521ccc2059343001a43da729c733245139269d0802c9a6f155c3414d25842e25da681cd250c5e34da616c43b185a18bc6814e2d9c1a18bc7164e47827200b2701cfa9006e35ba6bdc047008a35ea651c0450082328a0edce031c5a076c6fc4e0383b207847014e1b8086386a71cc04d03ca01d26fdc43b1f520f3c1e091011cad22d645a82af056237ea3efc7df1a4e0ab46914dcb816e1d2a6c0cdcb1b02059c75148a988861104454408b8116050a70dc0411941306e088810b1acd306660d8c189c1718aca2a4b5983062d626dccc550162384a6a5ccc301523152621cc431a950bf617e8cce988702c40568c429a97316c0548cce9a3b326469a816d1a39340e7098e1b1aca0f3c01b4d019ade05cc72e42fd85fa38ea05ac049016a01d2671d1bb236e338a67fccc31aca05cc70c463982f605f403a46378c7216e431b48b38bda1a1c4594cc189c620c2649d0ab0d1a46fa63ec20b219e09ca639c0ab199d31c62da94a700e931be1e08f2887a7013c1e9807498db1b4408086f9246531a610c897698c702ac0578c4287bf010c1ef4c5d86ce38c2081c0db0205022e0458272985b34dc01b8d76985313cc9ed476980f20dd43b44c258dfe1c3a242c48501fd308e16d80fe984338ac70c83671c6d307e02280411981307660e8c1f03be07447484c1f983a3a2c0ea8e9c983b074c0f081dd1d19306e0ea81e11c09306670581d31c590b96172809e891b12345514a8d965e110c2208a8c982f331c6dc81651ad12456444816b02ce3282242c4851229234660b88cd91a2233260bccb51aaa05cc6e24005878e001260ac2f121310186178806098270cbc0fc85fb2bde0c22607c12f201a3df489a8f4a981707fc604c5510c16179a33dc67f0cf5111e314915e8003100c1e380b1088e1f043df87a50e6200049a1418d831a06a2603c113022a349a602c0c107b64d625ffc0c70c9e0f8c22e4bfd88fa03342534bc3a31608241ae862b17851e461a3903f025e1e420a0c29b064a1a3c0a04bfb8322072a5fbce470816316a53bca7717ee2fe41588d51080e354a5fccedb080e3b525fbce87080e3a2253bcc4919060ac46344a498096013416e4a479eca56aa520c04d03d201d246ec8dd042e087c63948dd91ba31a2436c86d149229da436c86d148e1104520476b93ee26043b58a6a97e3033c0668d5a97df099c86285e68db316fc32b86d9098d2fb634c958c97cf1f8c7bc4be5a41646325eed4a11ee92f6614d83250611197e1a7865e906314c441886e097af142c81c481786960a64365846501ea205c3be917886570a6c1954bcb9a960ac47424bc58bde110c31c465ba48e21121ffc61703f209fc1a483270dde089432d880707fd0726314820906ae07248c58bc3a846021413c4bc180e244ba578c3491fd23d948c640d989ba036407847e9869a3d248b24437865a10da3d1c3ed0c2e427c87c88448ed34d5c20287a28db701340c58b7c827f08248c583570f7a04fa32fc4f106221bc437987d722f50c4618884f1108e462432f86f30c3e2bc232fc4f1108e462441c84e30db50c46278884723121e3c5e087e920161da437985c50de2197c1884bc1908e13c480591890f1e0c8c8de8bb9867a29625d9c66306151b6e80586f10de619542dc86db15e126fe53d89bf0bee25523b4ca59271e287a37ac61b0de908960fc861704fe1da41124baf8106027a2d3c1c10b4e544a231c3e308c51c6e022871b039d172e36585ca872b031c95d839508c12eb6060845c90bb0f6c22e4851a9be151a334c5f3175a19a2425c0d728591fd6019803110962174428869105361fd401980350d22158a5d6d081006600d4346856293a70ccc19489b084fb02bc0e8907904f9005600a89d2974b0054b0b4ba3802a47225d0c0152be52e7600a9378973700547954b99802a51d25cbc01527ed11c600a8470971b0054a9e4b8b802a51f25c4c01529290ec600a83b097030054a17444d802a11325bec01527f12dee00a907296f300549e34b77802a4eaa5bac01520c12dce00a9124907f005441f4b71802a4aca5b6c0151f09134600a84d096d700547fe4b63802a432a5afc015218d0e1600a8384901f00544074b57802a3d0a5a9c0151ffd2bb600a8ffa95cf00547f94747802a3e8a016c015005901d600a807487bf043c1ef43fb87f61d1c75584051d4d1d1e205874687f731c4637840318d9023604683fa8cd31a3433448158da2549a044c2090daa508c13c8271010a022432388150cfe))) (q (q (ReplayFast.packedGroup 6 0x1824356862729364d7c9d785430da227847279353287233fc2c985850aca1f7c121423fa4421c142a1823f02c5010e1228fd10476090400084b118e601fc3168245052a150c29f9371029e1b4448a86fd008509062588543000231cc3168245052a08ec9b881630e0a245411fc317068108ee258854302b612c42a193710205022e0458273040e2df2021d31109d630b420b910104c6010a045c2730116177c071407f80fe027a119d0c109bd08c62e785dd084108be1b28e0e800308bc04e8000845b19fc33e8e028003000411784b1029614d42a18fc90207477c4684057865226d2000c4b10a6a150c3168245275e08bc00086d100ae0f94744916929361ab431392210c1605741c281ff181208fc1244057896214d411d81030df212c438280570d2a14d42a193af00021b4411685530faa4d4c012802900560e0c3418e5302b908b62588535045e040c8ef870500ae1a54a7285430c5a2afc0008241045a4ef4809944f227a50e4a208887116a274c506422dac22317463691b71859040e02b822f23be18ac00084b10a8614d49108f3d02ba040c2594057845e1b4431682330dfa08b42588543000208bc2a886d10dfa057429a93af00ae069c1188ba12026393c04640578962150c000815d0a6a015a119c4b10a6a08bc3158232870b01fc36885650462069c07183851ca61a0a116d3bd045a52341be8c0880af182ca46824928ba080c7274043983a50e460d8ce309d6015c6fd944100620abc02142338da21c043338233255512ce96c8d2a846753941be91e2845f0004258822f0246517c119423ba89e39a2119c54302bd08be00084b10a86058a115ce1701d338d41b38e288087338c6b2804301d10006316822b0aa615447448001045e4b640a791df16fd08be316822b0aa63a2400085351efe08bc04e9338845f08e488e809d029e40dc83a92de800308ac9b885530aaa565c0018551045e149429f92d918822da461f8c37185e10b4000422f845619c49b8911d27ae177433e85510b9e19ac368862d1efe12cc26b8d372c02109483a8c3f1866582c545422b846605340a784b1275e08cc29a853f0c5a08ac361842307ba08bc11d8e890d5a488411fc257140508ee25885350a7e150c11993af0456108c1ee84b70212047411782350d860fc41cd910124360ff429282112456199c380825d04ae35ec62183a71bea312c68083cf1ea108be21186c307e20e6c30892230da2092c2b481a715da038c37c8e76845712c412285350da218b411d8e8922d21ab431392210c1608bc11582571406179a117c4b1046614d4316823b1d1248841229169062e182c31386ad275e1b4472790950aca08bc0d38b710abd08ee2588535047e08eca308257244108ee258853504660ce411f8235289e040c11d86d1045618ac2f3837d1c9e52342a1853f0a4a4b64acb83a6847f12c41228fd10466150c29f82d7047e4cec616437d87ba28f2122c0731d0d08fe25882330a6a0f741bf8397147a135c19c82a88467315404e84b1047e3154119824504720f9425b811d024618b43688e890c4e179c51e81090d5a14d42a1853f23be280c2c38d1c847f315404e8c55048a08cc11f8239096214d42a1853f02ae0df4a7289f90d5a1ac496c8e690d8a01c408e85888d8b4a9489e86c493f30df4a7287050d2a335c37e8c6d13f201c409485898a6a150c29f858925b20ee436249f98a6a150c29f84b7254a43f497092d90d8b306c671888713f21b147264cd78a6a150c91091df25b2335a1bec5430da215bc1ee8397096e0df408e8c090dfa477c4444c7380da01a425b4c558962150c62a83e51d15315625887051cbe1a5430585350a8614fc108815b02463f2425b92a5077a0f74970856f046a0b5c2928fb913f20e9c6398d631aca18bc71684030086484462a4e5f8c5a397c3568e891d093a2eab084b69d130f942da8e8780de12da742c4b11cbe14d435685430a7e14940ad81231f9212dc95283dd25564b641d34e5f8962150c3688e5e9cd304a4a1593689cbf212c0ad4e4fa7e60aa2081c11d020536d67d68f509a5f08ec7e549f99b6a396a443c8871c9e34bc72e8d6f090227e25fdcd731c7e059c6e14add83ca2fea553c22d047a179a545ca8b15ba2a2c21f8aa69caf140482e4c618ba6450a1d3ce6b18c2397c73483a71cad371e2e6953a955316842cf8aa884830f5c1dc422f845e0902636c11d18d9335e6e38cd702da39aa73bd2210c56513c7c74e7585d6287a5bfcb7f188205b45db46c58806395c9998dc68b131b44a3087d51f561622361c611084d195636186550d8939ce70c83651c8116163148585038a2df4a2a4e07a6924d1c0a14d458c5609ca69fc9d11392138c4e5493b86b2464a121c27f12760bc44944231848608c2694c5d329492a365468b169a47538c31a405799ba338c72f8e251c9e333c73784eb1c0e00c408883c50afa015a45ac8b51a46349c1568d289a7334e469f8d45056239fa6fec15b04720572697cdfd1a5d39be72e8ccf0866393a69ccd3f055e0ab469c49d393a60ca4a414e458bda49d470d4dfd9c4a0ac46fe4e1b8d1e57b269fce771a7e0acc7584cdd808e01140208cdc9aef008c70d43a79aee101c1d34e43a1aa0f942b94d37a6c247d469b4abf8a7e2afa68cd0c123d5306e60d8d19021a349a4e2c62d2a52) (ReplayFast.packedGroup 6 0x120c7ec4ecd8d1e23523dec3f907ee1ef40164ecb83ca5092446c5ef1119171e14d868b0d9a171a764d0ab0dba17ec4bb4ec58e3a2772761c33b0ec92f2e5e58eb69cfb0fcc98d420d841a0a940c94c6598ca101473e45e18bc20bac904467f8cfe3be22d5c5ab1d3d39a673990589c9b39347204d559cd236ec0ba8d5485c329241704a419c2e149c70c422787b2089c52044d189a21372755ce291a660ac46ff4bc19782490a753cac309422ada0f6c1ed03513a964aa84a1129d3a8e73084e71d3b2bfc2508b349cc339845474e9194ce128452d4e8d9486139c5344dc193ce12844f94d719b8238f40b38d7099f73a447468d9d02ca33ea746c16702d632ba634ce8d19fa059c6594c0b981607fc96245ab9dbe39ec6348c848b5316ac2d480749b3f367c6624cd199a238f251ec3db147933466e0816b19a13a4665d8de302e23572746c16b19f93a2e2e985d90ca533f667e8de702ca3682744cf091b5a059c6f84c558c063152743cecb1c793a16128802526d5193e44780f5119d118e063864f08c539de6e393a29ce717542ed86529cd305a40b78d6a9cc3128454d4d9f9b6e05ac70f422f9b3e38bc1178e1c9cbf02fc5538bae9c7f068c0c94123824638fa72dc39f073a01cc9944e59a71205e2729c10f022a359a726cdc502ce35d24aec46507de4362122c95d048a0a12716c3db267d37ee6fd8e409c27385c7168e128cb7196cad54e4987e611621cac39508b138b62968e149c2301b48f04e0f8b3e298a705ce3d1c7e14b471d43c5878a3c72701c2a105c537ee71e85271c7d01fe060807e9bf304346b8468d8d1a1a3c4f64df78bf6256a6fac1c504e5032604d80c89be71a2c6f2c699247e1af26e1c6890d7935f669d907498bb54ac62e495992b235f2253c47b094d358e6b18e349acb359471a483d8bda185c41e4dbf92fe0c9c5344db3840e569a609cf630e3a304a6bece611cce14ac72d49599afa25626b2cd651c6d35ee03895688c7b18f46bd4d9f9b3e0d8c1b08e0c9b3f387c1b38e1092b325647314d7d8a4e14a472c4d7b8c8a35ce0608bae88bf117c7ab4d6f89c627a26b6c7d7099d35962938e329ac738cc2968e309a9733540b88d749a3318f468c4d4985762cca3f4c2f10fd11ede3db8e28884f109c31e85e696cb000c205840316c9350658584e1153534ee0018387013a1c6243fc34710fd34de6d894ad1be534769988d198c8a179a172c0c105c9343616592631f8534066bb82a901b639222afc5fb0abd338e1f283e10ca5157e0fc901a837b09bc31281c5037a43821eec3dd0abd335e1a384370f2e5772176c6990d1643a4176914c99a70bc417989a4999f1a2c4fa4ccda08e4e52661c17719a5325e1f68800992b0a34147807485230a441498074992717e4273843d10611b8651081c9160d1b6637086d90dbd323e34789ea99171b2435090f32071315690d86529043117c36f882f201a3d1c4104815a1063d7a26fc4df0d89067e2ae819e81172054045862d067e1b9a425c0b921824cd21f8c3f1084d205631687128dfb18ac49d820915ba09e2373c5af268240f425d43f187e251c2242c431085a33320c8c25304be179a081c16d1991022e9a0808b0c5a154490696031ad9022e31681030da611ac38886af271625aca8e851b268217647de90c118aa04dc09e88150322022a081d1390c5a1c4408186af0da23154389833d0dce382c31687130dce1c44645912685c32e6417041038c5a1c4435786d10dfe1bf462a871310960cf4373945502b6040c35786d1023a1212645d3410da2567c37d8d191111121691984848e9f2e9483a40058162001206fc68101bd0f061e0874e9033008c40c4bf784f62fda04ac0b1012931e62f98c9287ff17bc1ff48e1877e238249dc6b1127531ce08c904891d329244744c6d8d2644ea305c689203d159e3058566899313cc264474f81621d3a238c6d308e12e2e3698b8a96f317945bc4c639b3e37940b48f0a985337e410c8c568f9338443e48cc2948f0d4c5234ad395a613fc6144a47948e0c2a0ddc1bb11ad317658b95c3163531661eb83b498ab1b943894c2d9b4e36cc2be8d7c9837363467781731db5302686084da957f550423847dd8fba15823c9cabf1e6a325c2028f1a83b31e4c6fb81d91c192fde2ec85e521792aa67398e2a8d8b2aa436246ed9fd63fb401e44df89be1bb25bfcc79080e102c7624abf957e323c2018c94957f101c2058f148b9b17342ea82709517078c88182de89bf137c5fb49f99c3202cc72e428985120a1c03a49d3815a02a464a48879a9235041568d3a90bb17ac2f889768fbf370c6b981691ccd1b169818aac8ad315a478f46c38836217233fceed080a322a2c4c5ed273257b22c2cc631a9515a62198d0c8abf0f8421144df880e100c62c44b3a69e22221c2c15d02b602741a043838b9a55ca131c23729190916270898c8483477c0ad423f8c56457a11dcd6f199e05946df41239ae605c466940439c7635bc0b38dbe8003000431693710962149429f8543275e091463982950086048c03a92a507ca4d3c11d814b21a233fc680862f074d08ee9a781030e0a057c80a8340808712c4021811d0e0a150c9b88001267604148b7834102b9010e639823b21a24dc4a2784b1048a18b402183e50b6e0004639823b26e20a54744823f00fe)) (q (ReplayFast.packedGroup 6 0x1e04c8003002a30ec1e4824b0a4a00d4b0a81511726032c2cd840308ea30dc003853b1e29005604c85530aa216b43848015019600d40f4c54516c9032e12585510aa62a5c54a8a9b153a3dec4e340158132092c01a8ba50aa615442d687090006051c0aa80150196100c2a28035028e05442a985250aaa2efc6188b8f17624c9c23a9365184e11e429e8c348197290c54e8a91065204bc5d4409983d2092c01a8099187e3c4cb1882f901962d9a1e3d06f08950be601a81550bbe304204cc00318720f2429285510aa616b404c862d18660be45b384050162112c3e087bf0f4a1cc43f542f98aa6000c61c83c9006a14942aa8151028e2e445da80cf20fa11d49b28c2b08f214f461e424b806a000c1c38545046107a62a18034819700d40018f2b080a151461940998a8a00d600183870aa2154c2ab803501320174026804f172a2f348158bd51226245c96981ab223a24842738d3b1161026601a8003070e15442ab8099019608c41f08d3b25de452425d8c0d035204a45ea92d3257e27b2065cbcd006a032c0e6c5510aa6073405040cb813200d48a48c0d17a902fe00183872c16092a04cc003070e07a438c83fd006a154c2a880bf01424b1c2e785550cd64b6c22783b505f21ba404c815715ce4c3c0658b8300050be65e680350aa6154405f80a105de2e9407b82f78b32419c59142ef966a56c45d28b0a8127000c96d80930ca2077c5f941e9806a154c2a880bf01422f340e6cf2b09c207345d28b050b322c1a0e6cba51a8102fe05f8bd4821b2c5c2a98b130d361544588911d12ea49144f540bf80060e1c05f8011046102fe008803500064b1c5498bcd08021d3c2a98b13152615442d685cf0cd64474374870312ea0cf453c88691002297a005cb95009e012c17b88cf2612002a01ac0350aa615443848f18806b00d429f85b2806b16cc2a9855518b200d2059c5530aa21b14555893f155d00d62ee85d7016619f426b8035179a000c2d986710aa2173c2a98557021a4b6c383865310d207345b28403017e468c61a8bdf0aba07a425784ad093a38e42d88be9176213045a441e995922c120e6c03501662f34001838704623cac086c003070e08c461b8c2f1882100c2168a86816714d42d94035979a000c1c382310b66149401a85dd0cfa15442a989970b5a0f94059862d0e0e4a84a4d853510d207340f484d717922f445dd83c708063c7c02287c10f5e1ca408682ef178e0dd421682f90a062a222d9cf1b0e0e2f344708539002211442d98b3f10d23c5457b851117a123865e688e1174e0f64001838704622f545e484031e5715442a992d69e3f100c22548e180060e1c1188bcd0aa2154c4708bd51792100c96b48e1977e2f3478d862d0a4a000c2a8855325f202cc5e38bc911c2100c3a987bf08953c6e2a985511e3316b496d8bd49e2f0ff43d34f159882177433e84d7187619c42498c2f08f22a3c57a84e515fd3c4e2a985510b5a4b6c61f4c9790d2154c53c8a5f15262c0c4ba8c9716253006a2782fa818f031c1f08b7497d715442ab81ae97c307c48dc474198222fcc6008beb17c22e445da82170e811c966088c0106ce2fca2efc0030aa2155c8d1815117c21c945c8424b8bbe15442e7824b2c3a25da692c5df0b9e092400183870aa230445f98c3f17c2582c6924b839706483c5e34bbd83e21944a1240b3979202cc5de4dbfa33e36fa5dfc003078e0f2461840a181422c5a5cac05f00ba526a086cbbf021a2e5277ec2fd0c5e34aa73acd6702ce36da737cdb7198a05946b34e538daa082432385e6847740ec8568403047537e667a8d9102ca3762637c3cf079a31ba6a3ce531bf2389a045c08b000134e635b82e29a633e9c1da4d07831a3f940d84761879a1d82294c5291c49109e30186d507ea083c2134c47806200bc62348d98d321a9446c4cd39a92295a603c6670cda125a51ccf1b1a8e27ca46cc6a1147115a646c856893c7278c6698e7491b310b42188d06890b1214737458781763e621e5cc071dfa3ccc1e58f12844f089c2c388d8980f0f3478b4bcb980e34c2158cd39179614ac1588f149dd73b9475786b91dd534b601880351a5934c671381111a613c5e1e383cf1e313bf61e483d11e2d3a061a686a520e249aa5b1d11d1df9011e1008b628083011c0208cea938b2714a944d4785e2269a158cd4705623a0277ec2030c1e371c63085e6939f3bf423e8d98938b14944e289ce93c7334c4f14ea19d663a8477248638c22218a78eca1d087a287a768ced50a4e3b4278dc2eb05e628a278ad5791d653c4617d8eda9df31a64179829b069249949044d2384fe17c469185309b2b11e42408d948fbb17ac3ee4eed8ee2112a4ffcef913520bc44ff473d8d463bb221cc3a50f721ff421c873d1fb1120e1d28837090620d277cc2f31df13bb63528eec9e1f0a2c4ad4f0b96160aec5104ef993fe0bac5184c8b8a96322a3e7c7cf29093bc692b8635011e0fa4aaa4eef8e122cca6fac2071be916f61a285bc9ddb1a645174edf8d0e299a2dec687053a16f48ae4d939de23bbc23d8d928f8b18a40e285928b7b16f47c484770efa29121c0c38101191c6e2cf869b0a961b3434582f30536563476b9419103e119c2348f630eea0c3c15b81fd03f61c6a241c7fd0f8a120a76bc68b24b1369623d84791b491fbe14c87ee8907) (ReplayFast.packedGroup 6 0xe654786a309ee0d3c7f58843159200e410188230d461b2454889c708ca0194571c2ff152900e656482ff151e1a8c27b834f1fd621143e1895b00722a6c2d08a9489ef0d3c5478a990d461c2454984f70de2210c3d88acd938e3d3c54d4ac994862afe4e3810d15352abe1a587ee95571a1c34c8b4686ab0d54352868f06662abc36e85b91fd22aac4244aaf86aa20ec555c7211eed018e27f8353065a018c21b882f10823d821b6c32706d92a9e30b8349151307e48ee836c950b167c72240d781ae0392505c68f1ece0cdc8ca49cd8bf61b724b3c5110a26259a20cc9cd07fe282a111c223032a31b2209c4190826154a53cc47d08f63b3a13bc2772b7e142c13b40578666015a52ac6050aad28f619989a292670ccc19a8932939f412c46a812f14b526768519092933716cc862905a932f14142848ab692c704d472349178a122b1a474cf0b14b923865218a9b0ada286a458c27d165d21be83192ae90d3493c207484b9b2636544e7453b88d6115435b9273092e0ed407d853a835f14440d7481784da1c92001c0031a0d20060018e52884f000c21347eb8006397a3f0c0031b651f3e00195a68f7f000c55347a5800635ca3b4c0031a3118f6001863c8e9f000c6804191800606423a0c0031a390b9600182e48e6b000c6974731800631f2392c00317dd1c660018bae859b000c16644178006105a040c00301011a0e00188e88cfb000cad1467180062e6a335c0032591179e00193e68bbf000c9d045dd8006540a2ebc00329fd173e0018f9a8b67000c9ee45b180064eb2041c0030105038e00180e28b4f000c94b45a3800648ca2cec0032439166e001921481af000c06b457f80063f122abc0031f4915560018fb08aa7000c2f3455180061a0a29dc5a716f514de2fd85f912c50dbe317836e89a31f8453544a386522f72242c5ff141d117e0838105004201a4052444982ea359a214c62521111016a1891ed21dd0dde59e83768803036c87d927302010f7e8c8918115350dde5a2850516a10be61a58a4485ef0b0407a84b51ae9092e3e7869b04950bbe001884a84fb289c6a48a64849718542bf4245a872516c35c8231a886398a116d20114c508961788b2e83df3bf467f41e98bb20fe45bb858c83af0b6caaf41cd9aaa39320d7c5131599054634c86bc82331a647fa4103820604640b78177196904660818dc502d63352081ce41020636ea089c4ed090904361928ef881ef04b463440df89a24082065c4e308bd03162928244817f1c1477740b3865254b2050c3270449026633980de812718a46fa40898d0e333a03dc413147901e69568abe806b00bc13e40158c4a0222008c6ab102d003e056853680170f0c1ef40078d26390a002c3c317f9000e001805f00b6001c25d8004800f00d42a180058016000e01a8003070e17742e7866b000e00140078127002201e400a86e92c2a05242149341229212ec0e68b9d17460ef461b8b69185e1da45db4015806a003c0938007260a005203cc00f000a001c01a8003070e173c33580790462005437496150e222d940458a9880f300d40078127000e4c1200acba5000a001c0018387046241d2008c035001e049c00393c2801f0014003803500060e1c2ee85510b9e155c3358ba5001e004403c801500f64474374833d2c2a1c0c32881af0852073464b8c3b17c62fd45b48d410792128c05781d7001101ee0078011000a2e94003803500060e1c2ee85510b9e154c2aa907501ee0ff438c81471a6201ec05082f705dd01ee0018c3b17262edc617811326650056002800700060e1c11881cd002901e6003803500060e1c2ee85cf25b6005403c961508522f0203cc0070e2500560078011187600145d2800700060e1c1188c3720ea14b4086400f974a0014003803500060e1c00740118aa615442d68595174a0014003803500060e1c2ee85cf0cd60054374833d2c2a1c0c0868323002210a45b288691a82271c77c8a42802b00145d28007006a000c1c385510aae41d46be82310e3257944cd8155170a27ac6b789f4800b001c0028015006a049c2eb85cf097641246714015933a30fc0628035024e000c1c3855109760f841188c3301664c04221843d15c5001601a8003070e0014118871902a2051c0aa8093002900165d28007006a001461f807902a6054452a80bf16aa1c9203cc007174a001461f800318720f245c88f131e5601e45b38405186619445f9859d015e00dc5cf80350232001c92140799e2630fc00380350bae173c0a3815505f2194c6928beb012e08b408c9242800b30e401a80030aa2173c2a9866b0b5a18b40028153028a05443748bb516ce01e403d8c33080a02c49ab87330e6e1e943b8809880f701ec4cd8724800b30e400185510aa62e4408980cb16ce004497c8c3317e6168c00240cb806a05542a9855125f21c94b1b8f910069026600183c90aa22a4c54a8a9b15222a7443784490a561a242f983772501024e03d899b2bfe2a140f78740802b30fc00183870e3208c41fe8c39006a17742e785530aaa2e4478981131a6230ac32880930e6a01f49b14007806a150c04c8007002a092c01a81e91e5500562ca803502f615442a9855702a2055496d9631234640bc5c289ef13da16644f940078132000c00a800716d2102c065824b1536154454a911d0e12256c54c87f3138d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c384870506de150c25b8adf223e0a54479844d0a262154471827f10b521560278049171e3aa2226c05900ba0a54024804b118a215413f8cfe86df1494027804b0a8e12541b787ad1196143c481436f809e012c24a8049089a23f448188b911fe1a64885834f072a210c42487b10e420dbc91c8d0f11f2059495a81491bdd0dbe43b82f306de5632226c8e3089a232c463834f117e0c8caca82f310e122fe027804b256a212c3c488be889b0164027804d007e0124025805d00be15a47938395021e11f46848e931e4210fc22692b50b6e3cb431781d51d5202a414a8c9127820274362444d809e3c840248d09021e05540a9899d192203342264b9d809e013431093c497371864aba4b9589de3efa2b4c5691a292e4e0af955b02c52e4628995c6971f33942178eac970f1694a304b8585e20bac4f940c18182027a520d217064e3a42102ca411c29011e3088553040a011a5c1d2030fde20d25bcc9f50e0e2cc459a851714d223ac315944f1456494c34f897f0bae2a745628b770b2a167c59586ad0b1a07145d04b778bde563492f9472860f0c1c6f64b6580ae2d945b4c32513e92d9e27f8f6a90371ee4446881b14c51dee3bd918696cb015c534418ba3be062a259c4b302b9062e302828b2abe062c1244b55a2aa05825a8c4410c32348a441c4ff0165218e891914b07b6027490392b91106218a5a4c33d0e252d1e3c6884523791326271812f09e613223c7c3ef0f1d13267c584c90fae45c2403c7e71ef11bbe71e904f1e09028630b85f104fe07e437783270142201c778478f865204bc5918347105e45b4af6878f0cae35b259fc3f32972444259ec30d1eca564258dc16f02d2364258ccdcd02d2360a3f4c4ff0fd107760ee81e10c652c5637f8e3a817b02f40bf45a38e620292245c5a3091644f2589c06921a129e68e88777297d27ae06d912892d30f0c83e496380b601741814727879a0454393472b808a437a2aac2471b8e318460540a9815200bc8489382889b463c9c140d581aa4f62212c06b21a10f7638c85ff277d0f4e86285b3239d0ef61de8cf11daa10bc76743bd877a33ac2168cec877b10c468143b394f2362a1cac96919650e0e19c901107061844007809d04061fc40d383950766027419c816329f2413a1d9c16307e201c482443958672404410187f1034e02741c980f1265601c421186512571003e1c1802304060ce491783930c220e542aa901120664a743f8818b034e00ac5b9809d07fa003ca1b8fc901e20484995942d08461144a378071077a0ecc8a993d4877b0424651821106b614e424a827718be074c60c8db483a702a466a400f8672080c3f88383253a48bc01190112066062c01581eb16e602740bd81450c72113421191f106b60ce4a7c817d02f60ce410187f1202207ac04e842307a633741ee83bd0a4a0ff41c9938f243e03fc38693b7093214f413b899d13d6042c066800f03a610944e9872a884b28e4678400f9d263a5474b800f19c1074e0e981d51db90e5619c83832022097c94e438387060e4e153813521cd0e0e19c8b792022184436a838303223d521c1c09d0672080c8ea838316f2404430886d5027200b4a7c819107264374212866f07290e0e19c8b791fbe080c3f8901103d6027442b817b0706057c1c98962962305248094b038c02179a55dd03b062e38d2549c505151d13462688b0e91ab2c3c4fb833311a9297e6328e7e944727a41aa8a208d1b17e434686e293d732cc6278da7078236a24cecd4f189235441e08c9c92eb120423c8dae91af18a47e145a38b463f4a411c51907651d362cf859714f50bd617a836a87c30f845c346a9809642da304c6232519177617d8eae890b2cf452f85dd16320cf44f586d50c120cc44ba84850c4a0a2c2d993d11ff24ad404d8fc12182557a242c4850e2118264f58b3d14be177458c94ed14460bac2428b1b0412208c581850b29da0824411833d05f6545a2eec48516362cf452f9051191e1774511938f03920c8c8028b128bbb121458d835513d5121659e8a5f06b627ac10485dd14460bac1a5848516320cf438182fb06362c5433793b71526535455d44858bba288c1a5860913d60ccc64782eb05322cf452f835b1eaa45f44ba866f139a493441a8b150eee1d3458b8485162118264f58333191e17745118b3d14be414409c860916261b7441a8aaf162d18264f58333191e1774511834b0c562cf452f835b0412414435494230366267436e45dd967a297c1ad89eb11ae0a7c9c781c92316513c5e194ed22ee0c8c589812d027a04e409a84ed03862c644ba8b03005a323c46a8a93132a2bb458a85dd24d218245884b3d93d60c941a38b3d163210dc3cb8f5d162d2cf61a38325167a1c0c58a8b170d160bcc5a3878b1efa1ec43ca8b3e968f2cf43818b150c560d1c1928b47053622048c68975025a175c8af833f223e2a4c724866d1576136421f86ff1dc52cf61a38b4705360c1458d8b3d10823d8c4408975067e447c38886670cda31725a3cb03025e414419283470fa6463458d878b208e3df43d8883b0f2a48f458c8703162a2c5c34582f3167f52141b48b1304f609fc5578975144607fc1ae842a967b564455d4b239efa04bc1a38bb3181d088e3b687c304452bde19283490bc12b9e13f895a80732b2401c84f7a9da286a121c2f30485) (ReplayFast.packedGroup 6 0x6441f40b380322dc2054c01916d901d600c8b6a80bf0064407405d80322d5a02dc01916a5016600c8aec809f00647da402d803200b2026c01900e9012e1ad801480930d8c102401d82e2358200dc6230aa5006600d80190a720074024804b0186234201fc60d0141006e00e805b0032490c024804b11a2044c01f801d00b60064921917502261bac02d801b01e205740ad950d030d00fe08986eb0e1d0076026801d007e044c375801900b6016402e805f08c20c0c44f813d067a490c28f8ad30ca23082026c1d5007e013409e81ba809b227c00ec03f0032016402f801d08c207fc14586252179007601f80a9009a04b40898349048a411c42481130692400c00e805d03521bac00c81cf0c9621f448f885f1fc64b5448d404d807e1214089812d11060d244338327061a2a9c82389231092400c4908b9d124a0aec44c403f82260064027804b04de14fc24a803f0d321a8c47f403f803209bc02e805b060600fc2a2804f009614fc24a80492872044c1a787ad0de221047b18875025a0bcc8c6890b027a229201fc4bd007e1c2400c854500b6016402e805f009a0cf4703404d80ba016c02f801900b21174181860d009e013400d804b0dd24ad407886670cde1a142db943705c61644065403f84de00fc05988cf0226006421d86a9116e141cadd40b3803202cc29f86a8816704b408988f5027a1eb4059403f807e04f423a812d02261bac13b8295116e044c7f888410e3a0b2400c83ef07d622bc2288909240621e2164c1131fe2210480080190876013c9489255120e3cfc7b48890852b11d43758277121a2574464403f82261a8c0968295059200fc45388c913ca21047b1918d11090b2623a81130f5a22fa14ac05b00b2017402f8e06848b4634186884e81672284059890083ab075400c805b00b24dd40ea84ed025a044c375804f0092012c122813d02460d7c1a18f3f052a0b24089801908762d9c30f861b11810b2608988a312261bd44208f63231a21ea14ac26f03a909160ea824504df14e400c4245a2ea044a0eac049009650ec061c01900b6016406141cf809e0134325858e822723cca53801900b60124025805d00be073c0ea85390a8a14fc2da944f0225075605481cf8e0e0064325865100b601640268049009601740e7817f04de1bfc1ae81138602044a0e7c05b07c1044e12288e68197237c42d88e711c6505c44740a98032016402f8460807f0d24453401fa642479c0e740198196007c36b870f003e032c01f801900b601640bf851b00921bfc025805f12c612e45248889027a044c054812282272c5c47b88a30b7a224a054ce0b0092012c08980678a5a575200cc03f003e032c37f805b00b205fc36b8713009a006c00c80490096222400a8142803f032c01f801f0e1e1c4c03386ff009a0052033c8a70e1e1bfc02d8059009e01240bf85711191007e0658067019600fc00f80a911c61bfc24288a9022502a60658710803f032c388860d0196529c98580a900ba016400f805f07e20e6c04e8421052a2fdc242805b00b205fc709411380b60164024804b02fe0bf2054c01d00ba1a4c05440cb916e239c43a805b00ba0c0c01f853d009e0124179885281534f3ca0d403f8196529c46f8049009e032c16488b700b6016402e870700be31c4026803f05ee044c438842f1a123a4c79081d506de3c9c087816512be37ac0a38569015232421b7c04f01960b2445b805b00b20174383805f18e2044c438842f0a863952089c05b00b2017406582c90e0e017c63888b705ee05cc45b850f0092013c06582c9116e016c02c805d0e0e017c638836f085a342c1ca86a90a86044a1cac8fd0b3e23fa1b7c04f009a012443b8cdf0afa341217bc04f009a01240258c2d05ee10cc2168cac85ef013c024804b1b4610c465542c981960dbc024804b0592232445e896111a20bdc44d813d1176138ca1d42f78096012446888bd00360064182814312d622e427c944f05ee222a164c0cb08060e5427e82c8872b013c024804b120a25ac47b850f072a03d4a2788928807142416440cb86de22dc20188eb0976113447980cb0909113625d805b00be113427a8902889b12ec45b8501089a23da280c8550977100c45b84bb119e1aa42a188f30a0e257a25dc403116e013c024804b0a020e54479850707de013c024804b1fe211944209001099e23340b285432721100e1b788eb00b6013c025805f08061aa447988d308d612ec473849d29121adc44f82bb111d100e45b804f003e0124025805f11e6234c4678ff10a1a15a442083950c9e3d8c38e88c5072e22b439c83eb0806495479f88de918b448c94a885b025a04f4488889e917f04b409e80b3113d215602d805f09eb12ec354436f86de215427a80678e06019a217c04d009215f4670842f1d2921c602780491e5a345c2178f3689eb013c02d80590096017402f84f5119622f446294a718e22304463859f10e24c2c24a88b9094225d47944871918e2314a5388c10b3e016c02c805d00be31c4438830305e63b7227ac71100b60164242898f00b6016402e805f18e213d427788bf11f623e447f896b121523ee47e896b121123e6220859f10ed22fea5388fb12d6241a43bc04f00923c8c2198d1090ab0dbc45b8485089b013c025805b00be12ec24a804909f63c9c47384a1119d0dbe02d805900ba)) (q (ReplayFast.packedGroup 6 0xccc29d8a95215620d43b98aaf143514ee54e83330c0a2a6c383848505e61a2c2d2858b26b62a1c2b781950a76018c83a9191106a20bc3bb900d056e198c5ca453b86662a6c17986b30a3613d44f08a428283271c54d8a8f02822a7c356853b0c0a15a454a88052a8a16943378a9d0faa4d6c2b7819505e60ccc38384851e9e207c38e8775232228dc83a952f148515a60a08a9f138e2a6c2b48a8e8b1f004403145698e061c1c54e858f090914ee0a08a9f138e256c2b4857d152a0cae54d81c90a760cac521457d8b4a17fc5c387d503c6511a2b4c95b02822a7c3568a8f138e286c54d8331230e1df438e877513ba21cc54e95451529050654d8a8f00722a740a0895b0ad227720a0c9c700722a7454781411486188452a83e90afa0a7c288902510824004a9790e72526018a2bec9c700722a741aa8a1a8ae32afc54f4569905e3d1c812453b8b2a1664286d201152d09c64a182bb12f9018e2808b0d00c60c8c1388a5d13d22c2c27dc2f309eb0d1c1b584370f2d10ae2868b0f09f62c242808b0d085613d44b9442b89f614042158b0c8a1b13ec584827114ba14344178f4706924abc585450d8a022c3427d8b0904e2297479889e889f713ec3838b0e89f71404586827109f623a2280cb0b00c60cfc4b989e904e221fc52e406384e229740318b0d256a2c1428089730eca183c34289e916160bcc2868b0f06921a64360857d16120654145936e8a1b018c5868b0b13d20bcc1388a5d064a4ad458287050e06121458485eb0b4214341a3836b0f361e5c3e18f630c6217145ec450180c62c342808b0f0a761c0c584453b80c62c3495a8b0516161fcc4f4450184e229741a48063161a4ad4582827114ba2c2c96a89e880c709c4280806311d22c3a280c063161e13ee28089e880c713ec383806289f713ec215c6d703fe2c242f6827114ba0ca4585842b266e288441d87210b2113ee584827114ba25cc41e8b0f00c613d6585827114ba13ec9298af514421464a27406384e229741948485161613d40318b090b522aac587853b0ad1018e585827114ba018c4b9887f13d1018e27a88350eee2c2c1388a5d06521b5c0318b0f0da216cc14589e923fe065484e44f5913a2c2c1388a5d06521b5c4ee95ed09ea15c44b945a984e20d1c52e459184e22974a51832513d116261a3836c8a0f1c2424242718b2216249c78a210696082436a8b0b05e2141c58685a90bba18e417f848516160bc458790e910921c84a6e827b10861ec431284ff0d3e2c143448dc30a9a4a3c2ca8b070f9a561caae82710e82147c7d988dd12e518e65878b0b16120bfc3608b048bbb16245858507161a1644a7489e90cde0cc476189728b5316242838b0d0b224e3c510834b256a2c143848b090f121c1458745918b124e3c510834b0b222c3c58582f10a0e1fa45868485256a2c143608709161116462c4938f14420d2c1ad89e905d617722c4c323067a0ce458689e912e61a3c2fd8589231604e409a81c9160e40145878bc30386443401688390e3e16a438389952b9e12122c4c33d161a27a419c89730646288458589dd10761c8417594d68a0f4e3c51082f1069627a451182fb0666536458744fb8a0e2c3c23a84fa8a0f162423a84fb161e0d74283847509f62c3c3118f3d0e0e14722c4c59114420bc42de834b14ba0d6c23a8707096216222c8cb090a0e164451085bd14b9141e34386d71612141c21581ff157249fc4b945a9841210aa2c8c68714420bc41a5924d12e60d6c4f482fb06725272125c5ed0d0e47ec1d287f90ff6092c38e880b2bda0d9ca0a458f866653dc7a745898f9a0bec75e427193d20bcc34581ff0d321bac29287110e1e1804312828b0d9e0cfc2a98249032a15f452e94ed144243a4421877f0f6229fc35e81b30b2a09cc13887251d1515f614d8349064a2b844324571a9f22c222b4c973106e1f0c2428ab90c32562a29dcb090bda143455c86190a7613f4418453b8da2143429286d70c5641d404e859b113a57b42c4883504f61ddc8088d2914ba06544f4909d161514362208ab888572c34584870d0e26513c1ae851915ea2ae4215832306524f2452e442b8c322c2c283889d2bda22cc41b827b0ffa10ac4168b068a0f16542cf9201160d14061a7850712e614047b34507869e0ccc3478b0b0d323e0c9ef8a5c89f70d3c57a902510821c7427d89e90d1e0ccc7b384370dba25cc52e85f9001e2a4227dc9e90dae1a3c19984fb0db914064178f472b222ae227dcb0d0bf625cc031c4fb105e3d1c242806309fe43a452e90390dc113ee58684f5090a42ac58289e907061a3c70d8a5d27c21b7c584829b14422ae427d94c1239a476464544f589ea2c32031cb0d090a018c4f444f5a0ea460454844c3912e57b2057ce19015e317a25dc3cd07a23c8a25cc4e3099511c602c859a808f130c76b40198032011a230c01910c5003e00c800e870700641c1444d803214ea063c019018d10ce00c85a881bf006406f442f80325522201c0190e9d0fc600c8c9485230064148428980320a2203cc01900f10f8600c86388747006442b439b803219ea1cac01911550dbe00c83a2860300645d042f7803219c2164c01917310a5600c8b9684df0064238424580322e320eac0191715073e00c8b88837700645be418780322dea089c01916e9032e00c8b728187) (ReplayFast.packedGroup 6 0xd2434582f3144a1e0c2ca920125b1025e23085070ae22cbc05f8097033a03964f8810d14c9025e2b8842b067e15c43b2868508c2141c5978097144e02fc9e78705279a459442187b108a616544209001044a22c40728b1f0a9a2c9a072c33f0eca19bc101831f025a118428380e5088e0fa407c40e5867e1d94337800f04060c7c223838124b9025e2b88097017e118428393cc812f0cfc2b887650cde199c9e7860f0d9e07fca7684fb02c2025c07281431aee036c0bc82491f820b8a0bcc66f0cce05e414382e682f3096c86487ea81f3450426740e58c1e0cfc2b893cf29da058404d81ff09f6118428380bf0eca19bc33686670d9e13dc0d68029073a0ebc072815d01e603e42a2854302f24c5c181804d04920a1ca0582df0b5a06cc1f383a10b062c9a143d0c9032105e60ff866f0cce2cbc1438faf04924b0c0bc82de875f07fc3378667067e183c7e483af050e3ebc12482e3a5860b8a1d7c1ff0cde199c30793172372249c12441ad89ee058404b81ff0cde199c01681ad04920a1c1d7815d23723f2449343af8cde199c29e854307c205ec97083af0202249a1d7c66d0cce0ebc24941ad965e19bc3338fc1258606b227bc66f0cce070ca3f81a309ee05748dc8fc905c513de59783e125c206b617182df01e605e61a19189108e1d44215915702f105860ff9163049e07ac0d680271aee057c27b816089f74f3c19f809d09f635dc8ea457188c21212295ce271c4a14ac715446188c20cfc145862522be47fc9e881ff23be09cc9e78fc08a97539c5354435874249bc21a833b0876027495b947888c30cfc2b8854b0a4a11840314571867e15c44f8852508b2067419d852514ca2b041a38325087a13f477192cf1ded15c6031854b89e614942a58a6525f61c44597838313e21bfca7882f306761384788454b8a9627c22b4c7d11ef1152e1a3812f231a0c947be87951eba2cba29dca670a1b0bcc4da45038b421f72138c27106a90db64da87f314c10d5631686eb0e2109c619d835504e227cc1b6892f136a0d240ff860d256e0cfc7a0436d8c1a02844da42718676185c306827114ce02844be832503fe0db459486a115e204b427dc09d256e0cfc8ea815f02c2009c27bc17b01e10db67ce87d300c509c61a792af10921c84179868b0f06167c2ca86c106760db490082711426298483b92b7129909c630680a1057609c495b8a2486db0cec5318b1d06da4adc4bc435585fe0d5427b84fb13da0cf49db92410cde140a27dc60d05e613ec19183310dd219bc28186c1001e25da281c34321b913ee179834f10dd13de4f9800f12fa10e683b94ed14510d5617f827f06aa003c4be435584fe003c4bb892f0d121684a7682f30f060d344a1433b86aa210c3d8833b143610e40c58a9d00962a6c3038ae2887305045648a9e86ab012c0a08a9f0c2e49ac50d833b86aa0cec5214355828215c219dc18b29da2a720c5c04b02822a7c30b85ed157e290c4e3920306661a3c41b882f0f863d1c9358a1b04120d5c9f19005152d05064e38a9b02821c1454e8687009601ec547869d24060bcc41a877f0f62461cac6948514361654286414195360504025862d00f6000454d84851cc20cec54784f906aa286c713818b2702564c5738e9886ab0bc41a58ed9259e3af219dc07b090a3984547804b00020cec50d943124ee3e44ae9433b85d201ec2428e61009618b4000818b15ce0cae81881251c29062e242804b0c5a1c4c03d8a8f29e2290c1a389c7159a0c94a7a414185e6271a03dc07b090a05043828a9c82832a6c02585ed00f6121428c814114860ca499b883b289e1c84a518a1a828301eca4f848480f7012c292862d150e116422084fd00f6050472e8b15068e0d2c27b8a428283012c31684590c560504a92835d29da018c5218347025e3784a69814922be3b8c193895a82834e0454d804b0c5a286c899834b05e23aec9678ed480f72a1c0258a9d00f6018c93e868f138d01ee315927b2a4a0d6c50d8a4319ae271a025c04b153a2a6403d8703153d012e4e3804b151e0cac50d814112b6461c54d8ec50ef9050654c862500962a3c4e3832b14360cec0c58a430da6050454b81ff0b662a1c1f4861d230e0d542878781153e0d6c21c433b938e0cac50d868f00962a3c0a08a970a96163a195c9c70d1e0ccc0a08a9700962a3c353832b153e186c55f8a43053e0d5ca8880630a064a1c8bb8df68657271c347833300962a3c54c862502822a5ca27835d0e0e13b42428a9b159a209440f871d13ba1b744ad85b90b7e07fc21c8a86831716f454d404b82822a5c54c89c700f62a7c38386af0316290c4f0804b0e0613b428d8a8715362a74031907506663dec1f79191152a20bc2ff87f7201a451c8be418b80f62a7c54c89c7064a1c0c54d84fb153901ee4e38a990c4a050454b834f0316286c1aa8a9d0c020cac5818a9b0d164b9c80185950b32210c54a90d50d2601ec507865306623c3a195c6eb11c1062e0a08a97069e2a6c55f82f31486400c9c78849064653ca0a0ca9906562a7c55f8a4303920cac54f8abf148608240a08a9b0d66271c3108a1b06aa2a74aa28b030a760a2c19d8ff918c2062c94f453b938e0d5454e895b06621fa4283432b938e2a6c29d895b0afa2a542b4832b143515a619882f310e61ddca70453b8282271c3818a9b153a))) (q (q (ReplayFast.packedGroup 6 0xbfc4bb8b2513da41dca768a24807b00f40ee8179007a04540eecb3713021fcc4fb41158a02045419e83ed0886149415d9013083e13b40968224822b18ac0a0860d067a0e6ca74403d807a14941aa403d8a020454344803d04e104564be843913e500f628587a30b4217ac2a48617100656d41d59249108a0f2408a90830f86172c25285610c6200f40ee87cb088a084c42c9318841f083c09c831c8703550c1a98ccc85f3125c3408d3885730bc425086ab01ea14cc3f2877f0f620be432c86be84ef0ae413b8a6886db3a4432a428789e613f4528427784ee0e0427e8a4e84ef1c0c1b683fd08b221b413b944f14ce284c1788e5d2aee3b5213bc2b914d21c0c53282870dee146c13b8381088613b43158a7114b2206c3f38e910a6509de13b89b4850f18b4143836d0e2613b41c0894d0a0213845a88a4e850f18b41b680390e2509de316836d0e2600e41438381088613b413b8ea5129e1a740df42778702110c37b84ed0c56146c4a5895104ee13843f38530850f0bcc1c0821104fe0cc41438bc52c4e204a143c36d0c5a1c4c37b862b0b2a167c5319509050d0ae61b6848509ce299c8a288390e3e0db415c439394ae29ca1c0c48506db1c141b6944f0a2e14645338a6914b610ac72b8a4e86db1c1c3828a6706cf284c5348a650d0e0bc41a58057136a130c5c188352a2a298a19fd45920750b8e2158a6900ae273a15dc4e109090ae62428f79149d0a1e1b6894c84ef17bc3e1888d1c1e51ca0dfcf4d104e14ca0d7c4e30db105867ed910a808f06fc71f4039808e533c01c409789960fb419d4039808e0e0c0ce833f0c1e1b3c0b0876525f6466c01c82770a7a14d404b8b6302c606447e483810931025e3078047067e4f3c97d83430eca199c8cd94ed012e06bc1c1819d0d9e0a1c13d819104be095c1c0859311b20ae496c86ec857317bc19d4287808e05848ef919b0296025c9e7803904ee14d429c853d08ea53b417d8525070618b47fc8fc11cb63e5c2d692d9079630742758bcb1a5a307c7e38e6484ef011c8cd92fb067e1d94a7682fb07060e4c0ce80970c5a183c36794210702155c0c8826d16c642d404d8fb70a8e4c8c127ccff28720d9ca204039808e4bec1a1833f233653b417d8097035e0e0c1c9819d0072041c13b85232b5621143e1824f028e477c61082fb04f61f1c4f19438849f011c0ce8523070606bc01c833f279e080c307824f1cb6025c30b92fb068653b439e8fe9108a1f0c2f7833f033a1b3c5b1827b0c6a10ecae08792844b1c8c26541af835e4f3c0238383012e27dc54f8a2d164a2cdc34f85a116ee2b1a0d7d4ed008d06b6a28815e81f30d1c1b54047867e4f3c07c8705090a011c04b862d00c6175c22c833b088606b44f989ed13aa225427e89e72a4a146c17d8a391da906b6221862d035a0c945338a61149e168444a8b7714b61a7cae8951c835b3bd47189139024a3bcc758852705e63bdc53392cf208903e602380f9012e18b419f86d702c214940d691af279e1d9458789f70cda2cdc592854b05362cfc56382f30b422a7c30c8f01068e4fc427487790f1a20943ed82b9061619543a193a482c3576404b4047812e0cfc3078047044a06bc95b833b07da110c143861902c2201a143c2bb149d06be171828703fe011c29280970c5a0cfc19d809d276e5194a7591d50e22199c342827b032a18ac8af83e9035d0d4630c84410fb90b8e0238097050e089422183ed09e614c415d87e50fc626d453087b120021684ac6865d098d0aee22184f30a621f443b74287850e4f3c590428793e6089402380f9012e0cfc30785eb238e0a1c15d81950ac21eac40591c115850aee0ff8097067e183c3f8824f0492023c13d82bb14962ad4315915f07d21e4215dc3ed088621a45e242878bd607fc2ca8597050e065412782490576023c13d83ed0886103c3da88110f8e2b0a143c559050d0aee4f981ff0fe209245258ab5156218ac35692010b1a0bec50e825728c50a1e2ca89f3166e299c96c862b064a1ab4900858d05f628e47e08e70844b011c29280970c5a0cfc2708765279e1c4419d868529d606547e0822516422b0c30c84410fba1654a3092d8844b0cfc02384e1067653ac0ca946504f61b3c04b862d0a4a1c44315859b07d202749e781ff23aa1d943428667035f06bc4ea89ed0c32110428141af812e0bcc11285eb0b4215840d787ab064a202c1a88a4e844b025c5308abd213a186422084ef0ef21ee43e184350c6e1f1496c41af8bd651aa023c0f9012e18b419f860f035a12149e7870513ee2dbc592854b166e23b416085490b420bcc0ff8f01008e2cb49008f3f1c2251bc56583d905120922023c6cb0e361a6c02341ad94d605e6382848482c31f0c3d985ef081e18d4047827b22c503e607c8a6702c20d5404b416181f227cc0b083250fa610aa0b0c0f9012e1bac316911f0cda1a4c3888b3f1642299c4f9829b02c249b40968ac30a260c9452341618bd600e40b0834f15860c940d794730f862d1a0b0c6170b2a4b640b086a315e22bdc09690551451058657b9201145d03e607c8161223e19b434c80970dd618b43888b3f067656242d0884510861f0c3d88a4d1b860bcc4ea4161812e185c19f860f00c603e42a485eb0b421a2413895b7108a420c3e185cb0ac252ac01e40f9812e4f3c53089ed0576) (ReplayFast.packedGroup 6 0x124c66a80ab1c32033471581d318be08dc70080a9047238dc23f821101de469407640ef8eae1d6c397874501de34d408b8d7516b203b6704825706c23902066c49303a6317c66a80ab1c3208dc7008483015208e471b847f03e608441f1805100a6029c1b7882b1a6a35d406680ed0eb21d142ac875b0341124e24980af013a124c057848307c6192c5d6449397a6124c24cc61105dd124e5ff848397a639740588c5f090627e4056823d05dd120e05689f903e61934a09447f85660ab469a81211c5502b672e80ad19a911a62ca874d0459119e190814f0635118631d86430aa5114e86285e6813306ec01182072a66070c2ec8f810132135a223c13d00b9111603780710c9616d4910870a887314b4242443584161cc42d88274885b0a84a9b41dd83ba05d40bb816f193d10ae65e81731abd10464b38988849b07fc12685d10aa9103e7418e7905663ad2206c2db24b50fd62a1920c87b3139419d43c9932e018a157c2af1dfd0e861d083c389ca018a157cd53055e3b6a1d0c3a115262a921dfceb71b0605cc67343b3970a28f450643af93d645540b143ad819a129a1d5cb191d6d006e368801a83f707ec6c243a18a222a3a1c5cee71b2e05c467b4389877654c21bcd45f1701065e311819686ab0d3c8b987d7067640d42fc86570cba456219bc59326ba1632188c32509e90be635b82f8861f14243c742ed81e60eca175c6891eb5006633c801884030f0c25d40478402011a15ec6a70905091e12385aa85771b3476b407986b61bf2022c6d300f100d6022803484e309c46cc8ddd02ce3ba2138cb1b1bb205d46ac422582ea05dc653407780ee4d8a10ec375077e0e2a10ac4c100c5084e6a68d2102ce346a0fecee91b2205cc67a41fb9d8205cc67441e199fa07760ee816d02d232a20eeccb902e6356a0b0c16113b9065ea748603073506260098b2482833b44769413389423c12098c61524c104561a481f9064e547a088c3332b1a43c47a940eb813a55bc7e080d1851607fca9c40918f2a1622009c559097a04540098a6b13ee0cb42f9829b0d2204bc88b401393ee004c04880d1145a12f40088b3913020cdc0cc869114f1034625e8011019e2ccc068859703922cb2068cb3913020cdc0cc86910ab24ff43d588351d91033e33e89950412462c312835707ea04d4a99802c81230e0c009c33b002629ac4fb81dd01220a7c3488917097a004459c92bd11a9024619d801314d607740a089f7145a0a6425e8011167213942fa83ed0d220ccc17595e9106e20d441d87b30eee1c8415b92c1032a10442068091166618bc1b84091811e080c302908480272a7c009882f13ee1564109818880270504009855d13ee065c2ad803303ba08442ac900d153e0fb447880cf0312139419682131d9a40d441b81310266119c04840cf91e227dc0a081dd00262a7c7be855d032e156c019829b04221a442ac85490d960344067866508ce11a426284bf03120fb414d832d04260c3c41b81fd01231ecc38b840d08221ccc0588090819f23c41f6900d097a197408a84e50426133441b813102661ecc2068411079e02c406792f281a323c44fb814103ba004c54f83ed201a15740cb855b00660a6c10886910ab2152436584bd08ca045433284e5042611fc266883706f204c409987b30e2e1034208873301624bca067c7330f5e1c5c1bc842d0af60eb2009ca9f043a403407581fb03fa17242e089f705361a442ac88f111da0624272832d042620dc41a90830eee158c15e82b70712044400980d1019e1332009c01325ed062625e811481d727dc2ac84bd067603ac417821481d7062419d85f507da23b4478846908ce27dc14d81410d2215642a486cb097a3df43ff811509ca0cb452986e3061e20d40998777146e0af40f0811101d61cfc39787150e5a15e416181b8831327dc14d86910a921b2c10e81890cc908764fb8559097a20bc54f8215822a084e272832d0d19062654f8697028215642a486cb097a0fb42fa87ff0aee062408ac115167106262fa86cb0a920fb43ff861313ee403414d81410b2a1a442ac84e5065a1a342668669106e20d4098813321061ddc2b182bd056e23c45968389022203ac2c6873f0366062438a41dd8ab21dac54f81410b2a27dc34884bd1302004459c8199066e13948a888350eee47443cf8a2c8283050454f41798a0a56620a0c14113ee12f42ac8115167217ac34884e52a9620dc3e19473158d05064fb8691067617d40a08b3909ca243c19986e3106e420c9fe81950676139419986e3105e2ccc4c0833b09ca12f4268833905164fb20a0c559097a045600880390ed5004608a814100222ccc4f893cd069e2cbc34c82f30d16462442187770f6200e417f86bd12f62c7c49f8331164e21cc0e48a2680230504280833d00721c24242938f05f628e4008898113ee0cc4279951680230cf49c785010e1212142788a3905f62c0c1f4803902821b2c28f8eb7180600444ea892f134e187c896884110921c84a6e821d042900462788039066225f44a189650d160a641a6801105da187c740831112e2127c07987bb180e12549db83a124de0cea0a0c1150e0627c401c897b06620cf459782f306b64e3c17d9493144d045601c803d807a1c14242850106b6082419e91850636404c096866f09da4edc0a083ed0576110c112403d807a)) (q (ReplayFast.packedGroup 6 0x4a42006c5170df6146437f853d0a72002438387050a4a02a40068043068202d2006c6ff001a010e0968b3500c62bfc8e289f5158a1a7419285c707de05e2006c211068e02d400691df04721022006c15b269e010c5fd8063025e314c04a8407001a1cda054c517015204bc03140b5a8b212ca054c329068e145c28c84ed0d6202a459780b5018220bc7be8b2306162b5459d8663052e0af435a8b4a8183145c154868706520d1c35886d110661b747be85e90f2a177c20182e105d20daa05ac3471b7502a619480a90bda0ca499b80ab95860c3c03140a9905e2c8c03140098e0e02a400482e9127602ac28c829f06b645dc37d829f22fa52c414f917d217e2c4c8bf40aba89e02a651c8008803b03dc0f0801d197d0026004853d16224052041c62b1fc1002605580a90012020ca1c949f015f513c25a40ab80120d6c38386fb04123f8413c81e5015645f405780b51eaa16ba05ac2a701e102be7aa957f02b502ae004835b0a32020c6628e1f015645fc05740ab86b6020c70f8009198a1bec10482791fc2146438385af015602be0b88d66815712d419c840c8013527c0548009289e12d4383835b001248848098323293e020c38280ab0a8e10ec93c80ad15f22bec57f8afd13ce185454240ad85da362c6c784791b0d02aea27949f0e0e0004597849f0e0a289c4f88afb01121dec8ad4009810614d4a4f80a921a201a48bf8d4700d601b429c91df21a60b5c104835b0c560214a1186f70e0e1494055882306f6089c1e58e291f72315c0048e20815724ec16b80ab03961f5416b8e291ace388c7128c571c4e11f4017840700162a3c0ec93a7084502ae94e87c5029a16d46b38d271f72394401b40a9a93e020c1ad918b22fa554c053ce751c3d020e17d91b1053e020c868917c81071c1c041903118021bec1ad8fe08107522c17d40819b6e01f6662816d1c5501ce6e48d7f1d3501560b4816d1961014e6ea8cf102ca363a028cdd32b063b6a00fc01f015e02b200fc05500e6007c11c8e190156477c66a401f80aa01cc04e8211003e38240548e6b00a2014c5e98e3700fa052c69a80831c3208dc11e825b1c021fac04082b323d20682041ce37003e020c704407d9c6e007c704807d1c32020e0558cd504d2020a03ec01f1c12096412b810280ab015400f8e0900fa33540558ecb1c3101f600f8e0900e62f4c03e408386c63902040c5590aba38b47254055815e335405586511c31007e0578cd50156386403980a717a6015405a86490c820a3414580832662020417293850322113c1038e41019a007a05ac0af19aa02ac70c807300aa02d40608e4b277a01cc0548e6b1c02055c0cf40c180e6029c3614055815e33540558e1900e6029c5e980550182392c20d83db0d860a2c1ee40c1815e33540558e190ca202bc66a80ab1c32015405a8053018206dc3b1875300e602a473580a717a6031c72a821d11ca0ff42ac855d175a4ed470040c787aa117420a859b177903060578cd50156386403981831c0208dc5b04055815e33540558e1903e201cc0548e6b014e18940608e550d86392c02a922d0302060c48e8e0080ab1d8c3a9837500e602a47358055177a0e3c11b855d1c0103063148625018e398c02880a707aa235c1da83b91f323edc725837308ea149478b40b5815e33540558e19015201440538575269a0f5406088d704be18941da83b91f32392c7208fb700560dcc23a8525019a0ff40768113016903b67258cd50156386403980a91cd638ac00f8211046e08e41448e011c6e03bc9d8401f9c9601cc0548e6b277638042ae801e818315d4054934d27aa0f540578cd5015638640398e6b00a201545e987bf0182009410583b70b4e167423a852516c238ac49f93bd1c02055c00f932105820b143af8d750f42122473186b90951007e7008157003d03060578cd5015638642ba80a9269a4f540398bd30f7e0f5473580a701824e14172841d1c96081c12982291c82468c700855d019a007c5de8156819b0b0c0768e2b03e2013205ac7a71cc502be8ef807380e6317c0e98261015d01ce62f80b500e6074c05780cd0d5e097438040cd815202bc62f81d30162397405a8073019a153c12c8e0928c2046c93c934d1651046e73586b91c56097479e82fa80e702bc62f81d30236096470480b11cba2d84715825d1c820b0c02994291c02060c0da87670f420954130941300e6033429280a91cd601445e9854f0e1a1ae483d8fe31c96104c1cf411b80721c32066cc5f03a602c472e80cd016a02bc5e9849908b1033662f80b11cba02bc3288c5f016239746de80ae816b02bc62f80b10ca23972054c483019a02a495d80ae81530334054848317a602d4720811b1c3202ac0dc8cd482374cc4231841d032102d60548483072a120c325848307c638640558cd501520d0c0f980b517a601f470480ed019a473c1fe8c051c9601542c38e550b6e0dd42ac838d0f521d748da85750b6901f603e826b04ca0b92066c0a909062f4c0668e19015e02ac66a81b91c82046c0f9c1f5155106e603e826d04ce0b920abce011c560ab485981571c6d046e06680af1c3202ac66a80a9090601f49c291cf1c9611441fe83e300aa014c5e980b50b6a16dc2ba86290ab20b941328e0901da06e43b18753072103b616382c31aea046c71540cd81520e5424140a98906) (ReplayFast.packedGroup 6 0x1a6c05f40f782ae03da0bcc1251d6503de01c80f714d621fc4c04113864a04bc0894131840e54ca089c34717c903de17980f7021a055c1988039129903de27f95948183293c19289d4814f0454561403d96fe3204763403b8e1200ec01e80a6817f167c09840958cc2202201ec03902ae00f401d8009130229ac13f834724a227da01ec03b00122cda01dc03b017e1c24597809504fe00f4191834f1eda44b205fc03b017e2ee401e40bf80761c24597803d00ca0d2419186171511010e9368515007f02fc021403d807600e44be803d276e19b401d8709165e27cc95a861704fe41dc198803f22420304a06884521061db43e18fe7087603dca768a3481ef06647af947b044103064f98b2f20ee53b4518403f8e1200ec597803d0c1a028401c89f3069e4ad453d80f714ea00fcaa383f32b5614e421080c1108903de4f99077142e185ca068845210611a44df403d869e1c2495a803b165e025407b8aad007a292c3c389f2807b00ec3848b2f007200f207bc70900762cbc01c80f7007b067401e40f78e1200ec597809507fe09fc01c92b510ba0d3c384803b165e185c01f94990cb5025601d8065807225f201fc51314b100ee01c803b0e1205e401f809512a64ad44bb8699271e251c1a6893900ca1654ac6881d1e8e03da032c34d0d32019442180f79fd2187c4b6406585320d3417891a913321a2434c86c90efe1ec40328a4514fe456c23b8986812b1c2404a803b807205e495a803f12ee03dc1a787890076044a07bc34f01ed05e6191803f067a06040bc8183030a064401c894083230bcc944834d1e91061601c892a83070cf40c08179007e00242b6810d007224a20c0c03f0e12025401c895282f300e419e8323007e044c01f8699069e4abc42187770f6224bc179868b2b1a52142ca8fe32402065484e8a62822725dc42e86890b421fd41a792af248248e435d86c1108a2104141828105e6420c7b1892b109a15843938755101a066c0c2830880774abc424872110861ec442287fd21060b0434c86890bd6168492092390d760bd4ac6856104f60a0c1e688c30076523c49b40f7a482090c3604061aaba49740e283b0807f055c384803f0226002413e403f801203dc178806120ee0d343608323256a00fc0abc19d002103de1a7827f01ee044c95792411092289439092b506460da417982ff134103de08980090ada0d240fc81570c2e09fc9579241108a289407b92b482af00242b681130e12289a089c17929da044c384834f02ae400c17983311e9105e6a7681130e12055c04a834f0d32298c90085952b1a20747a39189281e0e4a0abc0951379046e1798df28227044c95a833d02264ad42f8827f0c2e1a641a792af0dda21142ca859f01ee07e411641138be209fc30b8699001253b4089803f05e60cc4345926110de0d24234403f937600fc20c411384fe0d3c92040f78be20c8c11140f1a69e056a077c50b06a903b603185090a162b1a072cb9115b2142c57940e18e1a002438940cda53610d406382c9059a4c7c8c1941d05cd031e216857f0d06082c01640c1870e205205fc6810542038414a40a9875e2d52003c0070a2a11ac00485450a7e3e0493693f3017e036c14a90c501521944a44835f0379001e28a80070182151c9918fbc818314544f58fbc800f001c06080090e1a06741af40c1800e1c1ca44835e815702dc9c68232800f001c1a78009068e0d2ca448a18800f001c9368515271a3e042e99489029207f45b28543272d001e00385150a8e12bc055936921ca07d40608f812a3a3a2c5138b2f19a63902060c0071f023a2c05ac34b144d02aea8e948916de0d3c51c8e1e800f1454933862d015649b4a448f81037604ec2e985e50bb203040638547095a12bc1be80092b3600e41af945f05f6001c8698b810dca126ca1186db038a3d642b9945b28720bf405a86c4800f02ac28a926724da522406080c70a8e12bc004959b28be0d7c01c862d000e4ad45af8b931c22477c0f740078156145406080c70a8e49b47c0852524ce52240dd84ad0012566c1af837d029e48c49f9862d076a001c06640c9849203240d1804c819b18b42d684df074d031e0558f810ba649b431681490a8621849cb870c818302ac316851524ce03040be85411f6e1252060c51501564fcc29f80bf8a2a11acaab849515a2151a05ac43f13c502ae31680a98a2a499c93689eb264621447cf40a780122cca04ac0090e1a02fc18280e480871adc335400d9d6e1bfc7574009801a00243838705012a0d9c04a800d0e0e1c140538a271456010c4d340a7812a002438387052a422da4a908b31068a0bc45bc89f500c604bc89f878b0f621fbc59580892909025600680090e0e1c145978a2914ce2cd404a834b053a17b4053851901563ef4096889721fd029e3838705166a00245338b2f0c56029c3568ac3061e018c28b93f3066e071418040a796521c1c382800d14522bf407a8b350012299c5978ac3061e143c1d280630a2e4fcc1dd83012bae369a04aca6706522cd2006c00d289d010e9018347064a20ec3908f5c801b1c1438380090a7214f437f800d0086145c28c84ed0d6229a45328a671dbe26d45278a5b05c602d4179824b03160d045318385221e280c0e0934f2372029a021c5170a3213b40968a6914ca018c5278a5b00ae130c41783ef201a)))) (q (q (q (ReplayFast.packedGroup 6 0x44bf413b800229a2099c0010d29037e79d81e70325017602e95e301be0c841fb83f902630a9c01640f79de63bec2038c8681e7477ca2040e19dce3b8c2968ee481ab0f3c1e883c4819b0a84a4840478542011a064d0c504a21164064820b0da61da2064d0c504a2116428f820b0c8a006a063c001134e26d44f9952113e902fe2078886816b057c06a8162814f2aec09140a18002055a04ac0011b7d022e347829b220901960e18e0280770d3c03285130c3e022c01d809180020382045c5151f7a04b4003846b0d6e125c0798e590de50196000948916ca0d3c01c8ac313aa0bccad0403b8002001c02186951f0217942e985150376009c7de948924ce12bc256942d0a8614fc01d816323be01945c08e8b0aca51fa032c291019100ee0008341029e069c1488d28807300045624017802e00e4635821718cd00e610f821b1cd9005e73d8e9f04323212008c00101ea28fa000c065012a000404889f68003000400880170002018c01d84850e0600e404540958002018cace80948117022c4f840958002004400b4039864e13cc01c4091817e2cda01ccb230121005e53380bf1369000601d8485012a1c0c00b80952a0200ec2588017012a02844f980b5033a540400080a7094200e4aa38f6f0dfe38f40a38180814f27ec4eb80cd136d00e600b8095014227cc25084f92a020fcc306819d016a00e41ae8fa104de052437f8e62807338f478481550301000600b8095014227cca808039016a00ec496893109fa128438189390882000415c86ef06ba24a2050c095007202d405f897d017e067419880a114b21c0c0638b2e814302fc14d81410e062cba04ac01700765434096819d007202d405080bf014e02544ed8935167a2822053c0a1014e02fc01c892e814f029c27f910b10823d8c05f801700765434096819d016a0c344da40a7817e27da050cb3700762c5c4f980172a1a04ec09b860d033a00e405a84ff014e25bc52c83310bc202841c08a1f165e186c3f08aeb03763cfc1d88520814f00ec4f980172a1a04b40ce80b52b2221047b1918d14cd005e0ce8039002e03dc05f870315362cdc4be80a714cd03de00b870301ed0456205833a81ef005c0ce8039136a24bc316804b13aa04544fb4017802e00ec388408b817e2cba00bc0f7007611640ce8039016a005c59780bf140a24e44de8c15144e513ca92835d162a27ec89b8132802f067400b80950262022c13b89b0826309dc525409580762c5c05f89b8802f03dc05a803b0d9a019419381f904fe17c400b8b17017e276c4e586190f8e0fac04a40178be209fc0a08589002e0a6c3cd89f30f8650545cd863713be52a44d24065807224bc05f806481ef00ec4e280bf1519033619380c78c32110413f8fe70f3a204a05ac185032a00e438180b5007603dc28d818506861b3c1a3834b04ee18ac0cd80bf162e2cbc50b8a4b02621ac43068693019a4a6c81880c6833718ac13b803b0d9e26dc4f989bd136624ac4dc89a11362128444a800104fe1ac430689bb06561b9494d80c6830b0cf407bc03b090a00e40ce92b5032a1c0c07b80bf165e0d2c1a3813081ef00ec0c28f6f033a06543818459016a146c258848501ee27146e083071de5061605a92b509a60d1c07b80bf068e0d2c01d8b17033a0614381823f165e04c650b8a7b14b22554234869103320d4207bd2b5016a00ec0ce89bb1372066c4d9851b0e0626dc4de889513e502d605a8703068606740dd94050046189409840b580761c4405a803b06861214aa3845900723f54a8e84b112b24e049c69593122902d619e80b503420d0ca02862b29f902d619e85d903420d0c01d94050e0249ec339870309b239240a480f712b2000405a41a1a89e0cf40ca419f8bca17641fc83f72a660b243de84730aa106560ca819b869e0d1c4e14195817e06120c0c60d0076060428e4185869e0d1c541417989ce012a0abc62d01c1050644090870b11019e17e8e0b00ce048a07cc5950b3208b207bc03b090902fe01d808b090900fe245803f284d022e17980f7017e055c01c808b02f218b401d95010a3621847de80f92a3a1164a1f8443028105e603180110226253413f85f1030a1e6c3e18b9b149d022e01c80bf02ae18b407b803b011644e487686e7045e1bfc71584f3007643b401c822b1726018c2949331271503e6a80833a817f055c34582f3017e128434e8f4f104a20a48418721030a00e407c817906464ad442e89770b421584155819d00c61b2c232860a82f303e407b815700020bcc05f84a1067a00ec0bc8e3281f3055c17980bf1e9e20a439080f9094213e434e81bf088200e40c2894a81f30c9407c40bf8072066c0ce82f302ae03dc34580bf129e0a6c192834706d61e6c3cc87970f861ec47b19485061226140fb85c10b8a2abc0ca835d27c502fe179815701ee1a2c43f827f0be21fcc0c280bf14de1e6453187b10c4e1ab4a84859506d9066e179815701ee1a2c0088039033e21fc13f85f1033602fc3568a62833f260c089894e83371a2c43f827f0be21fcc0c28a6d017e29bc3cd87990f2e13cc53187c30f62400431395090b2a563431986370caa19742e1852d098d065650a887f1289064627984e10e46423a0c2c33104fe0dc20c1cd67198a05c470f415781ee1c0c0ab4181a09e530a0abc03912f621fc0ab8a64817f) (ReplayFast.packedGroup 6 0xf4c04843c5a04e02421dcc44d01210ede4cd80908767531404843b1900202421d7c42701210e9e9a28090874b39f4048439f886602421cace7701210e4e745809087233154048438f9ce602421c6c7e101210e2e3e78090870b416404843818c7a02421bbcd0d01210dd61f8809086e7159c048436f8cfa02421b6c77301210da64358090802b00540484367abfa02421b1c56b01210d869e8809086ab572c0484221844202421a9c81901210d469318090869b55ac0484345aade02421a0c5e7012109161228090867b530404843378b9e024219ac5b30121061e0c3809086674e8c048432fa1160242196d05b01210cae2d280908653193404843278c960242187c64901210c3632380908617191404843098c860242183c63f01210c0631d809085ff189404842fd8c46024217ac60501210bb6301809085d717fc048428b85160242173c65101210b96228809085c7115c04842a588aa02420ccc6530121004600881991af10a564ee829482630a9409842e187164e3471a42dd801e1322162c20705890b360048b00844f00244fb419b844e066a135c17504d50a5e2708296819314e406442c98012072a014c6b70051020e1ad808283eb003c99b412983ea04a20ebc1d706bd0b1e17785a2858b008ca9942c3868e3d7215ec35305390ae68ef8c16855338bc66381771c6d0a3e52084848507016433e4281a4421abc23641f985a610120e2c269230906860079190833307e40dc81990341066e0cd819d09c2071212cc6250daa473c041828f0c8e1c620c2cebd079a3aea062c5432271012e062804b0309093616b93a90b09090e1268094845346c405240b5816a08ba10fc9e71602043452d421d801e324a10bc25905b908062f2900e83d3277401641c7865e157a0d7c13d00b9062e7e1837d080103d62f280270056459c2b281e880af17642f286b7093a125c25690c3038e57d2025c21f045100b6016834f001e25f4ad082f3125d00b6025802d1301012e031805713020d3c007804b12f62aac4be404b8a160d3c00787d3129a01ec31680f509ca012c4be84510d0e470c14087b10c06189406786c7128503d6007882112c901ee242805700c6085c00784f3051a210432f898080af003c02b8009042e03d403d84850992253203dc07b1286121402b800f09e6062c39094d705e225f203dc057001e182424284ed051a1f8c2978965242e003c30484ed1926033c03d40f5835e121407a809300ae13cc007828d0fc614c449c8441125906be02b81af0bda128c4a641af801e254c264899083171f6441d81ae81eb08044a14093801e08748a7405780c600b60169525005a513c02b8243036a149400786ff129a0d1c7179137242e3b92016c24300ae003c4a182b9005a024c15e84f9036a38da049c2b908d644444a18057005a090c00781b51c6e13f41548cd7125900b615c824300ae149407a846b0d5e54d40558fbd026e27ac727802d239612741eb891901260ed207ac2b91286090c02b800f23320af427c80f51b32052494a828309ce062a15cc9430486003c28d81b50dfe0ae41a591991b2203d415ec94f2a422bf215cc34b1c5d090e09e835b00b9087641d87212bb9015e0048484801f0cd40078333125d003e00782b900c5003e02b8243043a003c1ec80ee84870ccc4fb80090439087e06284e51315087610882c305720ccc19a821d048627cc113821f057a4512121c2c30675087616182b900ae0ccc191820329de089c17d82c5063a04b4121821d13460d2c75f421d80ae0a1410e84ed066627cc34382b90586089c836882f201a3e4c4fe833313e61a1c83688390e3e0ae47bc89d884870ccc15c82c3044e27cc4d589ff048645147e68296858b0d6c02b42c380ae0ccc19a8383125d089e11384e509ce27f2149c29320d10af641c95a912590ae602b832301950ab6afb8062803311bc02c80188557138c03142a984ee2522111c223045d015669b805508550a8685590f105d50a7621b8841065a46f48218f60852f0fb4ad242959ece27ca148c28513c10a36800871d035d08060048b49271d035663780d504023cca142c009090a1abc25886f90dee19d4142862b041253a40a4895901464ea413a42858cea45f2141c4f925150a0634c88351086442499b427f84ee0cea021c043000d09f629e827d1b5636946d8427d84fa3ce42408f2484fb369489840298052008407e82e0837b4d8c0439026802300440de426f8e6e0f3c776426b82e63322132c6250bfe10d212fc5b126c5096ead7806284af053409080d882530f94094804c8497332c72540e58cfa0d7a000c00101c909260008444848700041d9423f80022d9211ec001217508e60008376846f000474e423380023a32115c0011d45031600080c48113000404440a38002028a114c0010509089e0008d3e8447000461240d38002034a110c0012af9087e000950a843b0004a8d4217800248da108c0010e1d07e60008b5a83e7000451941ef80022b3a0f3c001156507960008a8083c300044e041d980022d3a0e9c0011699072e0008b38838b000450341c180022d720dfc001147506f60008b44837300044cf41b780022b620dac0010681068e00089ac83430004508419d800228020cdc00113a10656000898c830b00044c9418180022cd20afc0011455055e00089f48283)) (q (ReplayFast.packedGroup 6 0xecc86990d1010e46c47434037890a053c0a693a905ce0c9c64c82030f9216146958e9107a2077c1a380371ad5028e242803f001a146c022807d047e358c37f93a905ce08941d4822280fb04f4022c00d008a1bfc02e4045801a146c276803f0dfe1214022807d23be091404380f11ae1021e11b8ea7043a3982022c485001a1bfc28d80ab09da00fc3689381008a372c8ef80b726c64304122833502fe0094011808700e20f7400d839705d60c340d5823f036a091c05180af046d028e6c083651d65011600684850dfe146c276803f05fa028c67d8c73008902be2428ea71cc20a3c64940ab890a02ac092807c8157003417d86ff015e23bc12280c90a3600fc368819f231646c405290c1004a006c1ee932f05d60c342e6838903f202ac3a340af810e08a2055c12102b101f6006851b09da00fc17e807d19a2028e11b8ea7001e324c73082ed03a901f637f800c80931cd40da400da89e0bf400680490146121401f86d10156548c51c82fb0ba636dc295881700f902ae17e800d0092028c94a8485007e02ac46891b3020a35ec51c852a815700340248485007e136c8628958814749ec79e81cd08be040a024c00d007e136426d92951f7a11cc1fc9283090a4d8c02a822b0092357465d81731be101260248dad02da32ba024c16502d2344a006c03f05fa00343808285015e02ac024938d047e07f2024c48512b237ec6b280a3009102ae242814912b24ea400fc1dd03f500360dd8207003e4e040068957226623bc1678d44801b007c057813d026e03cc0a481bb270205140688485007e0bf4368823f01fe154c26a80ab024e0d0c37c80cd14720032093c2b1289e031a07fc23f0ba60bac17a84d703621a04a2b82b113e637040ab89ed054227ba079c1bb05fa490c10383371af5007e05780d1090a00fc3688959014608144ac830b064e205c118945b287608dc0ef83d10a4e003c00f8d751c6e00dc0a69432815f02bc068c03f10c20344034944f1f3d0346068803f10c2036c17e927b08d6536c1ae80ff00e23dc41fc80612185034601f88610e9612141938958807f12c49a0803f02520f949e1811d024e146c068952321822342068c51b08d61abc24e82fd24f61b4407984d7029e430c0dd832b01a209ca079c3290612146c17e927b01e6006c133824e81e7430409e8404807f12c428d82fd24f61abc9a086d104260cdc89c824905020a4c1fc837d08b60e4c09e8b93026e08fc0a5809f04c603cc099803e85274e2c258428189623dc49a0814f062e12c4235837d08b606d41c981bb046a0344a46827382661542124c4b10a363ef2121c3e30369084e258851b08d6179426b4159847e06d415c815882df06d45af411f82b637f4a2240f381e6058a068c313031e03440da41098646461412140ed803a03b46f3810923be09ca084c0ed039a007405b83f51d12318c08482110a4a0a4c78383cd1bce02c4203934b0e6e1dc4050844a81db073400e81090526047c0b48bab01da0ca41808309086a4d8a08fc01d039a02dc6048d5b02de018a084c1cd003a02dc6318009241a05fc0848071023e356c6f38de30502347c293847b17e241f44b483cd1bbe3a146f041098012073400e80b718c648340bf8109042609240b48d9d0872366a124c00918c63a2421c8f068427002412441098012073400e80b7241a05fc0388281023e04244778c6305523a246d08f0d1d82084c1e886b9274a00143a48f030f423a14255852d1e0d0aa60b48d9d0a4e1212076c1cd003a02dc6ad8de11bd20f3c07683f50012378c0bf8f91023e373c68f86b9075903b600e81cd016e302407642938a8a08420b7c16f0982318a139cc4f02ce32320c9d18b0412064a135cd57196d096e18583da82d733c4760816b1ba907761f781dc8407575471e41dd84d635aa00ec1dd003907ee6a58e4082ef05d40c98e1f02ee33120c9c9eb2b0244a20bac4ed03f605dc0ba8ca481df112470f408f882e5724291408984060ce414982f50112023c860801a811f02241458082801b003467381731c3a44a46c14089839e0fdc1c18339040602240c98181011e496c1a1800f01de0f7c4178f472b222b5a047c1cf011206041c1819306720b62044c08f07ee1a6404483830672080c36a828b05fe0d849c78a39069e0aa428586f11086057c0ab877f0f6229fc35e81b30b2a09cc1e583e2811f0fdc34c81cf0672096c04482ad106a1ec441b87b306c24e3c0478a390d7a16541f1843b23ae018a1fbc1cb0672096c0e7806309ca3e0c16cca3905f6003c75a42a9839e018a12dc3830675064e12d818081670fdc1f985e502c605745af91df026e134c059806928820aa49918c2305b2064a202c23f288110060ae80db283d0e861d08238844b100471741fd83fa08946cc817119f110069428d6887ff0d7c1f8c2db01210fbe135817719410fb66c18dcd02ca339a16ac057026506b60da81ac833f1ac41ae828b03fe1b4c19a82ff070a0bd41db819923be236c0cf82d507a90d461ed8350812355b4048425984b20242141c283012106f60de809084cb099404843eb9cd20242072c0e501210a4e1498090819f033c04843e3885202421eec4610121006e00d809087b7114c0484197832e02421ecd4c701210f5eac7809087ab54e404840eb81d60242068c0d101210f4ea6580908797) (ReplayFast.packedGroup 6 0xbac02b855303324db48ef83d70119017621281b0808b0254104805b06364e3c17d8a39006a516412e8269026a04e414191cf008a094412685351a8e38147068c5b18ae389471381d1005e086c3b04045803628e417d804b1842383462b821b008a142c499819480b7025401a94590632025449e938f05f600d41178051861a0bba01ac095271e0bec51c805b00964e3488a81c5230a0a9c894801b245e0974153853d0a8615141418051235a473c1d080731baa3b5476c8d8f1d1e320c10d810f079a00d202dc2110097012c02d938d00960254004805b024a04d409c8005271e0a44a74808313d60ca403c80610a39016e20f8094809702540048005271e065c17d8a391c52066c198804a80b30024176808e80af0bac1a8404d8a2a001a023c38b0021010e1d9801080770bfc14581d70659004601d800f000e13b4008851528220d3c37888410e3a0cec2fc88970db900ee0c08011000e13b428a9411069e1bc4424872102ae3d7400dc32300350046008803b000e00a629c83e28023010c09e805b0012011401d80070a2a011c26e80290cda11cc02691cf02b6039c9a7825701b201c4034837f014a0d8c01195112a9e27dc4d7801114160a64516404d808604f4023802909ba002459b8007009a14e419d823b13ee0dfc17992e11cdd0136021813d008e137402e80070a2a0d5c5514047808600ec1fc85d3027a017400385150da6002429c853d0726047c5f082ef269e39bc1ab89ae808700240218045805a06e2021c23f235e0b2429b86dd105e3df4535947713ed00ee2ca80070a2a145c5808b370d3a0cec0e5811113ed00a629e80068037032c11f40078da6006c0dd817d02f64fcc01180090086011c022800708d61adc17b8f811f7a08fc01481330ba605240a380f5073e062c2b781a507c2061c18184ad006e0cec07b867f0d7200ec59b404780360f640a39294808b006c2a181bb004e4a0c021800900464d8c9f9817b047e01140a481b509b20074339835f00ca011c181404583fa0d7c94c83bb1096087c57e4043803606ec0119363004e05ec0be9489039e04f4a87807501864a0c04f85430a8a010c51c80df006e44041de80ad156d010e09e813f09b500a60218f81037611ac16a80068037006c7c085e500864fcca4481bb0012499c00386b708d604cc02b80fb1f9200a42a384ad008a01347e88059034e0a2404d83d480b308fc2f281b502c62e0405991df07fe2a2a022c06b008e05ba014c0070a7e0ee200dc1bb0046006c0148045014a01b405d84b70a8d011600d81bb11a2007c09e805928fe011202cc01b0376063c36d88d1027a50ec00f802927e608fc0229441036a053ca008047046a312c10083a3073a0454125404580120d7a014c1bb004601a405288d1027a002400f820706be08fc0e1944101220a2c0da401b8376081c01381070036008c0808069014a509c2a382db05ce024200dc1bb004e026408340198012005e2428039000a005c00c815702260bcc0c0401985fa0d1c36881b703e606740ec835d064a21fc179819506d60bd4145836d068a0edc3cd819903a606cc3fe85950c3a160200bc2fd000a00e41a383050da2003c16e80450d620d74a2784ed0a3a019c1748029002e006417984371a822b5c5f38aa08033276464989c8802f513c28e82fd06ba0b14358800f0da20bb400c8059003601ec0da820b1c5e4d8c6dc93811bf206a407d8c73017a005a033c2c505ba003c1a3831106d627643cb8c931826272400c807a808b0b7451c8311135100e60028039001e12140228067050e01f43cb828d00c501f6007834306d614ec033c343001e02241ac807b1472402414a4045890a011403e806709da0a44143407d85fa1b44044835304ee285c19d86b11e7a006428e4067808a27cc01c848505fa01ec7b3882f201a019c1768a6704120dbc1cd83e90642033c09684b91461019e02289f30072121403d8f6710761c842fd800f1a8220c478e827f002a462c9c7825903c60524afd8dff029a09ec3c28d32808b00e424280a105fa011479e84ed00ce02248c5807b025a2774067882f201a05e404b806280cf0bf40228f3d0a3a13b416286b10072121436882770676006403d89dd0bf620dc41a883b21061ec43908067136a298407c85f680cf0bb4007833d14c61a6c033843b00fa16540cc827b0a1a0dc203ed58d1369019e660806280330a2c0ff83b701d611c400c8fdd07c6159407182a301fa035a022c039142628e417d800f05fa1b440448209002a01ec0f189dd10761c841b8827b04ea477c614936304be009413283af06160e7401b4039890a04ec01c8087008a068c0ce918b025a019c270807c810f06fc0ec918b019e04b40f38d4100fb15a414b404580c602240af8141008a019e067833a808b0cc4179868b09c210f42fe8f7903221f9c3f287ed0cc61ecc3bb8721056e446c10c8370807f101c7584037807a0cea006c33503690016004800d008a146c01f807d006e19dc0a48147000a1bfc0698485076608fc17080e1068e08ca002c00d008a00dc09281470292146c33b814500fa00fc11f86ff090a3a8427680871d220e941d9834722020c9c7758d431b2200147704037808a003428d807d01461bfc01b917f00d206d4868832c806f003437f8485008a00fc28d807d0146053c276803700ce))) (q (q (ReplayFast.packedGroup 6 0x4c51c82fb0002014c0be82ff04ba477c0498199006e0bac05280250739014e120801c8043004c0008242803b006c0098a3905f6000400e8017000e021c104802119e233bc10a8cb6804301cc0508081004244a406e831f02aa014c0b68ed51db63b7464189d3079e2fe41e3935480a701cc0508dd318a237446eb80b1080e09bc9c1402180a605b4135401d80e6028400d801314720bec0008097010e02240108147028a27ac60d83bf00ba007476a8edd1906274c1e78bf9078e4e0a02ec0730142311c0008ced19e631146528c9b079e02c4203810b0566112c66c87c103c61cac66d401d93d605cc6c484310039008600b94cd0a8d00760a389eb1836313439d93828037004c000801b07d6005c00e80010026006c0038a3905f6477c1c8833b007a0ddc030817d26c60fd40de802107c604240f1805d04e212540a983c914ed01860e6915502b5007600b801b002628e417d8001271a151c00e813523be3f4c1c880ef06762fe4641401d80260bec00083e3036a08ba00dc01b0026007486980130036007405c91df218240cc130802100ba03b41d8809080bb4554894815a803b005c039800714720bec030810302d600740be83f502ee0f248aa809100b9018651c82fb002e01840ba89eb2646151a030ccf11d8205c46c789eb1c55006e0098001071e082400d405d88ea34f46e78ebd030a4c9a00dc2550bca176c2f18049012228e417d8ec11d7633a475784310181004e00b8539002e004c17282fb1472006c02e807f0112053c0304065801e00ca030c017000e0b8c868806d2871017600b8539002e001c00982e506760b8c51c82fb00660b9c86894390152025c1e187b68073005c17286d501120e02009c01b002628e417d808705fe096c00b80890daa0b94737808122aa12340ad87a526620bac26e806b0922020a00dc545002d004e00b854514720bec00981cd22aa090404040138a72005a004c12b002d00060008071002e000400d804d00121a94350801303b206fc0e081c903ca01843e9401380121a84000801b0b2a004c044834f005a3d9c41b882f21063d1c2fb80392b5a2bac1958ae48073005c02694b48027005c000801b009a004c53a8ad70692144c14e4013801e00040574009802e000400d804d0012004c533800f0115004e3478089069e00b47b39507105e187c7a3940f15ad00260c0800180361654004807b17da20747a3834f002e01ec02680012311002600b82f30b2a003c004869917da01f440f881d06761c747a382e503d207d4887809d0b7217647f4828b06860dcc02e4009802e006c0268063001200e4032832b0a12004a032c69b0a12023201cc0170012006c0268063001e1654088958d0676207c172871d03d207d48c890ab011202742dd84bf05760ca403c4009802e006c02680630136005c2ca801b009a018c004833b065600e2004c00f09ca044432e80088073005c1728039103e1c741a681e88073563434d80388037005c032859501320044003801b07a60d542768afd070e02ec03d81e918f220d403a87b10656023a04cc0650b2a02dc03d809903de187c08d8afc811f2fb4047958c816f0f2400b800f00ca165457e82f3016e0b32032c065002e0cec00880330d1e030c00b801100660cec2ca80710d3a0442061d05700c5019618084750b2a030c03d8033047a1a8c19b81f7088e0d3c378884310821ec47b18bd900c9030e19483270b2a030c038869d001e563440f88290e3a1c840f490ab05860e0c04e807986e601e2061c68f06520c9c2ca8511057a003c05d902510821c7488690ab005a0e0c04e837314f502ee05d910a817b025404881b51d5d02ee8d38bec816f1a1c0a88de5103e16e493840678d3200cc14a882f1e8e0d3ca07959113b100ce0ab80b7011205040c0800100f60cc41799594806300c40198066816f04ec0ab807b021a0c9403d87d303b102ce81d853d00a902be3e98a66811f1a6c047407d8d0e04647a940738a4a005a00fc01f0806040a009c07d002601ca056d1df029e0892055c37507d500eea1e83e6800b001401d40a3800a0392000c0050001027e0028410813700140c44013800a004a04cc0050471025e0029118812700141104091800a5012047c005168502360028aee810f00141af4083800a148a03ec00515b501ee00281ca80f3001453e4075800a2d02039c00515d101c60028b36809700145354039800a2cb200cc2cf0121005e0028210802b50ec0a48054801346047e69034800b002400282c1002d001600c8015000a022409d806302be06041788113018d00560048017009600640c0869f05e20d2c0ab803929ae1e643bf960503660d6c00a404b803204ec0c08c15028100660048485003201c201cc323009500660398019060a001415580091586003c0d0883b0e4255ec01c401980ea2b0c03a8a4f2a42006203ac07100e701cc27e800f051a1e5cabd801880e700140314071800a0aac00c809313e501b68aa840080d71b540ae831304e501a603187d31369019e15a8659057d01960f28bed03c101864f9832503c901760ff92c51fb9016e44b89cd0059015e192800f011204ea022c00f02ae0cc40a0402b8096084404a938f0056477c054402b812a00d4a2c813904a20254104805b063609a449e803528b209740508045041a00ac136801b00ba) (ReplayFast.packedGroup 5 0x4c00083e3002a003400c81b5012a005c71a817b205d006636a80508027005c006801503e20b8c152830f00324ea41ed828b036a004a00cc017002a0034152805f05c610bc172903b02460a2c5af831702dd005600b80190a72005c00c80150a8a50ea00cc00b001a0054000838f00320e1200ac00d2362434400b8001003a003497091b10016477c05282ff24020f8c8c580250046024c0cc81b5012a07b41da833b05d60cfc1cc80c50a7a09f41fd8a5f296e322424a8219013d004e00b804f07c20572006c00d001600740098014803b005c29c854527521f7a00ac015002e002c00083e3231606d404a8d971bb605a4a5b4015802e0034000808526c6477c02183e3001a021400581ad271e0da40a681e31d55004e12e8216801b004c006828b002a006e0da80951c69005681d80a7027a0192009c017001a002c29e80b3000e00540a280bf0516078c9dd832f1aed003600b800d0a7a005c000800d02fa002c003801500aa051c0a282af017e15141fa83950792078c17c400da876005c81d81231c2e00040748539179e0c5c1c9800c8017005c039800b003a06bc04486d50036004c51c82fb00020bfc104802b004200bc75f8ebb00620cec176839b010614f4233809305de060c63b8ce9091e0f0475c403187fa101c0188c768057007410482ff0112002c0098a3905f60004191831d21ba4a74107802b026a19d4098838504f20a0ca228add067600f41bd83a6805f005c00e820905fe002c0d780890daa006c0098a3905f60004010803707fa0bb4aac80930736508c04182ef0a7a14d4233832103c6310c0c18035029a123c0178bcb00820354662937f0e66076c394403780420cec0188035006e38a40a481931ba6059c6c64037880e389429e8016806b315c0a481931f1a059c6264031a39e053c0aa8d9e8043082418e929d041e3ad4758813505060cec2038c75239e51141c2401d8016004c51c82fb00020f8c05e400b802600041f18045002e01cc17f801b002628e417d8001003a0084133825d04d2024c0cc8c1d0a7a011c29a833b239e0bac019803d02b60b5c165805b22aa20d47128e290eee101c0188c7f18f6002c6264021802e0bec51c801b003a0bfc01a8021062a1b5429e80730036004c51c82fb000239bc8aa848702b600dc23a848f01aa36dc69393271c4d00de00b8105020e01649f24035810e44541f682a72252387200ec097002e14f470e401b802628e417d80010036007401a825d0726025c04380a301120cec8e7802b18ea00fc75a4035803a006c51c82fb006e00d47e49434806b28e417d8153010e45541d58089006900de00b801d0036)) (q (ReplayFast.packedGroup 4 0x4e0018005001a002c16982d100020e3c1e2400999864132002c00d1f920024001800d0016004c00283672752462a002c017036a00149d491df0a8a056a009c00d00164e3c009800523be0d82009c01700120b8c172854516bd0026001801300020e3c00583e3078a078c05f81b500121eda009c00100060e3c006801307e2002a009c00b05b6005403b83690025005600a91df02c5005600983170481004e00081b504da0cca001c00b00060a2c00980090369004e00b800d000652ec145817b0016004c05f81eb2776063429e8023004e011c9c782af1f76050c04a8a8b1bb609740b68cf680273f24006400997b64e3a001c00b0006462c145801a8007005c0098019001a52ec00a82e7061a0c1c00e806f022e0024369801107e601248878003017d002600694bb0026006400a830d060e007408b800b0012020a00ec017001a036c080804d179e100a00cc01705ce151a00ac017027a002c14f800d011252ec04186b701f6005417282e3054a38e416f831706f10056006813d00160054041848f01f604e4009830d001600041ab80cf015600ec1a04015a1a60a2c005918b036a5162009c017001a047400984ad06e9004e006811d22fe4d3c0058dfd02ba462c0da400d802e004c00a800d001640bc0bd8123059e0a2c197801a8027) (q (ReplayFast.packedGroup 3 0xe0ab800180020c8c0018095271e002a001c0570003005c002800300020b941f14003802e00240038033002e000c19d8009000e0f0a004c017000a00040144005802e002c0008005000e004429e83d905fe011c0678245071a024c12981b5029602b49dd94bb116900160028003006606d403184e50676033c005400580164e3c0198063005a00cc002804b0d1e0a6c09781c6800b3d9c4178f47001600040028bd7045900167b3882f1efa550a001c01700060034005800505a20b4c00982e505c600542ea85e30bb60b1c29c85450022040c00f8009007202d200ac00d0016001416982d100060f12004c0091ccd) (ReplayFast.packedGroup 1 0x5c00080090022001c27689f3000a000a004c0170002000c00789f3044e019c016808900d1001600b800105ca448c11381610059)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28668 : (runProg 6 (evenMask 217) (s28668,get4 s28668 0) p28668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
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
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h16 h32 h42 h64 h78 h87 h90 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28668 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1056 117),(R Z5395 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1929,(R Z6518 u110 110),Z1929,Z1929⟩,⟨(R u117 Z2781 117),(R Z7408 u16 16),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4302 u90 90) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1200 32),(R Z5584 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2207,(R Z6835 u110 110),Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z7526,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4616,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5760 u42 42) u106 106),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2412,Z7010,Z2412,Z2412⟩,⟨Z3263,(R Z7764 u110 110),Z3263,Z3263⟩⟩,⟨⟨Z811,(R (R Z5156 u42 42) u106 106),Z811,Z811⟩,⟨(R u65 Z1698 65),Z6106,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z7233,Z2635,Z2635⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1097,(R (R Z5465 u42 42) u106 106),Z1097,Z1097⟩,⟨(R Z1971 u110 110),(R Z6614 u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2833 117),(R Z7436 u16 16),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z281,Z4388,Z281,Z281⟩,⟨(R u121 Z1276 121),(R Z5684 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R Z6902 u16 16),Z2248,Z2248⟩,⟨(R u57 Z3010 57),Z7647,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4704,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1499,(R (R (R Z5776 u42 42) u106 106) u124 124),Z1499,Z1499⟩,⟨(R (R Z2452 u79 79) u103 103),Z7065,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3339,Z7820,Z3339,Z3339⟩⟩,⟨⟨Z890,(R Z5313 u90 90),Z890,Z890⟩,⟨Z1765,Z6226,Z1765,Z1765⟩,⟨Z2677,Z7262,Z2677,Z2677⟩,Z3621⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3882,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1120,(R Z5521 u103 103),Z1120,Z1120⟩,⟨Z2038,Z6702,Z2038,Z2038⟩,⟨Z2895,(R Z7458 u16 16),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z373 68),(R Z4536 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1341,(R (R (R Z5713 u42 42) u103 103) u106 106),Z1341,Z1341⟩,⟨Z2299,(R Z6933 u16 16),Z2299,Z2299⟩,⟨Z3076,Z7702,Z3076,Z3076⟩⟩,⟨⟨Z645,Z5088,Z645,Z645⟩,⟨(R (R Z1548 u90 90) u96 96),Z5806,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2498,(R Z7124 u110 110),Z2498,Z2498⟩,Z3413⟩,⟨⟨Z952,(R Z5338 u90 90),Z952,Z952⟩,⟨(R u4 Z1825 4),(R Z6310 u16 16),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),(R Z7302 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4175,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1165 87),(R (R Z5545 u42 42) u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z2081 u103 103),(R Z6791 u16 16),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2927 57),(R (R Z7479 u16 16) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4574 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,(R Z5737 u103 103),Z1390,Z1390⟩,⟨Z2350,Z6968,Z2350,Z2350⟩,⟨(R Z3182 u64 64),Z7734,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5136,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1607 32),Z5982,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2582,Z7185,Z2582,Z2582⟩,Z3498⟩,⟨⟨(R u4 Z990 4),(R (R Z5369 u90 90) u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),(R Z6386 u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),Z7364,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5402 u90 90),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1941,Z6538,Z1941,Z1941⟩,⟨(R u117 Z2785 117),(R Z7420 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4312 u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1211 87),(R Z5655 u103 103),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2224,(R Z6844 u110 110),Z2224,Z2224⟩,⟨(R u57 Z2948 57),(R Z7561 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z546,Z4636,Z546,Z546⟩,⟨Z1469,(R (R Z5764 u42 42) u106 106),Z1469,Z1469⟩,⟨(R u15 Z2416 15),Z7019,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u128 Z3304 128),Z7788,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z833,Z5164,Z833,Z833⟩,⟨Z1718,Z6130,Z1718,Z1718⟩,⟨Z2658,Z7242,Z2658,Z2658⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R (R (R Z5470 u42 42) u106 106) u124 124),Z1103,Z1103⟩,⟨(R Z1975 u110 110),Z6634,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z7440 u16 16) u110 110),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4472 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1282 u90 90),Z5693,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2267,Z6908,Z2267,Z2267⟩,⟨(R u57 Z3014 57),Z7670,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z5073 u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1504 32),(R (R (R Z5780 u42 42) u106 106) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2456,(R Z7072 u16 16),Z2456,Z2456⟩,⟨Z3353,Z7825,Z3353,Z3353⟩⟩,⟨⟨(R Z911 u90 90),(R Z5319 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1788,Z6254,Z1788,Z1788⟩,⟨Z2704,Z7280,Z2704,Z2704⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3886,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1124,Z5528,Z1124,Z1124⟩,⟨Z2053,Z6745,Z2053,Z2053⟩,⟨Z2901,(R (R Z7464 u16 16) u110 110),Z2901,Z2901⟩⟩,⟨⟨Z384,(R Z4548 u103 103),Z384,Z384⟩,⟨Z1363,(R Z5719 u103 103),Z1363,Z1363⟩,⟨Z2318,(R Z6937 u16 16),Z2318,Z2318⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7712,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z681 78),Z5103,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1557 32),Z5823,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7133 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3420⟩,⟨⟨(R u87 Z961 87),(R Z5355 u90 90),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1833 4),(R Z6326 u16 16),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),Z7332,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4186,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1172 87),(R (R Z5549 u42 42) u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u57 Z2102 57),Z6803,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2931 121),(R (R Z7484 u16 16) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4582 u42 42) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1394,(R Z5742 u103 103),Z1394,Z1394⟩,⟨(R (R Z2371 u14 14) u42 42),Z6983,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨(R Z3209 u110 110),Z7738,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u15 Z718 15),(R Z5142 u103 103),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6022,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2606,(R Z7192 u16 16),Z2606,Z2606⟩,Z3527⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5374 u42 42) u90 90) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,Z6426,Z1871,Z1871⟩,⟨Z2753,Z7368,Z2753,Z2753⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3831,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,(R Z5417 u90 90),Z1076,Z1076⟩,⟨Z1949,(R Z6554 u110 110),Z1949,Z1949⟩,⟨(R u117 Z2789 117),(R Z7425 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4340,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1221,(R (R Z5664 u42 42) u106 106),Z1221,Z1221⟩,⟨Z2234,Z6866,Z2234,Z2234⟩,⟨(R u57 Z2955 57),Z7586,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4648,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,(R (R Z5768 u42 42) u106 106),Z1473,Z1473⟩,⟨(R u15 Z2420 15),Z7025,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),Z7800,(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u65 Z851 65),Z5174,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1738 u42 42),(R Z6154 u110 110),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2663,Z7248,Z2663,Z2663⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3874,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1108,(R Z5485 u124 124),Z1108,Z1108⟩,⟨Z1986,Z6654,Z1986,Z1986⟩,⟨(R Z2880 u64 64),(R Z7447 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4496,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,(R Z5699 u124 124),Z1302,Z1302⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6913 u110 110),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 Z3038 121),Z7691,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z618,(R Z5079 u90 90),Z618,Z618⟩,⟨(R u32 Z1511 32),(R (R Z5784 u42 42) u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z7077 u16 16),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3373,Z7834,Z3373,Z3373⟩⟩,⟨⟨(R Z916 u90 90),(R Z5328 u90 90),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1805,Z6270,Z1805,Z1805⟩,⟨Z2715,(R Z7287 u110 110),Z2715,Z2715⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4133,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1128,(R Z5534 u103 103),Z1128,Z1128⟩,⟨Z2070,Z6768,Z2070,Z2070⟩,⟨(R u128 Z2905 128),(R Z7469 u16 16),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4558 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1373,(R Z5724 u103 103),Z1373,Z1373⟩,⟨Z2334,(R Z6941 u16 16),Z2334,Z2334⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7718,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z689 78),Z5107,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1566,Z5837,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7160,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3465⟩,⟨⟨(R u4 Z976 4),(R Z5361 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),(R Z6338 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2739 117),Z7347,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4272 u90 90) u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1177 87),(R Z5556 u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u121 Z2126 121),(R Z6825 u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2936 121),Z7512,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4587 u42 42) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u32 Z1401 32),(R (R Z5750 u103 103) u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2404,Z6989,Z2404,Z2404⟩,⟨(R Z3234 u64 64),Z7751,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5148 u42 42) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z6070,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2610,(R Z7197 u16 16),Z2610,Z2610⟩,Z3550⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5378 u42 42) u90 90) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),Z6470,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),Z7389,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,Z5430,Z1088,Z1088⟩,⟨Z1962,Z6578,Z1962,Z1962⟩,⟨(R u53 Z2809 53),(R Z7431 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4364,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1239 57),(R (R Z5668 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,(R Z6886 u16 16),Z2239,Z2239⟩,⟨(R u57 Z3000 57),Z7638,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4690,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1485,(R (R Z5772 u42 42) u106 106),Z1485,Z1485⟩,⟨Z2433,(R Z7038 u16 16),Z2433,Z2433⟩,⟨Z3323,Z7810,Z3323,Z3323⟩⟩,⟨⟨Z882,Z5183,Z882,Z882⟩,⟨Z1761,Z6202,Z1761,Z1761⟩,⟨Z2668,Z7254,Z2668,Z2668⟩,Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3878,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1116,(R Z5500 u124 124),Z1116,Z1116⟩,⟨Z2003,(R Z6674 u110 110),Z2003,Z2003⟩,⟨(R Z2885 u64 64),(R Z7454 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4520 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1311,(R (R (R Z5709 u42 42) u103 103) u106 106),Z1311,Z1311⟩,⟨(R Z2293 u124 124),Z6923,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3072,Z7698,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z633 78),(R Z5084 u90 90),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1534 78),(R (R Z5788 u42 42) u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u128 Z2488 128),Z7089,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3382,(R Z7843 u110 110),Z3382,Z3382⟩⟩,⟨⟨(R Z942 u23 23),(R Z5333 u90 90),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1816 u103 103),(R Z6294 u16 16),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2721 53),(R Z7297 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4151 u42 42) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1161 87),(R (R Z5539 u103 103) u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2077 u103 103),(R Z6785 u16 16),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z2918 57),(R Z7474 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4566 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R Z5730 u103 103),Z1379,Z1379⟩,⟨(R Z2344 u110 110),Z6948,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3175,Z7724,Z3175,Z3175⟩⟩,⟨⟨(R u78 Z699 78),Z5114,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1592,(R Z5861 u124 124),Z1592,Z1592⟩,⟨Z2560,Z7178,Z2560,Z2560⟩,Z3489⟩,⟨⟨(R u4 Z984 4),(R (R Z5365 u90 90) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z6358,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z7353,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4284 u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1181 87),Z5571,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2194,Z6831,Z2194,Z2194⟩,⟨(R u121 Z2940 121),(R Z7518 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z522,Z4600,Z522,Z522⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R Z5756 u42 42) u106 106),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u15 Z2408 15),Z6998,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u128 Z3244 128),Z7757,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R (R Z5152 u42 42) u106 106),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨Z1680,Z6082,Z1680,Z1680⟩,⟨Z2620,Z7204,Z2620,Z2620⟩,Z3568⟩,⟨⟨(R u53 Z1032 53),(R Z5384 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),Z6497,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),(R Z7400 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1058 117),(R Z5396 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1935,Z6521,Z1935,Z1935⟩,⟨(R u117 Z2782 117),(R Z7409 u16 16),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4304 u90 90) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1202 32),(R Z5585 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2215,Z6836,Z2215,Z2215⟩,⟨(R u121 Z2945 121),(R Z7527 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z543,Z4620,Z543,Z543⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R Z5761 u42 42) u106 106),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨Z2413,Z7013,Z2413,Z2413⟩,⟨(R u128 Z3292 128),Z7779,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u1 Z814 1),Z5157,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z6110 u16 16),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,Z7238,Z2639,Z2639⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1098,(R (R Z5466 u42 42) u106 106),Z1098,Z1098⟩,⟨(R Z1972 u110 110),Z6618,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2834 117),(R Z7437 u16 16),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z304 u23 23),Z4396,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u121 Z1277 121),Z5685,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,Z6904,Z2261,Z2261⟩,⟨(R u57 Z3011 57),Z7655,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4716,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1500,(R (R Z5777 u42 42) u106 106),Z1500,Z1500⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7068 u16 16),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3341,Z7821,Z3341,Z3341⟩⟩,⟨⟨Z891,(R Z5315 u90 90),Z891,Z891⟩,⟨Z1773,(R Z6234 u16 16),Z1773,Z1773⟩,⟨Z2680,Z7272,Z2680,Z2680⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3883,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1121,(R (R Z5522 u42 42) u106 106),Z1121,Z1121⟩,⟨Z2044,(R Z6716 u16 16),Z2044,Z2044⟩,⟨(R u128 Z2896 128),(R Z7459 u16 16),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4538 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1346,(R (R (R (R Z5714 u42 42) u103 103) u106 106) u124 124),Z1346,Z1346⟩,⟨Z2302,(R Z6934 u16 16),Z2302,Z2302⟩,⟨(R Z3077 u64 64),Z7703,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5092 u42 42) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1553,Z5810,Z1553,Z1553⟩,⟨(R u128 Z2499 128),Z7128,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3415⟩,⟨⟨(R u87 Z954 87),(R Z5339 u90 90),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1827 4),(R Z6314 u16 16),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),(R (R Z7303 u16 16) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4178 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1166 87),(R (R Z5546 u42 42) u106 106),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2082,Z6795,Z2082,Z2082⟩,⟨(R u57 Z2928 57),(R Z7480 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4576 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R Z5739 u103 103),Z1391,Z1391⟩,⟨Z2351,Z6976,Z2351,Z2351⟩,⟨Z3183,Z7735,Z3183,Z3183⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5137,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1608 32),Z5998,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2585,(R Z7189 u16 16),Z2585,Z2585⟩,Z3500⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5370 u90 90) u103 103) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),Z6394,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),Z7365,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3828,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5407 u90 90),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1942,Z6542,Z1942,Z1942⟩,⟨(R u117 Z2786 117),(R Z7421 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4328 u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1212 87),(R Z5657 u103 103),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2225,Z6846,Z2225,Z2225⟩,⟨(R u57 Z2950 57),Z7567,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4640 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1470,(R (R (R Z5765 u42 42) u106 106) u124 124),Z1470,Z1470⟩,⟨(R u15 Z2417 15),Z7020,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z7791 u110 110),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u65 Z840 65),Z5165,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u42 42),Z6138,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2660,Z7243,Z2660,Z2660⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1104,(R (R Z5471 u42 42) u106 106),Z1104,Z1104⟩,⟨(R Z1976 u110 110),(R Z6638 u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7441 u16 16),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4474 u42 42) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1293,Z5694,Z1293,Z1293⟩,⟨(R Z2268 u42 42),Z6910,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3015 57),(R Z7674 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z595,(R Z5074 u90 90),Z595,Z595⟩,⟨Z1505,(R (R Z5781 u42 42) u106 106),Z1505,Z1505⟩,⟨Z2459,(R Z7073 u16 16),Z2459,Z2459⟩,⟨Z3355,(R Z7827 u110 110),Z3355,Z3355⟩⟩,⟨⟨Z913,(R Z5320 u90 90),Z913,Z913⟩,⟨Z1789,Z6260,Z1789,Z1789⟩,⟨Z2705,(R Z7283 u110 110),Z2705,Z2705⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4125 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1125,(R Z5529 u124 124),Z1125,Z1125⟩,⟨Z2056,(R Z6749 u16 16),Z2056,Z2056⟩,⟨(R u128 Z2902 128),(R Z7465 u16 16),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z387,(R Z4552 u103 103),Z387,Z387⟩,⟨Z1364,(R Z5721 u103 103),Z1364,Z1364⟩,⟨Z2319,(R Z6938 u16 16),Z2319,Z2319⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7713,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z5104 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5828,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7134,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3422⟩,⟨⟨Z967,(R Z5356 u90 90),Z967,Z967⟩,⟨(R u4 Z1834 4),(R Z6330 u16 16),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),Z7338,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4254 u90 90),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1174 87),(R (R Z5550 u42 42) u106 106),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u121 Z2121 121),Z6820,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2932 121),(R Z7486 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4584 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 Z1395 32),(R (R Z5744 u103 103) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2374 u14 14) u42 42),Z6985,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3211,Z7739,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z719 15),(R Z5143 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z6042 u16 16),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2607,(R Z7193 u16 16),Z2607,Z2607⟩,Z3530⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5375 u42 42) u90 90) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R Z6434 u110 110),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2754 53),Z7380,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,(R (R Z5421 u42 42) u106 106),Z1077,Z1077⟩,⟨Z1951,Z6558,Z1951,Z1951⟩,⟨Z2806,(R Z7428 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R Z250 u14 14),Z4344,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1224,(R (R Z5665 u42 42) u106 106),Z1224,Z1224⟩,⟨Z2236,Z6869,Z2236,Z2236⟩,⟨(R u121 Z2977 121),Z7615,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4656,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1474,(R (R Z5769 u42 42) u106 106),Z1474,Z1474⟩,⟨(R u15 Z2421 15),Z7028,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u128 (R (R Z3316 u96 96) u124 124) 128),Z7803,(R u128 (R (R Z3316 u96 96) u124 124) 128),(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩,⟨⟨Z859,Z5176,Z859,Z859⟩,⟨Z1744,Z6162,Z1744,Z1744⟩,⟨Z2665,Z7250,Z2665,Z2665⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3875,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1110,Z5486,Z1110,Z1110⟩,⟨Z1995,(R Z6658 u110 110),Z1995,Z1995⟩,⟨(R Z2881 u64 64),(R Z7448 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4510,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1305,(R Z5705 u124 124),Z1305,Z1305⟩,⟨(R Z2290 u106 106),Z6914,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3039 121),Z7692,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z619,(R Z5080 u90 90),Z619,Z619⟩,⟨(R u32 Z1513 32),(R (R Z5785 u42 42) u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z7078 u16 16) u110 110),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3375,Z7835,Z3375,Z3375⟩⟩,⟨⟨Z917,(R (R Z5329 u90 90) u103 103),Z917,Z917⟩,⟨(R Z1813 u103 103),Z6274,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2716 u124 124),Z7290,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4134,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1157 87),(R Z5535 u103 103),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2071,Z6770,Z2071,Z2071⟩,⟨Z2908,(R (R Z7470 u16 16) u110 110),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4560 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R Z5725 u103 103),Z1375,Z1375⟩,⟨Z2336,(R (R Z6942 u16 16) u110 110),Z2336,Z2336⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7719 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z690 78),Z5111,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u15 Z1569 15),Z5838,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7167 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3477⟩,⟨⟨(R u4 Z978 4),(R Z5362 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),(R Z6340 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),(R Z7349 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4274 u42 42) u90 90) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1178 87),Z5562,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u121 Z2128 121),Z6826,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2937 121),Z7513,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z493,(R (R Z4588 u42 42) u106 106),Z493,Z493⟩,⟨(R u32 Z1407 32),(R Z5752 u103 103),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u15 Z2405 15),Z6990,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3235 u64 64),Z7754,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z5149 u42 42) u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1659,Z6074,Z1659,Z1659⟩,⟨Z2611,(R (R Z7198 u16 16) u110 110),Z2611,Z2611⟩,Z3563⟩,⟨⟨(R u68 Z1015 68),(R (R (R (R Z5379 u42 42) u90 90) u106 106) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),(R Z6478 u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),(R Z7392 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1090,(R (R Z5444 u42 42) u106 106),Z1090,Z1090⟩,⟨Z1963,Z6602,Z1963,Z1963⟩,⟨(R u53 Z2817 53),(R Z7432 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4380 u103 103),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1242 57),(R (R (R Z5669 u42 42) u106 106) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2240,Z6890,Z2240,Z2240⟩,⟨(R u57 Z3001 57),Z7640,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4692,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,(R (R Z5773 u42 42) u106 106),Z1495,Z1495⟩,⟨Z2439,Z7050,Z2439,Z2439⟩,⟨Z3325,(R Z7812 u110 110),Z3325,Z3325⟩⟩,⟨⟨Z885,Z5186,Z885,Z885⟩,⟨(R Z1762 u106 106),Z6206,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2669,Z7259,Z2669,Z2669⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3879,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1117,(R Z5506 u124 124),Z1117,Z1117⟩,⟨Z2030,Z6682,Z2030,Z2030⟩,⟨(R u128 Z2890 128),(R Z7455 u16 16),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4524 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1312,(R (R (R Z5710 u42 42) u103 103) u106 106),Z1312,Z1312⟩,⟨(R (R Z2294 u106 106) u124 124),Z6927,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3073 u64 64),Z7699,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z5085 u90 90) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1535,Z5792,Z1535,Z1535⟩,⟨Z2489,(R Z7091 u110 110),Z2489,Z2489⟩,Z3384⟩,⟨⟨(R Z943 u23 23),(R Z5334 u90 90),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1817 u103 103),(R Z6298 u16 16),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2722 53),(R Z7298 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4152 u42 42) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1162 87),(R (R Z5542 u42 42) u106 106),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z2078 u103 103),(R Z6787 u16 16),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2920 57),(R (R Z7475 u16 16) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4568 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R Z5731 u103 103),Z1384,Z1384⟩,⟨(R Z2345 u110 110),Z6960,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3179 u64 64),(R Z7727 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5128 u42 42) u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u87 Z1594 87),Z5862,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2573,Z7179,Z2573,Z2573⟩,Z3493⟩,⟨⟨(R u4 Z986 4),(R (R Z5366 u90 90) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z6362,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),(R Z7358 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4288 u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,(R Z5574 u124 124),Z1182,Z1182⟩,⟨Z2196,Z6832,Z2196,Z2196⟩,⟨(R u121 Z2941 121),Z7522,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z529,Z4604,Z529,Z529⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R Z5757 u42 42) u106 106),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨Z2409,Z7004,Z2409,Z2409⟩,⟨(R u128 Z3245 128),(R Z7759 u110 110),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z5153 u42 42) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1689 65),(R Z6086 u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2621,Z7220,Z2621,Z2621⟩,Z3572⟩,⟨⟨(R u53 Z1041 53),(R Z5386 u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1919 u103 103),Z6498,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2762 53),(R Z7401 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1059 117),(R Z5399 u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,Z6526,Z1937,Z1937⟩,⟨(R u117 Z2783 117),(R Z7412 u16 16),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4308 u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1205 u23 23),Z5586,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2219,Z6839,Z2219,Z2219⟩,⟨Z2946,Z7528,Z2946,Z2946⟩⟩,⟨⟨(R Z544 u79 79),Z4624,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1447,(R (R Z5762 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u15 Z2414 15),Z7016,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u128 Z3293 128),Z7782,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u1 Z819 1),Z5160,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1703 65),Z6114,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,Z7239,Z2648,Z2648⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1100,(R (R Z5467 u42 42) u106 106),Z1100,Z1100⟩,⟨Z1973,Z6622,Z1973,Z1973⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7438 u16 16),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4412 u124 124),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1279 121),Z5686,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2264 u42 42),Z6906,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3012 57),Z7661,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4724 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1501 32),(R (R Z5778 u42 42) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2454,(R Z7070 u16 16),Z2454,Z2454⟩,⟨Z3351,(R Z7823 u110 110),Z3351,Z3351⟩⟩,⟨⟨Z894,(R (R Z5316 u90 90) u103 103),Z894,Z894⟩,⟨Z1782,Z6238,Z1782,Z1782⟩,⟨Z2693,(R Z7274 u110 110),Z2693,Z2693⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3884,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1122,Z5524,Z1122,Z1122⟩,⟨Z2046,Z6720,Z2046,Z2046⟩,⟨(R u128 Z2899 128),(R Z7461 u16 16),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4540 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1349,(R (R (R Z5715 u42 42) u103 103) u106 106),Z1349,Z1349⟩,⟨Z2308,(R Z6935 u16 16),Z2308,Z2308⟩,⟨(R Z3078 u64 64),Z7706,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z5093,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1554 32),Z5816,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u128 Z2500 128),Z7131,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3417⟩,⟨⟨(R u87 Z956 87),(R (R Z5352 u90 90) u103 103),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1828 4),(R Z6318 u16 16),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),(R Z7304 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4180 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1167 87),(R (R Z5547 u42 42) u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u57 Z2095 57),Z6796,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),(R Z7481 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z436,(R (R (R Z4578 u42 42) u106 106) u124 124),Z436,Z436⟩,⟨Z1392,(R (R Z5740 u103 103) u124 124),Z1392,Z1392⟩,⟨Z2356,Z6979,Z2356,Z2356⟩,⟨(R u128 Z3197 128),Z7736,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u15 Z716 15),(R (R (R Z5138 u42 42) u103 103) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1611 32),Z6006,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2601,(R Z7190 u16 16),Z2601,Z2601⟩,Z3505⟩,⟨⟨(R u68 Z1002 68),(R (R Z5371 u90 90) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z6410,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R Z7366 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1067 117),(R (R Z5415 u90 90) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1945,Z6546,Z1945,Z1945⟩,⟨(R u117 Z2787 117),(R Z7423 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4330 u42 42) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1215 87),(R (R Z5660 u103 103) u124 124),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2228,Z6853,Z2228,Z2228⟩,⟨(R u57 Z2951 57),Z7576,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4644,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,(R (R Z5766 u42 42) u106 106),Z1471,Z1471⟩,⟨Z2418,(R Z7023 u110 110),Z2418,Z2418⟩,⟨(R u128 (R (R Z3312 u96 96) u124 124) 128),Z7794,(R u128 (R (R Z3312 u96 96) u124 124) 128),(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u65 Z843 65),Z5170,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z6142,Z1735,Z1735⟩,⟨Z2661,(R Z7244 u110 110),Z2661,Z2661⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,(R (R Z5472 u42 42) u106 106),Z1105,Z1105⟩,⟨Z1982,Z6642,Z1982,Z1982⟩,⟨Z2859,(R Z7442 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4476 u42 42) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,(R Z5695 u124 124),Z1299,Z1299⟩,⟨Z2273,Z6911,Z2273,Z2273⟩,⟨(R u121 Z3036 121),Z7675,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z599,(R (R Z5077 u90 90) u103 103),Z599,Z599⟩,⟨Z1507,(R (R Z5782 u42 42) u106 106),Z1507,Z1507⟩,⟨Z2465,(R Z7074 u16 16),Z2465,Z2465⟩,⟨Z3357,Z7830,Z3357,Z3357⟩⟩,⟨⟨(R Z914 u90 90),(R Z5325 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1790,Z6262,Z1790,Z1790⟩,⟨(R Z2713 u124 124),Z7284,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4127 u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1126,Z5530,Z1126,Z1126⟩,⟨Z2067,Z6753,Z2067,Z2067⟩,⟨(R u128 Z2903 128),(R Z7466 u16 16),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4554 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,(R (R Z5722 u103 103) u124 124),Z1370,Z1370⟩,⟨Z2320,(R Z6939 u16 16),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7714 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z5105 u42 42) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1560 32),Z5830,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7142,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3424⟩,⟨⟨Z970,(R Z5357 u90 90),Z970,Z970⟩,⟨(R u4 Z1836 4),(R (R Z6334 u16 16) u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),Z7343,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4258 u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1175 87),Z5551,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u121 Z2123 121),Z6821,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),Z7503,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4585 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1398,(R Z5745 u103 103),Z1398,Z1398⟩,⟨Z2401,Z6986,Z2401,Z2401⟩,⟨(R Z3232 u64 64),Z7746,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z720 15),(R Z5144 u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z6050,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2608,(R Z7194 u16 16),Z2608,Z2608⟩,Z3531⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5376 u42 42) u90 90) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z6450,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),Z7383,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1078,Z5422,Z1078,Z1078⟩,⟨Z1954,Z6562,Z1954,Z1954⟩,⟨(R u53 Z2807 53),(R Z7429 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z254 u14 14),Z4346,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1234 u96 96),(R (R Z5666 u42 42) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2237,Z6871,Z2237,Z2237⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),Z7620,(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4674,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1475,(R (R Z5770 u42 42) u106 106),Z1475,Z1475⟩,⟨Z2428,(R Z7031 u110 110),Z2428,Z2428⟩,⟨Z3317,Z7805,Z3317,Z3317⟩⟩,⟨⟨Z864,Z5177,Z864,Z864⟩,⟨Z1750,(R Z6174 u16 16),Z1750,Z1750⟩,⟨Z2666,Z7252,Z2666,Z2666⟩,Z3614⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3876,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1113,(R Z5496 u124 124),Z1113,Z1113⟩,⟨Z1998,Z6662,Z1998,Z1998⟩,⟨(R Z2883 u64 64),(R (R Z7449 u16 16) u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4514 u42 42) u103 103) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1309,(R Z5706 u124 124),Z1309,Z1309⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6917 u16 16),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z3040 121),(R Z7693 u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z5081 u90 90),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1515 32),(R (R (R Z5786 u42 42) u106 106) u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u128 Z2486 128),(R Z7079 u16 16),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3376,(R Z7837 u110 110),Z3376,Z3376⟩⟩,⟨⟨(R Z938 u23 23),(R (R (R Z5330 u42 42) u90 90) u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1814 u103 103),(R Z6278 u110 110),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2717 u124 124),(R Z7295 u16 16),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4148 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1158 87),(R Z5536 u103 103),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2073,(R Z6781 u16 16),Z2073,Z2073⟩,⟨(R u57 Z2914 57),(R Z7471 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4562 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,(R Z5728 u103 103),Z1377,Z1377⟩,⟨Z2339,(R Z6943 u16 16),Z2339,Z2339⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7720,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z5112 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u15 Z1572 15),Z5839,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7173 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3483⟩,⟨⟨(R u4 Z980 4),(R (R (R (R Z5363 u42 42) u90 90) u103 103) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),(R Z6342 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),Z7350,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4276 u42 42) u90 90) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1179 87),(R Z5563 u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2189,Z6829,Z2189,Z2189⟩,⟨(R u121 Z2938 121),Z7514,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4592,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u32 Z1413 32),(R (R Z5753 u42 42) u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2406,Z6992,Z2406,Z2406⟩,⟨Z3237,(R Z7755 u110 110),Z3237,Z3237⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z5150 u42 42) u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u1 Z1663 1),Z6077,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z7199 u16 16),Z2613,Z2613⟩,Z3564⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5380 u42 42) u90 90) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),Z6486,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),(R Z7398 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,(R Z5451 u124 124),Z1091,Z1091⟩,⟨Z1966,Z6606,Z1966,Z1966⟩,⟨(R u53 Z2818 53),(R Z7434 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4382 u42 42) u106 106),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1248 57),(R (R Z5670 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,Z6898,Z2241,Z2241⟩,⟨(R u57 Z3002 57),Z7641,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4694,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1497,(R (R Z5774 u42 42) u106 106),Z1497,Z1497⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7053 u16 16),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3331,Z7818,Z3331,Z3331⟩⟩,⟨⟨Z887,(R Z5191 u124 124),Z887,Z887⟩,⟨(R Z1763 u106 106),Z6210,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2670,Z7260,Z2670,Z2670⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3880,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1118,(R Z5507 u124 124),Z1118,Z1118⟩,⟨Z2032,(R Z6690 u110 110),Z2032,Z2032⟩,⟨(R u128 Z2893 128),(R Z7456 u16 16),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4528 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1313,(R (R (R Z5711 u42 42) u103 103) u106 106),Z1313,Z1313⟩,⟨Z2295,(R Z6928 u110 110),Z2295,Z2295⟩,⟨(R Z3074 u64 64),Z7700,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R Z5086 u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1536 78),Z5794,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u128 Z2490 128),Z7119,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3385⟩,⟨⟨(R u87 Z944 87),(R Z5336 u90 90),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1818,(R Z6302 u16 16),Z1818,Z1818⟩,⟨(R u53 Z2723 53),(R Z7299 u16 16),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4165,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1163 87),(R (R Z5543 u42 42) u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2079 u103 103),(R (R Z6789 u16 16) u110 110),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2921 57),(R Z7476 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4570 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R Z5732 u103 103),Z1388,Z1388⟩,⟨(R Z2346 u110 110),Z6964,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3180 u64 64),Z7730,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5130,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u87 Z1597 87),(R Z5866 u124 124),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2576,Z7183,Z2576,Z2576⟩,Z3495⟩,⟨⟨(R u4 Z987 4),(R (R Z5367 u90 90) u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z6370,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),Z7359,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4296 u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1196 32),Z5576,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2198,Z6833,Z2198,Z2198⟩,⟨(R u121 Z2942 121),Z7523,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z535,Z4608,Z535,Z535⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z5758 u42 42) u106 106) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u15 Z2410 15),Z7006,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u128 Z3246 128),Z7760,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u78 Z799 78),(R (R (R Z5154 u42 42) u106 106) u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1692 65),Z6090,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z7224,Z2623,Z2623⟩,Z3574⟩,⟨⟨(R u53 Z1043 53),(R Z5390 u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1924,Z6502,Z1924,Z1924⟩,⟨(R u53 Z2763 53),(R Z7405 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5401 u90 90),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1939,Z6534,Z1939,Z1939⟩,⟨(R u117 Z2784 117),(R Z7417 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4310 u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1209 87),(R (R (R Z5653 u42 42) u103 103) u106 106),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2222,Z6843,Z2222,Z2222⟩,⟨(R u57 Z2947 57),Z7554,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4632,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1450,(R (R Z5763 u42 42) u106 106),Z1450,Z1450⟩,⟨Z2415,(R Z7018 u110 110),Z2415,Z2415⟩,⟨(R u128 Z3298 128),Z7784,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u1 Z823 1),Z5161,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z6126,Z1712,Z1712⟩,⟨Z2649,Z7241,Z2649,Z2649⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,(R (R Z5469 u42 42) u106 106),Z1102,Z1102⟩,⟨(R Z1974 u110 110),Z6630,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2843 117),(R Z7439 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z334,Z4416,Z334,Z334⟩,⟨(R u121 Z1280 121),Z5687,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2266 u42 42),Z6907,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3013 57),(R Z7663 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4730,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1502 32),(R (R Z5779 u42 42) u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2455,(R Z7071 u16 16),Z2455,Z2455⟩,⟨Z3352,Z7824,Z3352,Z3352⟩⟩,⟨⟨Z897,(R (R (R Z5317 u42 42) u90 90) u106 106),Z897,Z897⟩,⟨Z1787,Z6250,Z1787,Z1787⟩,⟨Z2699,Z7275,Z2699,Z2699⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3885,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1123,Z5525,Z1123,Z1123⟩,⟨Z2052,Z6737,Z2052,Z2052⟩,⟨(R u128 Z2900 128),(R Z7462 u16 16),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4544 u103 103) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1358,(R (R (R Z5716 u42 42) u103 103) u106 106),Z1358,Z1358⟩,⟨Z2316,(R Z6936 u16 16),Z2316,Z2316⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7708 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),Z5098,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5822,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R Z2502 u110 110),Z7132,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3418⟩,⟨⟨Z958,(R (R (R Z5353 u42 42) u90 90) u106 106),Z958,Z958⟩,⟨(R u4 Z1831 4),(R Z6322 u16 16),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),(R Z7305 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4184,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1169 87),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u57 Z2100 57),Z6797,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2930 121),(R (R Z7483 u16 16) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z440,(R (R (R Z4580 u42 42) u106 106) u124 124),Z440,Z440⟩,⟨Z1393,(R Z5741 u103 103),Z1393,Z1393⟩,⟨Z2362,Z6982,Z2362,Z2362⟩,⟨(R u128 Z3199 128),(R Z7737 u110 110),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u15 Z717 15),(R Z5139 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1617 32),(R Z6014 u110 110),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2602,(R Z7191 u16 16),Z2602,Z2602⟩,Z3506⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5373 u42 42) u90 90) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1865,Z6418,Z1865,Z1865⟩,⟨(R u117 Z2752 117),Z7367,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1069 117),(R (R Z5416 u90 90) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1948,Z6550,Z1948,Z1948⟩,⟨(R u117 Z2788 117),(R Z7424 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z228,(R (R Z4332 u42 42) u106 106),Z228,Z228⟩,⟨(R u87 Z1218 87),(R (R Z5663 u42 42) u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2233,Z6860,Z2233,Z2233⟩,⟨(R u57 Z2953 57),Z7585,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4646,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,(R (R Z5767 u42 42) u106 106),Z1472,Z1472⟩,⟨(R u15 Z2419 15),Z7024,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u128 (R (R Z3313 u96 96) u124 124) 128),Z7797,(R u128 (R (R Z3313 u96 96) u124 124) 128),(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩,⟨⟨(R u65 Z845 65),Z5171,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1736 u42 42),Z6146,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2662,Z7245,Z2662,Z2662⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3873,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1107,(R Z5478 u124 124),Z1107,Z1107⟩,⟨Z1984,Z6646,Z1984,Z1984⟩,⟨Z2878,(R Z7444 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),Z4484,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,Z5698,Z1300,Z1300⟩,⟨Z2275,Z6912,Z2275,Z2275⟩,⟨(R u121 Z3037 121),Z7688,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z5078 u42 42) u90 90) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1509,(R (R (R Z5783 u42 42) u106 106) u124 124),Z1509,Z1509⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7076 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3359,(R Z7833 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R Z915 u90 90),(R Z5326 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1793,Z6266,Z1793,Z1793⟩,⟨(R Z2714 u124 124),Z7285,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4128 u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1127,(R (R (R Z5532 u42 42) u103 103) u106 106),Z1127,Z1127⟩,⟨Z2068,Z6761,Z2068,Z2068⟩,⟨Z2904,(R Z7468 u16 16),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4556 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R Z5723 u103 103),Z1372,Z1372⟩,⟨Z2321,(R Z6940 u16 16),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7715,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z686 78),Z5106,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5835 u124 124),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7155,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3427⟩,⟨⟨(R u4 Z973 4),(R Z5359 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),(R (R Z6336 u16 16) u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),Z7344,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4266 u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1176 87),Z5553,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u121 Z2125 121),Z6823,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),Z7509,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4586 u42 42) u106 106),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1400 32),(R Z5746 u103 103),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2403,(R Z6988 u110 110),Z2403,Z2403⟩,⟨(R Z3233 u64 64),Z7749,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z5145 u103 103) u124 124),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z6062,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2609,(R Z7196 u16 16),Z2609,Z2609⟩,Z3546⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5377 u42 42) u90 90) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),Z6462,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2756 53),Z7385,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1087,(R Z5428 u124 124),Z1087,Z1087⟩,⟨Z1957,Z6570,Z1957,Z1957⟩,⟨(R u53 Z2808 53),(R (R Z7430 u16 16) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4354,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1235,(R (R Z5667 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2238,(R Z6878 u110 110),Z2238,Z2238⟩,⟨Z2999,Z7624,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z574 68),Z4676,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1476,(R (R (R Z5771 u42 42) u106 106) u124 124),Z1476,Z1476⟩,⟨Z2430,Z7034,Z2430,Z2430⟩,⟨Z3321,Z7806,Z3321,Z3321⟩⟩,⟨⟨Z873,Z5182,Z873,Z873⟩,⟨(R Z1760 u106 106),Z6194,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2667,(R Z7253 u110 110),Z2667,Z2667⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3877,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1114,Z5499,Z1114,Z1114⟩,⟨Z2001,Z6666,Z2001,Z2001⟩,⟨(R Z2884 u64 64),(R Z7450 u16 16),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1310,(R (R (R Z5708 u42 42) u103 103) u106 106),Z1310,Z1310⟩,⟨(R (R Z2292 u106 106) u124 124),Z6921,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z3041 121),Z7694,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z5083 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1518,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1518,Z1518⟩,⟨Z2487,(R Z7080 u16 16),Z2487,Z2487⟩,⟨Z3380,Z7840,Z3380,Z3380⟩⟩,⟨⟨(R Z940 u23 23),(R Z5331 u90 90),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1815,Z6286,Z1815,Z1815⟩,⟨(R Z2718 u124 124),(R Z7296 u16 16),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4150 u42 42) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1160 87),(R Z5538 u103 103),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2076,(R Z6782 u16 16),Z2076,Z2076⟩,⟨(R u57 Z2917 57),(R Z7472 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4564 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,(R (R Z5729 u103 103) u124 124),Z1378,Z1378⟩,⟨(R Z2342 u110 110),(R Z6944 u16 16),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3158,Z7721,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z695 78),Z5113,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u87 Z1590 87),Z5843,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7177,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3488⟩,⟨⟨(R u4 Z982 4),(R (R Z5364 u90 90) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),Z6354,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),Z7351,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4280 u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1180 87),Z5568,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2193,Z6830,Z2193,Z2193⟩,⟨(R u121 Z2939 121),Z7516,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z517,Z4596,Z517,Z517⟩,⟨Z1418,(R (R Z5755 u42 42) u106 106),Z1418,Z1418⟩,⟨Z2407,(R Z6997 u110 110),Z2407,Z2407⟩,⟨(R u128 Z3243 128),Z7756,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z5151 u42 42) u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u1 Z1668 1),Z6078,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2618,(R Z7200 u16 16),Z2618,Z2618⟩,Z3566⟩,⟨⟨Z1023,(R (R (R Z5381 u42 42) u90 90) u106 106),Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z6494,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),(R Z7399 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1093,(R (R Z5461 u103 103) u124 124),Z1093,Z1093⟩,⟨Z1969,Z6610,Z1969,Z1969⟩,⟨(R u53 Z2820 53),(R Z7435 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z277,(R (R Z4384 u42 42) u106 106),Z277,Z277⟩,⟨(R u121 Z1274 121),(R (R Z5671 u42 42) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z6901,Z2242,Z2242⟩,⟨(R u57 Z3003 57),Z7643,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4700 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1498,(R (R Z5775 u42 42) u106 106),Z1498,Z1498⟩,⟨(R (R Z2451 u79 79) u103 103),Z7059,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3337,(R Z7819 u110 110),Z3337,Z3337⟩⟩,⟨⟨Z888,Z5192,Z888,Z888⟩,⟨(R Z1764 u106 106),(R Z6218 u110 110),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2671,(R Z7261 u110 110),Z2671,Z2671⟩,Z3620⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z1119,Z5508,Z1119,Z1119⟩,⟨Z2033,(R Z6694 u110 110),Z2033,Z2033⟩,⟨(R u128 Z2894 128),(R (R Z7457 u16 16) u110 110),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4532 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1314,(R (R (R Z5712 u42 42) u103 103) u106 106),Z1314,Z1314⟩,⟨Z2296,Z6929,Z2296,Z2296⟩,⟨(R Z3075 u64 64),(R Z7701 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z644,(R Z5087 u90 90),Z644,Z644⟩,⟨(R u78 Z1546 78),Z5795,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u128 Z2497 128),Z7122,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3412⟩,⟨⟨Z945,(R (R Z5337 u90 90) u124 124),Z945,Z945⟩,⟨(R u4 Z1822 4),(R Z6306 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),(R Z7301 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4172,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1164 87),(R (R Z5544 u42 42) u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z2080 u103 103),(R Z6790 u16 16),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2922 57),(R Z7477 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4572 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R Z5734 u103 103),Z1389,Z1389⟩,⟨Z2347,Z6965,Z2347,Z2347⟩,⟨(R Z3181 u64 64),Z7733,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5131,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5970 u16 16),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2581,(R Z7184 u110 110),Z2581,Z2581⟩,Z3496⟩,⟨⟨(R u4 Z989 4),(R (R Z5368 u90 90) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z6378,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z7363,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4298 u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1197 32),Z5583,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2206,Z6834,Z2206,Z2206⟩,⟨(R u121 Z2943 121),Z7525,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4612 u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1444 u90 90) u124 124),(R (R Z5759 u42 42) u106 106),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R u15 Z2411 15),Z7009,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 Z3247 128),(R Z7763 u110 110),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5155 u42 42) u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1694 65),Z6094,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z7227,Z2634,Z2634⟩,Z3575⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5394 u90 90) u124 124),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1928,Z6510,Z1928,Z1928⟩,⟨(R u117 Z2780 117),(R (R Z7407 u16 16) u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28668 ok28668)
