import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s32402 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 108861718052886) (lf 90117)) (node (lf 6912598055) (lf 138547525812314) (lf 6912598055) (lf 6912598055)) (node (lf 5167996939) (lf 1117018059967332396) (lf 5167996939) (lf 5167996939)) (node (lf 909355) (lf 16845471756) (lf 909355) (lf 909355))) (node (node (lf 1384593) (lf 5637373957) (lf 7010609516003201613862) (lf 1384593)) (node (lf 97318524477583) (lf 1026916379263352860) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553310987325458780586000) (lf 918836584605384762) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057856721) (lf 16845684774) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 837765197128482862) (lf 1543675923) (lf 1543675923)) (node (lf 4228177943) (lf 1117019159478976540) (lf 4228177943) (lf 4228177943)) (node (lf 66526426865689) (lf 8265105227498765598796) (lf 66526426865689) (lf 66526426865689)) (node (lf 1121531562716496056) (lf 90169349013516) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 837756402512576650) (lf 963883575726948357) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1597507) (lf 1116979577060278302) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 1117024657037197396) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309863) (lf 127552879132686) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3457387) (lf 990895282449776666) (lf 1335431)) (node (lf 3825541157) (lf 1080989263820882020) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301387) (lf 9297996778346138517550) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056395) (lf 1022431474555158548) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 138546786828293) (lf 107763951239216) (lf 13624270987)) (node (lf 26941189365801) (lf 927853678659469340) (lf 26941189365801) (lf 26941189365801)) (node (lf 132506252353737) (lf 963872580610719802) (lf 132506252353737) (lf 132506252353737)) (node (lf 1666395640378834994) (lf 972881979761164350) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 83418980732527781374738436) (lf 1116988374025961518) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064422427) (lf 7527055295275178770462) (lf 33539064422427) (lf 33539064422427)) (node (lf 9150593986187843141784) (lf 963883575726997582) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 909375) (lf 8560172032700990390284) (lf 909375) (lf 909375))) (node (node (lf 2214846491) (lf 117653516222471) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 95663149137964) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 9298276023513268551766) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178809) (lf 7231862348601457147924) (lf 3178809) (lf 3178809)))) (node (node (node (lf 122887) (lf 3375481) (lf 120958090608672) (lf 122887)) (node (lf 3154485291) (lf 86864371630108) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 95663552102446) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980517101) (lf 1022413882771505178) (lf 16980517101) (lf 16980517101))) (node (node (lf 81605370651179753903570950) (lf 86870344810526) (lf 118759604551736) (lf 81605370651179753903570950)) (node (lf 3959840803) (lf 1117005965339246620) (lf 3959840803) (lf 3959840803)) (node (lf 48933972254741) (lf 1026922976333479994) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 16846094424) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 1008908580038639674) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 8412553054010376405022) (lf 1548349) (lf 1548349)) (node (lf 794703) (lf 1117005965339344974) (lf 794703) (lf 794703)) (node (lf 3326217) (lf 693632410088325134) (lf 3326217) (lf 3326217))) (node (node (lf 4228112399) (lf 136347495596037) (lf 4228112399) (lf 4228112399)) (node (lf 127007486173379) (lf 112155823800364) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642281) (lf 8855464099248444571744) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 7305766418486741418004) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598021) (lf 3408255) (lf 13959299104) (lf 598021)) (node (lf 33538124849165) (lf 5637505052) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071971074416656582) (lf 1116988373153300526) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7449731119) (lf 127558583386144) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473615) (lf 5637505029) (lf 14765506622) (lf 3288473615)) (node (lf 16443187365) (lf 123151745499164) (lf 16443187365) (lf 16443187365)) (node (lf 135804250415255) (lf 9298194943326812946490) (lf 135804250415255) (lf 135804250415255)) (node (lf 136356019618006) (lf 8559955859918876213260) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 14564139161) (lf 927853682350473292) (lf 14564139161) (lf 14564139161)) (node (lf 516127) (lf 9298086841542593069086) (lf 516127) (lf 516127)) (node (lf 123709823844560) (lf 125351037190228) (lf 123709823844560) (lf 123709823844560)) (node (lf 3277079) (lf 96766553096206) (lf 3277079) (lf 3277079))) (node (node (lf 10625756950164750401552) (lf 1080981567239487574) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047094345) (lf 117653784674348) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 1022395190134030348) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424597) (lf 10066591766) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286727) (lf 3457381) (lf 127553416003606) (lf 286727)) (node (lf 127005338427555) (lf 1026943869403299936) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980235) (lf 1135039055815114796) (lf 13758980235) (lf 13758980235)) (node (lf 13355938164704931299370) (lf 124804099473422) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1646761) (lf 6040027141) (lf 104464745218086) (lf 1646761)) (node (lf 105015105904807) (lf 1135002771930857500) (lf 105015105904807) (lf 105015105904807)) (node (lf 132505178595533) (lf 8855355991966666555450) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367919587536) (lf 11811971120) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1812127763) (lf 927837189810274350) (lf 1812127763) (lf 1812127763)) (node (lf 8120639529) (lf 1135043453861691420) (lf 8120639529) (lf 8120639529)) (node (lf 103972048137830297449857048) (lf 1117004865827717196) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2072701) (lf 96766418878476) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 113258623877198) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 8855446048566051340318) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132933) (lf 1026938369496268886) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522861) (lf 693635708623208468) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3375473) (lf 114359544709146) (lf 1335443)) (node (lf 7046897705) (lf 1135032459349426276) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301381) (lf 918829987535618094) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 16845537300) (lf 1941613) (lf 1941613))) (node (node (lf 24740957921293) (lf 86870344433694) (lf 114361021104176) (lf 24740957921293)) (node (lf 11215841098488869093392) (lf 1008918473160097820) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8855378520966094717072) (lf 1035930175722389562) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007251) (lf 1044959921273897028) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 918836587491065914) (lf 1237015) (lf 1237015)) (node (lf 11584834534455804051482) (lf 783713202621235230) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1558295504352788506) (lf 1117005965339295822) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326211) (lf 118756651761676) (lf 3326211) (lf 3326211))) (node (node (lf 34636831121423) (lf 123154228576340) (lf 34636831121423) (lf 34636831121423)) (node (lf 1026930679425286276) (lf 1080959575597105196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 1135030259721961562) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359035) (lf 7010510426915794632724) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1171591) (lf 3473785) (lf 855787287454646304) (lf 1171591)) (node (lf 12550791339) (lf 927828389891653660) (lf 12550791339) (lf 12550791339)) (node (lf 5436465227) (lf 1116988373153251374) (lf 5436465227) (lf 5436465227)) (node (lf 16980484301) (lf 124809334964250) (lf 16980484301) (lf 16980484301))) (node (node (lf 96217938911371) (lf 1080950780913909790) (lf 990896384243122236) (lf 96217938911371)) (node (lf 1466515) (lf 123151745450012) (lf 1466515) (lf 1466515)) (node (lf 12544308434414017740820) (lf 1135009369000984634) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566565) (lf 15571116136) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893719) (lf 1026922978682372154) (lf 5972893719) (lf 5972893719)) (node (lf 68723570745373) (lf 9297996769550045495326) (lf 68723570745373) (lf 68723570745373)) (node (lf 745559) (lf 9150593980134220103758) (lf 745559) (lf 745559)) (node (lf 3211535) (lf 792711602964267022) (lf 3211535) (lf 3211535))) (node (node (lf 105014031999119) (lf 138547525812308) (lf 105014031999119) (lf 105014031999119)) (node (lf 8486430125394151096454) (lf 1117004865827602476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205353373736) (lf 9298194964217533874272) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342663) (lf 107762072190996) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598057) (lf 113258757996549) (lf 96768029491236) (lf 598057)) (node (lf 90673421238059478307651596) (lf 125351036813340) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071971074416623758) (lf 9150593962542034059310) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040911055) (lf 1022408385884373028) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 8926216236) (lf 14765555780) (lf 5435957261)) (node (lf 846777896962130068) (lf 136347495645212) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 972895731106496662) (lf 927853679062138956) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1693419988130267192) (lf 693631310576697356) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 50031738724379) (lf 112159112249420) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 1080950779504394270) (lf 12819226783) (lf 12819226783)) (node (lf 15101264080) (lf 138546787336276) (lf 15101264080) (lf 15101264080)) (node (lf 3277083) (lf 7674692289463813898254) (lf 3277083) (lf 3277083))) (node (node (lf 12013838499) (lf 1135024762163740677) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 1135024762163740716) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063176) (lf 124803965255692) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178841) (lf 990883187553255446) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286739) (lf 3408231) (lf 10335027226) (lf 286739)) (node (lf 1035923583082487942) (lf 1117015860944044039) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535388921869) (lf 837765193840148526) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941707) (lf 15234875406) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 123154362794012) (lf 118758396592166) (lf 1812045835)) (node (lf 131404458746023) (lf 963872580610506780) (lf 131404458746023) (lf 131404458746023)) (node (lf 132506252353743) (lf 7896134307331279798330) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367650955440) (lf 1022435875017654328) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161191059) (lf 963865986829303854) (lf 14161191059) (lf 14161191059)) (node (lf 1515673) (lf 963857187447603230) (lf 1515673) (lf 1515673)) (node (lf 136903762043081) (lf 9298167931624653324364) (lf 136903762043081) (lf 136903762043081)) (node (lf 208915598770236) (lf 7674692288364302270476) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 33537319477269) (lf 1026933973798649934) (lf 33537319477269) (lf 33537319477269)) (node (lf 1613893) (lf 9150611968144450551838) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 8855446079352376918102) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457327) (lf 828743699054985236) (lf 3457327) (lf 3457327)))) (node (node (node (lf 106501) (lf 3482023) (lf 792723697592205344) (lf 106501)) (node (lf 15637749927) (lf 1135033558995271782) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301325) (lf 927837186387722286) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194605) (lf 1022418280549646358) (lf 7584194605) (lf 7584194605))) (node (node (lf 81000833945388945089052676) (lf 783713205641134110) (lf 7010609525898806263864) (lf 81000833945388945089052676)) (node (lf 11879702673) (lf 1135019264605519900) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 963872580879171642) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 124809335324742) (lf 2023635) (lf 2023635))) (node (node (lf 118207768879251) (lf 102263507550266) (lf 118207768879251) (lf 118207768879251)) (node (lf 105016045559963) (lf 8855220868584682405918) (lf 105016045559963) (lf 105016045559963)) (node (lf 16913268957) (lf 8412679181188222074958) (lf 16913268957) (lf 16913268957)) (node (lf 3514795) (lf 7674512145478718750734) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870935) (lf 125351037140999) (lf 34636696870935) (lf 34636696870935)) (node (lf 56630687948871) (lf 102260219002924) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 1135032458745249882) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 96766955749396) (lf 3506491) (lf 3506491)))) (node (node (node (lf 57349) (lf 3391869) (lf 891817184522125344) (lf 57349)) (node (lf 837765199679471754) (lf 1008893184392282140) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 43435743043599) (lf 8412679163596036030510) (lf 43435743043599) (lf 43435743043599)) (node (lf 925807) (lf 124806381305888) (lf 925807) (lf 925807))) (node (node (lf 6420178585566483398790) (lf 1134993975837704199) (lf 7674737350748855124028) (lf 6420178585566483398790)) (node (lf 12416606373) (lf 136347495596060) (lf 12416606373) (lf 12416606373)) (node (lf 5973401623) (lf 9150593969139103825978) (lf 5973401623) (lf 5973401623)) (node (lf 16712114405) (lf 7674485122781442850828) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825475609) (lf 1080966174210916410) (lf 3825475609) (lf 3825475609)) (node (lf 2072765) (lf 8265060166213724373022) (lf 2072765) (lf 2072765)) (node (lf 712735) (lf 9150621001731984375886) (lf 712735) (lf 712735)) (node (lf 3195157) (lf 936826793187606542) (lf 3195157) (lf 3195157))) (node (node (lf 104464276209806) (lf 1008923970718318597) (lf 104464276209806) (lf 104464276209806)) (node (lf 4899528773) (lf 1135020364117164076) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803303) (lf 8855473108646722584676) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457357) (lf 14765162516) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1253511) (lf 2953019397) (lf 104464611000356) (lf 1253511)) (node (lf 26941189316623) (lf 138546786959388) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 9150611976940543574062) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856716849) (lf 1022413883576811558) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731956877) (lf 126450682658821) (lf 14765572166) (lf 9731956877)) (node (lf 1098981675118133396) (lf 1080987063388209180) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1108003719927611542) (lf 963882476215369804) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775325369) (lf 84671790792716) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85232590831888008332066826) (lf 1026932874152804428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819341489) (lf 8265105202209998159902) (lf 12819341489) (lf 12819341489)) (node (lf 811075) (lf 1135030259721961556) (lf 811075) (lf 811075)) (node (lf 3178785) (lf 7674728318260832927758) (lf 3178785) (lf 3178785))) (node (node (lf 55528357404707) (lf 125351037190149) (lf 55528357404707) (lf 55528357404707)) (node (lf 15638012101) (lf 136347495645228) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579047833768) (lf 1022421578413490188) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3342681) (lf 990893083158052886) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 990883187821690906) (lf 1335429)) (node (lf 3288670247) (lf 1035953265466703877) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531386380) (lf 8412553062806469427246) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958091) (lf 1022413882368851988) (lf 1958091) (lf 1958091))) (node (node (lf 11476770955) (lf 136347495137285) (lf 7231970450385677025328) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 1035930175722176540) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178579145) (lf 8486430117691059191866) (lf 132505178579145) (lf 132505178579145)) (node (lf 958515) (lf 16845832248) (lf 958515) (lf 958515))) (node (node (lf 12013756563) (lf 1026916381478387758) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1080950779504066590) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570696) (lf 8855473095452583051340) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1139548161054703804) (lf 7305766414088694906892) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1302559) (lf 1117005965339246599) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 9150666011339979096094) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208364209916567371846) (lf 9150621006130030886998) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3260721) (lf 120956211429396) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1155205) (lf 3473779) (lf 120957419438112) (lf 1155205)) (node (lf 12416589993) (lf 1135043453861691397) (lf 12416589993) (lf 12416589993)) (node (lf 130306960629901) (lf 8855364992568851546158) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501005) (lf 124809334931478) (lf 8389501005) (lf 8389501005))) (node (node (lf 112159649513604) (lf 963857190602063902) (lf 107764488110136) (lf 112159649513604)) (node (lf 16174686353) (lf 1008919572671741980) (lf 16174686353) (lf 16174686353)) (node (lf 6107619411) (lf 8855401027962940342330) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 15235416144) (lf 1859795) (lf 1859795))) (node (node (lf 7895918115861830975622) (lf 102260621656069) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150620029082) (lf 837756397747126302) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510305359) (lf 9298122896727891165262) (lf 6510305359) (lf 6510305359)) (node (lf 3211529) (lf 7010438366023221690382) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 126452897726548) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 1026922976333217836) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243881) (lf 1117024657037197402) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178821) (lf 7674692292762348781588) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598023) (lf 3506557) (lf 120959432949792) (lf 598023)) (node (lf 33538393350181) (lf 1134993975837704220) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405666967751) (lf 1008901980485795886) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927759) (lf 124807857881120) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842271574514024582) (lf 102263507337260) (lf 118759872987196) (lf 7600842271574514024582)) (node (lf 12685090981) (lf 1026938369496236060) (lf 12685090981) (lf 12685090981)) (node (lf 119311441748167) (lf 9150611983537613340730) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007269) (lf 6051198665889813790732) (lf 2007269) (lf 2007269))) (node (node (lf 12416393367) (lf 1135009369000722437) (lf 12416393367) (lf 12416393367)) (node (lf 516155) (lf 927828390697353246) (lf 516155) (lf 516155)) (node (lf 6510288929) (lf 1008923970718318676) (lf 6510288929) (lf 6510288929)) (node (lf 3326229) (lf 7305658328797149446158) (lf 3326229) (lf 3326229))) (node (node (lf 87046200935750735069642768) (lf 1026938369496236039) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436416069) (lf 125351037141036) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915945) (lf 9150666050922397696102) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260753) (lf 84672461881366) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1253509) (lf 102263641554972) (lf 96768163708966) (lf 1253509)) (node (lf 97318524510375) (lf 95663149137948) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843418185) (lf 9150666020136072118318) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 1022435873809694758) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940557) (lf 136348368306220) (lf 15571058792) (lf 14026940557)) (node (lf 4228325415) (lf 1080989262411497500) (lf 4228325415) (lf 4228325415)) (node (lf 66526963769431) (lf 1080976068271833164) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933528) (lf 936825693675978764) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 86871821664394) (lf 1135019265209892940) (lf 86871821664394) (lf 86871821664394)) (node (lf 12752224440) (lf 9298122870339612098590) (lf 12752224440) (lf 12752224440)) (node (lf 1859779) (lf 1135032458745249876) (lf 1859779) (lf 1859779)) (node (lf 3326241) (lf 990906276760911886) (lf 3326241) (lf 3326241))) (node (node (lf 15369281699) (lf 136347495645189) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 1117015860944044076) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 124809334849548) (lf 893003) (lf 893003)) (node (lf 3473755) (lf 103364159832086) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 114359276273686) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1026943867054456837) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 1135032458745249836) (lf 6107553867) (lf 6107553867)) (node (lf 811083) (lf 1022398488803180558) (lf 811083) (lf 811083))) (node (node (lf 1646737) (lf 8926167068) (lf 103365233573926) (lf 1646737)) (node (lf 105015240155279) (lf 1035923578652311580) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553901350691461298454544) (lf 8265060181606887161914) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057856689) (lf 124809335144496) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812111379) (lf 918829990421299246) (lf 1812111379) (lf 1812111379)) (node (lf 1396149973103820838) (lf 1135033558256893980) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 66526963769417) (lf 9150548943038434689100) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121530463204868280) (lf 7010510422517748121612) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 18143888236565) (lf 963883578881130574) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 1134993975838195742) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 1135039055815114836) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375405) (lf 675621310113693716) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3506539) (lf 103364428267546) (lf 1204363)) (node (lf 7046766629) (lf 1117018059967332357) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 7600977388355065577518) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056363) (lf 1022435872601735188) (lf 2056363) (lf 2056363))) (node (node (lf 11476885643) (lf 138547391594524) (lf 7674737344151785357360) (lf 11476885643)) (node (lf 26941189365777) (lf 112155823800348) (lf 26941189365777) (lf 26941189365777)) (node (lf 132506252353681) (lf 102260621869114) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023669) (lf 12751495230) (lf 2023669) (lf 2023669))) (node (node (lf 10182981044251920580612) (lf 1116988374160179246) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576115739) (lf 7600842271570151194654) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117015867454455960) (lf 113255738146894) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 25636487230) (lf 107761535320076) (lf 25636487230) (lf 25636487230))) (node (node (lf 18144022421519) (lf 117656804573268) (lf 18144022421519) (lf 18144022421519)) (node (lf 125907840344261) (lf 95663551791148) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 1026943867054456922) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227961) (lf 990882087907393556) (lf 3227961) (lf 3227961)))) (node (node (node (lf 188423) (lf 3408249) (lf 11811553312) (lf 188423)) (node (lf 3959791659) (lf 783713199668314140) (lf 3959791659) (lf 3959791659)) (node (lf 8707854107422429315212) (lf 1008901980485746734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 1022420479841370138) (lf 16175177933) (lf 16175177933))) (node (node (lf 96217938927759) (lf 86870479028254) (lf 14765457464) (lf 96217938927759)) (node (lf 3959840787) (lf 1135020364117164060) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486623812) (lf 1035930175722438714) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389599349) (lf 1802339) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910037) (lf 1008908580172857402) (lf 1677910037) (lf 1677910037)) (node (lf 33539064438813) (lf 8486340030305348829214) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510207007) (lf 1135020364117262414) (lf 6510207007) (lf 6510207007)) (node (lf 3195149) (lf 7010456380421731205134) (lf 3195149) (lf 3195149))) (node (node (lf 87421577519247) (lf 136348368306260) (lf 87421577519247) (lf 87421577519247)) (node (lf 127008023044291) (lf 963882476215304236) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807456308923179341512744) (lf 9298185957018279116896) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162439) (lf 7674701299961603538964) (lf 3162439) (lf 3162439)))) (node (node (node (lf 204817) (lf 3441023) (lf 14496235552) (lf 204817)) (node (lf 59927477723149) (lf 117653515894812) (lf 59927477723149) (lf 59927477723149)) (node (lf 936862535504150670) (lf 1135002771931217966) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194343) (lf 811040) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957263) (lf 8926167084) (lf 7674737355146901635140) (lf 5435957263)) (node (lf 16443187349) (lf 125351037190172) (lf 16443187349) (lf 16443187349)) (node (lf 118211661586583) (lf 9150666026733141884986) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 81373255860236) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 112155823800325) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 963857187447930910) (lf 4228243487) (lf 4228243487)) (node (lf 123709823844560) (lf 126450683035732) (lf 123709823844560) (lf 123709823844560)) (node (lf 3293463) (lf 7305739393590442262542) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 1117010363385823237) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 1008923970718318636) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899561) (lf 1022398488668962828) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473749) (lf 90170020102166) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548871) (lf 3506533) (lf 846761396367786010) (lf 548871)) (node (lf 783718705347707014) (lf 1080987063388209157) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893198019) (lf 1135043453861691436) (lf 13893198019) (lf 13893198019)) (node (lf 1958125) (lf 1022408384407977998) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 8926216220) (lf 107763280150566) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 918836583665713180) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858316945) (lf 9150503897146556252218) (lf 114912858316945) (lf 114912858316945)) (node (lf 1085498367919587504) (lf 15235153968) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10134659219) (lf 95666437783598) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 783713199668428830) (lf 8120639513) (lf 8120639513)) (node (lf 123709622509769) (lf 1135019264605634636) (lf 123709622509769) (lf 123709622509769)) (node (lf 208915598835820) (lf 101164465455116) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 33537051025429) (lf 113258758094926) (lf 33537051025429) (lf 33537051025429)) (node (lf 13624729795) (lf 9150593953745941037086) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 1080981565830021206) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359023) (lf 6936669407425293664276) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3408241) (lf 118757591285786) (lf 1597587)) (node (lf 11342766245) (lf 1135032459483644004) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323589) (lf 8412634127599762243630) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194661) (lf 124804636344342) (lf 7584194661) (lf 7584194661))) (node (node (lf 42334217707533) (lf 86870478651422) (lf 118759067680816) (lf 42334217707533)) (node (lf 11216124826914795094032) (lf 1035940071326973980) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8855446076609906966672) (lf 1080966172667183162) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007219) (lf 15235317828) (lf 2007219) (lf 2007219))) (node (node (lf 5838675991) (lf 918836587625283642) (lf 5838675991) (lf 5838675991)) (node (lf 11584834534455803985946) (lf 8264925058224903012382) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 139103322218701) (lf 1135020364117213262) (lf 139103322218701) (lf 139103322218701)) (node (lf 3416479) (lf 14765096972) (lf 3416479) (lf 3416479))) (node (node (lf 2214846479) (lf 123154362794068) (lf 2214846479) (lf 2214846479)) (node (lf 1026932878448541828) (lf 1116988373152940076) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8781695141208057757862) (lf 1035953265466703962) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391803) (lf 7305658332095684329492) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3187075) (lf 120958896013344) (lf 1237127)) (node (lf 11745452171) (lf 86867055984668) (lf 11745452171) (lf 11745452171)) (node (lf 5436465223) (lf 1135002771931168814) (lf 5436465223) (lf 5436465223)) (node (lf 1135039063399366860) (lf 15234973722) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 113810124955787) (lf 1080950781048127518) (lf 104466221613116) (lf 113810124955787)) (node (lf 12550824099) (lf 125351037141020) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 8412724206189379584058) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 639588115048153100) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214797333) (lf 1035930177802911802) (lf 2214797333) (lf 2214797333)) (node (lf 1548475) (lf 918821191039942686) (lf 1548475) (lf 1548475)) (node (lf 745551) (lf 9298167932724164952142) (lf 745551) (lf 745551)) (node (lf 3244303) (lf 828740400520101902) (lf 3244303) (lf 3244303))) (node (node (lf 855771350710796430) (lf 117653784674309) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466154191170060422) (lf 963883575726948396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404901) (lf 9150666047623862812768) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375437) (lf 7674737328758622568468) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760605869320014184452) (lf 136348502523909) (lf 101166076067876) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 126450682658844) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071970524325265550) (lf 9298167915131978907694) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911023) (lf 1044959919126413348) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 123154228576300) (lf 127556503011396) (lf 3288604689)) (node (lf 1098981675520901284) (lf 138546787336220) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1108004270019068054) (lf 7896134317226884448332) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1693419988130136120) (lf 6125012663782550487052) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 50031738740763) (lf 1008918475643289676) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911243935) (lf 1116979577060229150) (lf 105015911243935) (lf 105015911243935)) (node (lf 123709823844560) (lf 1026943867054456916) (lf 123709823844560) (lf 123709823844560)) (node (lf 3375389) (lf 103363622961166) (lf 3375389) (lf 3375389))) (node (node (lf 11476983971) (lf 1135024762768031830) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 123151745499180) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063144) (lf 1022407284762116108) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211609) (lf 91269531746326) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 6789140494130157486106) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1135030259721961477) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 7896044228741662457902) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 16845488142) (lf 1941675) (lf 1941675))) (node (node (lf 1812062219) (lf 125351036682245) (lf 14765309990) (lf 1812062219)) (node (lf 7010555477762724118670) (lf 102260621656092) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085573265) (lf 927843783860142138) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085497268139327664) (lf 138003474743352) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403111059) (lf 95663551791109) (lf 10403111059) (lf 10403111059)) (node (lf 2039993) (lf 86867458752542) (lf 2039993) (lf 2039993)) (node (lf 136903762043033) (lf 8486529206778466173004) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436585663037500) (lf 990895281510252556) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 33537319477261) (lf 1080977169192976462) (lf 33537319477261) (lf 33537319477261)) (node (lf 55530505150531) (lf 9298185920734395400222) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074083391570215076) (lf 9150593984532266614870) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522863) (lf 846758097832902676) (lf 3522863) (lf 3522863)))) (node (node (node (lf 172037) (lf 3359091) (lf 828752495148040224) (lf 172037)) (node (lf 11879653541) (lf 1117024657909678192) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 7896134300734210031662) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 1022425977131155478) (lf 8389501029) (lf 8389501029))) (node (node (lf 112709673787531) (lf 837756401169678366) (lf 8560136028093227171896) (lf 112709673787531)) (node (lf 16174686383) (lf 113255335444508) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 8265105217603160948794) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 15235334214) (lf 2023603) (lf 2023603))) (node (node (lf 118208171548823) (lf 102263641767994) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916399648923) (lf 9150368773764572102686) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553499295948) (lf 8486466157483194499150) (lf 138553499295948) (lf 138553499295948)) (node (lf 3547567) (lf 81373390077966) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 125353386082388) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 963872580610506796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 1080990361923141722) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522875) (lf 990893083023835156) (lf 3522875) (lf 3522875)))) (node (node (node (lf 139271) (lf 3416479) (lf 936853181466918944) (lf 139271)) (node (lf 26941055131661) (lf 1026907583170199580) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302181903) (lf 8855401021365870575662) (lf 5302181903) (lf 5302181903)) (node (lf 7584211023) (lf 124806918242336) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600770206283894702214) (lf 1134993976576671774) (lf 108864268189756) (lf 7600770206283894702214)) (node (lf 12416606357) (lf 138546787287068) (lf 12416606357) (lf 12416606357)) (node (lf 48934106488855) (lf 9298167921729048674362) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 78074720927756) (lf 2040053) (lf 2040053))) (node (node (lf 5972959257) (lf 1116994970222804997) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 9150503881753393463326) (lf 1564735) (lf 1564735)) (node (lf 647199) (lf 9150666037728258162766) (lf 647199) (lf 647199)) (node (lf 3227925) (lf 120955808776206) (lf 3227925) (lf 3227925))) (node (node (lf 104464276177038) (lf 1008923973201428566) (lf 104464276177038) (lf 104464276177038)) (node (lf 5436416071) (lf 117653516222508) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404873) (lf 9298194966416557129828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490125) (lf 127553281785876) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1384583) (lf 95666437472284) (lf 107763145932836) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 837765192095219740) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434573) (lf 9298185929530488422446) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 1130507971215212582) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456911) (lf 126452763508780) (lf 118761215164496) (lf 11879456911)) (node (lf 1098981675520786580) (lf 1117015860944044060) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1777753) (lf 112156226519116) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 792710503452639244) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 102815008776339) (lf 1080976068271767557) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819308721) (lf 8412679154799943008286) (lf 12819308721) (lf 12819308721)) (node (lf 811043) (lf 1035953265466703956) (lf 811043) (lf 811043)) (node (lf 3211553) (lf 107761669537806) (lf 3211553) (lf 3211553))) (node (node (lf 55528357437477) (lf 126450683035653) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564335817) (lf 138546787336236) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052578913616040) (lf 1022425976460066828) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359067) (lf 101165136543766) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 91269800181786) (lf 1597573)) (node (lf 3825541159) (lf 1035953267547095140) (lf 3825541159) (lf 3825541159)) (node (lf 12249124496039062568972) (lf 8486340039101441851438) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958059) (lf 1022418280415428628) (lf 1958059) (lf 1958059))) (node (node (lf 13624254603) (lf 136348368306204) (lf 103365904662576) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 1080966172666970140) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132506252353741) (lf 8855364999165921312826) (lf 132506252353741) (lf 132506252353741)) (node (lf 811091) (lf 124809335242812) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 1026916381612605486) (lf 14161240211) (lf 14161240211)) (node (lf 34638710399019) (lf 1116979577059901470) (lf 34638710399019) (lf 34638710399019)) (node (lf 1008925627905540248) (lf 9150621000632472748108) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054572732) (lf 7674701295563557027852) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 18144022454295) (lf 1117005966346223694) (lf 18144022454295) (lf 18144022454295)) (node (lf 97926090784102505085681668) (lf 9298239963929923944478) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208364209916567371814) (lf 9298194958719975735382) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3309873) (lf 1044916484389994516) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1220741) (lf 3506547) (lf 11140382752) (lf 1220741)) (node (lf 15637815465) (lf 1135043454465704056) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132676) (lf 9150512897748741242926) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389500973) (lf 138003474464790) (lf 8389500973) (lf 8389500973))) (node (node (lf 112159850864772) (lf 963857187447488519) (lf 7674737348549831868472) (lf 112159850864772)) (node (lf 1080961229026295952) (lf 1026933971449659420) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134467) (lf 9150548933142830039098) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 16846028880) (lf 1859763) (lf 1859763))) (node (node (lf 963853893275631750) (lf 102263507599418) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150619963546) (lf 7896044219945569435678) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794715) (lf 1008919572671840334) (lf 794715) (lf 794715)) (node (lf 3227913) (lf 7305586271203111387150) (lf 3227913) (lf 3227913))) (node (node (lf 34636696838159) (lf 131948912214021) (lf 34636696838159) (lf 34636696838159)) (node (lf 118211393167559) (lf 1080966172666970156) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642341) (lf 1135039055815114842) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227973) (lf 990895282047123476) (lf 3227973) (lf 3227973)))) (node (node (node (lf 139269) (lf 3539325) (lf 13153894432) (lf 139269)) (node (lf 26941055082509) (lf 102258474057756) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858267791) (lf 1026916379263713326) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927727) (lf 124808529051680) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 112155286667269) (lf 14765490236) (lf 1187857)) (node (lf 12685090965) (lf 1080981565829988380) (lf 12685090965) (lf 12685090965)) (node (lf 119311441748119) (lf 9298185936127558189114) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 6936642381429482881036) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563877015) (lf 1135009369605242938) (lf 14563877015) (lf 14563877015)) (node (lf 4228341807) (lf 8265069173412979130398) (lf 4228341807) (lf 4228341807)) (node (lf 6510223393) (lf 1080981565829988436) (lf 6510223393) (lf 6510223393)) (node (lf 3162391) (lf 91268994875406) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164884652056) (lf 1026938371845161046) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 5973286981) (lf 131948912214060) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803301) (lf 9298240003512342544486) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293521) (lf 828744798566613014) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1384581) (lf 112159246352412) (lf 6936804525309719674918) (lf 1384581)) (node (lf 105015240155307) (lf 963865983540641820) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192781) (lf 9298276001523035996206) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 1044959919260631078) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027202705) (lf 138546786959365) (lf 14027202705) (lf 14027202705)) (node (lf 4228325399) (lf 1117018059967332380) (lf 4228325399) (lf 4228325399)) (node (lf 53332287332425) (lf 1117004865827668044) (lf 53332287332425) (lf 53332287332425)) (node (lf 1121531563521933496) (lf 120955674558476) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 102265185853586) (lf 1135019265344110668) (lf 102265185853586) (lf 102265185853586)) (node (lf 12752224432) (lf 1008893184392773662) (lf 12752224432) (lf 12752224432)) (node (lf 1859747) (lf 1080990361923141716) (lf 1859747) (lf 1859747)) (node (lf 3178789) (lf 114358739402766) (lf 3178789) (lf 3178789))) (node (node (lf 15369314469) (lf 136347495645191) (lf 15369314469) (lf 15369314469)) (node (lf 5302231115) (lf 1135030259721961516) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 1044959917515800588) (lf 892971) (lf 892971)) (node (lf 3490139) (lf 990896381692985366) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 118757322850326) (lf 548869)) (node (lf 127004935774371) (lf 1026943869269082208) (lf 127004935774371) (lf 127004935774371)) (node (lf 13893214411) (lf 1080990361923141676) (lf 13893214411) (lf 13893214411)) (node (lf 811051) (lf 1130485979371716622) (lf 811051) (lf 811051))) (node (node (lf 1384601) (lf 9060384796) (lf 7969849215037097885734) (lf 1384601)) (node (lf 131404458762415) (lf 1080959575597105180) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553901350691461164236816) (lf 8412634134196832010298) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057660081) (lf 138003474677808) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422724115) (lf 918829990555516974) (lf 3422724115) (lf 3422724115)) (node (lf 1396149972701069334) (lf 1117024657037197340) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 103971162662587912732344344) (lf 9298122895628379537484) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072827) (lf 990883186882166796) (lf 2072827) (lf 2072827))) (node (node (lf 18143888236557) (lf 963883579015348302) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 8412724190796216795166) (lf 13356277955) (lf 13356277955)) (node (lf 107598382910851810972958756) (lf 1135043453861691476) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3440941) (lf 6789077440436839301140) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3539307) (lf 104463939911706) (lf 1335435)) (node (lf 3825606697) (lf 1117018060839911524) (lf 3825606697) (lf 3825606697)) (node (lf 112713566560397) (lf 918829987132964910) (lf 112713566560397) (lf 112713566560397)) (node (lf 1663147) (lf 124809334915092) (lf 1663147) (lf 1663147))) (node (node (lf 13624369291) (lf 138546786828295) (lf 108863462883376) (lf 13624369291)) (node (lf 62125695688749) (lf 963882476215304220) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609906966728) (lf 1008908577555513402) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056437) (lf 16845881406) (lf 2056437) (lf 2056437))) (node (node (lf 10182981046451145187332) (lf 1135002772535476270) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 34638576050203) (lf 783713202218582046) (lf 34638576050203) (lf 34638576050203)) (node (lf 6107586587) (lf 1008919572671791182) (lf 6107586587) (lf 6107586587)) (node (lf 3162371) (lf 108861046964236) (lf 3162371) (lf 3162371))) (node (node (lf 34636831121431) (lf 6040485893) (lf 34636831121431) (lf 34636831121431)) (node (lf 918844288368394372) (lf 1008901980485435436) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805189808295) (lf 1080987063388209242) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277113) (lf 90169885884436) (lf 3277113) (lf 3277113)))) (node (node (node (lf 319495) (lf 3424633) (lf 120958627545120) (lf 319495)) (node (lf 3959808043) (lf 837756396002066460) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898083468) (lf 1026916379263664174) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484325) (lf 1022421579353014298) (lf 16980484325) (lf 16980484325))) (node (node (lf 113810124972175) (lf 1008893186875850782) (lf 7231979464182001549372) (lf 113810124972175)) (node (lf 1532083) (lf 117653516222492) (lf 1532083) (lf 1532083)) (node (lf 12544308436063486623764) (lf 1080966172667232314) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121131109) (lf 1859804) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797335) (lf 1026922976333217797) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860077) (lf 8855274911780210950174) (lf 68723570860077) (lf 68723570860077)) (node (lf 794655) (lf 8412724217184495861838) (lf 794655) (lf 794655)) (node (lf 3244301) (lf 990876589946519566) (lf 3244301) (lf 3244301))) (node (node (lf 105014032031895) (lf 136347495596039) (lf 105014032031895) (lf 105014032031895)) (node (lf 127008023109831) (lf 1008918473160097836) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751456828358694338600) (lf 8855473106447699329120) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227975) (lf 990896381558767636) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335889) (lf 3473791) (lf 1802272) (lf 335889)) (node (lf 90673421238059478307651620) (lf 6040158236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781587041621250719886) (lf 8486511175887282241582) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194319) (lf 1859616) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731789) (lf 5637505031) (lf 8560181070686570725444) (lf 2214731789)) (node (lf 12684927125) (lf 126450683035676) (lf 12684927125) (lf 12684927125)) (node (lf 135804116066455) (lf 9298239979323086733370) (lf 135804116066455) (lf 135804116066455)) (node (lf 66527500640313) (lf 6124994649384040972300) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 32437673631771) (lf 112159112200268) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 86867459080222) (lf 12819325103) (lf 12819325103)) (node (lf 15101296856) (lf 131948912263252) (lf 15101296856) (lf 15101296856)) (node (lf 3326231) (lf 7674674275065304383502) (lf 3326231) (lf 3326231))) (node (node (lf 11208532131) (lf 1117010363385823239) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 1026938369496236076) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803273) (lf 1022399588180606988) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490133) (lf 6936723451720333836310) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155659) (lf 3539301) (lf 855768595756744730) (lf 155659)) (node (lf 8486285992611741450374) (lf 1080987063388209159) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 7527109347266800336942) (lf 13893197963) (lf 13893197963)) (node (lf 1941731) (lf 1130494775464869902) (lf 1941731) (lf 1941731))) (node (node (lf 1138699) (lf 9060433948) (lf 108862791794726) (lf 1138699)) (node (lf 105015105904783) (lf 927843783054671900) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085573321) (lf 9298077849736501100602) (lf 123709085573321) (lf 123709085573321)) (node (lf 8892402629997261095088) (lf 16845766704) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403094675) (lf 95666572001326) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058262794264) (lf 837756396002181150) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136904298930391) (lf 8855446073854818779212) (lf 136904298930391) (lf 136904298930391)) (node (lf 1711436585663037500) (lf 7010609501709550452748) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 33537051025421) (lf 1008919575154917454) (lf 33537051025421) (lf 33537051025421)) (node (lf 14161600707) (lf 9298167906335885885470) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 1117010363385856086) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408175) (lf 990876590349172756) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597603) (lf 3441009) (lf 14765211674) (lf 1597603)) (node (lf 11879653543) (lf 1135033558256893957) (lf 11879653543) (lf 11879653543)) (node (lf 114912724033677) (lf 9150503890549486485550) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389533805) (lf 1130494776001740822) (lf 8389533805) (lf 8389533805))) (node (node (lf 42334217805837) (lf 783713199668314117) (lf 14765391920) (lf 42334217805837)) (node (lf 11879702697) (lf 1080976068271767580) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609906933904) (lf 1116994970223018042) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056439) (lf 16845930564) (lf 2056439) (lf 2056439))) (node (node (lf 5838725143) (lf 927843786745823290) (lf 5838725143) (lf 5838725143)) (node (lf 11584825526706189451290) (lf 8412499010814847860766) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 138553499295948) (lf 963883575995449422) (lf 138553499295948) (lf 138553499295948)) (node (lf 3449251) (lf 127552744914956) (lf 3449251) (lf 3449251))) (node (node (lf 4228128799) (lf 125351037140997) (lf 4228128799) (lf 4228128799)) (node (lf 1026932878649892996) (lf 1135002771930857516) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076843046387410583718) (lf 1080989262411497562) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440955) (lf 990883187419037716) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3219847) (lf 1044938474622779424) (lf 1368199)) (node (lf 12550758563) (lf 963857187447488540) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 963865983809404974) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 16845586458) (lf 1957999) (lf 1957999))) (node (node (lf 113811198697611) (lf 1134993975837704197) (lf 8560172059089269456956) (lf 113811198697611)) (node (lf 12550824083) (lf 126450682986524) (lf 12550824083) (lf 12550824083)) (node (lf 5973401683) (lf 8486511182484352008250) (lf 5973401683) (lf 5973401683)) (node (lf 7852564565) (lf 6124958620587021942796) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410069) (lf 1035930177937129530) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 7896125284738862252062) (lf 16980091067) (lf 16980091067)) (node (lf 745503) (lf 8855464089352839921742) (lf 745503) (lf 745503)) (node (lf 3260687) (lf 846754799298019342) (lf 3260687) (lf 3260687))) (node (node (lf 87421510402190) (lf 117656670388310) (lf 87421510402190) (lf 87421510402190)) (node (lf 8486466157489772093574) (lf 1026933971449659436) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835916005) (lf 9298240000213807661152) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391821) (lf 108861583835156) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1106053) (lf 138547525812229) (lf 7231970443788607258660) (lf 1106053)) (node (lf 1433647) (lf 131948911886364) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 8486529190285791756334) (lf 1712209) (lf 1712209)) (node (lf 16040714415) (lf 15235055652) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436088337) (lf 125351036813317) (lf 990906280519008326) (lf 5436088337)) (node (lf 1098981675520901268) (lf 1026943867054456860) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 9076770979996205891734) (lf 8855365009061525962828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496542763149099064) (lf 6936669403027247153164) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 50031738707987) (lf 1008918475777507404) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015844126878) (lf 1134993975838146590) (lf 105015844126878) (lf 105015844126878)) (node (lf 827491) (lf 1080987063388209236) (lf 827491) (lf 827491)) (node (lf 3440925) (lf 104463134605326) (lf 3440925) (lf 3440925))) (node (node (lf 12013854883) (lf 1135024762902249558) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 125351037190188) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 1022408384273760268) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227993) (lf 96767089967126) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 90170288537626) (lf 1138821)) (node (lf 1384489) (lf 1135030260326170720) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386436) (lf 837765194242801710) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958115) (lf 1022401787740766228) (lf 1958115) (lf 1958115))) (node (node (lf 9597722763) (lf 125353386082332) (lf 127554489745446) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 1008908577555300380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595473) (lf 8265069188806141919290) (lf 132505178595473) (lf 132505178595473)) (node (lf 958563) (lf 12348842040) (lf 958563) (lf 958563))) (node (node (lf 12013723795) (lf 95666437832750) (lf 12013723795) (lf 12013723795)) (node (lf 16711622825) (lf 1008893184392396830) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930377) (lf 8855464088253328293964) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104127525053) (lf 8560136003903971360780) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537050976269) (lf 1117005965339246597) (lf 33537050976269) (lf 33537050976269)) (node (lf 46734412161093) (lf 9150620975343705309214) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 9298167937122211463254) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 855765297221861396) (lf 3178801) (lf 3178801)))) (node (node (node (lf 303109) (lf 3391859) (lf 11006148640) (lf 303109)) (node (lf 12416524453) (lf 1117024658043895920) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 927837186790375470) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 1130512368188047382) (lf 7315693645) (lf 7315693645))) (node (node (lf 79174300680324) (lf 927828393717252126) (lf 103366441533496) (lf 79174300680324)) (node (lf 132503030849681) (lf 963883575726948380) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107603027) (lf 8412679170193105797178) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 16845946950) (lf 2056403) (lf 2056403))) (node (node (lf 118208171532435) (lf 963872583764852794) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916399583387) (lf 9297942726354516951070) (lf 103916399583387) (lf 103916399583387)) (node (lf 16913244364) (lf 8855401038958056620110) (lf 16913244364) (lf 16913244364)) (node (lf 3383707) (lf 675618011578810382) (lf 3383707) (lf 3383707))) (node (node (lf 34636696870927) (lf 126450682986501) (lf 34636696870927) (lf 34636696870927)) (node (lf 98531217785703672605851654) (lf 102260621656108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 1117019159478976602) (lf 66527500755045) (lf 66527500755045)) (node (lf 3350935) (lf 101165002326036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 204807) (lf 3441021) (lf 120959030247456) (lf 204807)) (node (lf 24741897609229) (lf 1080950779503951900) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300615) (lf 9150548926545760272430) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 124807186710560) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 95666437472300) (lf 8560226102284798001212) (lf 7600842263877932630150)) (node (lf 12685041829) (lf 117653784674332) (lf 12685041829) (lf 12685041829)) (node (lf 5839052823) (lf 8486529196882861523002) (lf 5839052823) (lf 5839052823)) (node (lf 16980549861) (lf 5682263784414951669772) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155865) (lf 1116994971095728186) (lf 5973155865) (lf 5973155865)) (node (lf 4228341807) (lf 927828390294700062) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 9298276019115222040654) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 9529720846) (lf 3277077) (lf 3277077))) (node (node (lf 855771350710796430) (lf 1008923973335646294) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5973286983) (lf 6040485932) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404841) (lf 9298240002412830916708) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178833) (lf 693636808134836246) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646727) (lf 95666571690012) (lf 108862657576996) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 918829986595848220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434569) (lf 8855473078959908634670) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510992464) (lf 1022425978204897318) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940559) (lf 131950321729580) (lf 14765654096) (lf 14026940559)) (node (lf 4228325427) (lf 1135030259721961500) (lf 4228325427) (lf 4228325427)) (node (lf 53332287348821) (lf 1026932871938080844) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641107641) (lf 846753699786391564) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 102815008776331) (lf 1117004865827602437) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685090993) (lf 8855401012569777553438) (lf 12685090993) (lf 12685090993)) (node (lf 1876195) (lf 1080989262411497556) (lf 1876195) (lf 1876195)) (node (lf 3244321) (lf 990900779202691086) (lf 3244321) (lf 3244321))) (node (node (lf 10773096719422698307588) (lf 131948912263173) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638077641) (lf 1026943867054456876) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 1022431474018287628) (lf 909421) (lf 909421)) (node (lf 3391835) (lf 7010609507207108591638) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3391851) (lf 96767358402586) (lf 1138823)) (node (lf 7046766631) (lf 1035953267681312868) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531337228) (lf 8855274920576303972398) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1859787) (lf 1022420479438716948) (lf 1859787) (lf 1859787))) (node (node (lf 10403045515) (lf 136347495137287) (lf 104465416306736) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 1116994970222805020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556881) (lf 9150512904345811009594) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 15235252284) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 1080959577006932014) (lf 1220629) (lf 1220629)) (node (lf 34638710399003) (lf 1134993975837818910) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570648) (lf 9150666036628746534988) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1139548160517701820) (lf 990896381021896716) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 18144022454287) (lf 1135020364721520718) (lf 18144022454287) (lf 18144022454287)) (node (lf 97926681079912863791333380) (lf 9298275992726942973982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208364209366475784230) (lf 9150666042126304673878) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3408183) (lf 9932374036) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1351813) (lf 3539315) (lf 828759092217905184) (lf 1351813)) (node (lf 15637881001) (lf 1135043453861691399) (lf 15637881001) (lf 15637881001)) (node (lf 8117504253868195217548) (lf 9298086850338686091310) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 16845553686) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 963857190736281630) (lf 108863999754296) (lf 1171471)) (node (lf 1466419) (lf 1035941170838618140) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 9298122885732774887482) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 1044959922616074328) (lf 1728691) (lf 1728691))) (node (node (lf 963857191877664902) (lf 102263641817146) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9224218816401005428890) (lf 837756398149779486) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510305311) (lf 1026933971449757774) (lf 6510305311) (lf 6510305311)) (node (lf 3260681) (lf 990874390923231246) (lf 3260681) (lf 3260681))) (node (node (lf 2080563215) (lf 131950321729620) (lf 2080563215) (lf 2080563215)) (node (lf 127008023060679) (lf 1116994970222805036) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738633) (lf 1135043453861691482) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260741) (lf 8560136008302017871892) (lf 3260741) (lf 3260741)))) (node (node (node (lf 204805) (lf 3359103) (lf 120959567183904) (lf 204805)) (node (lf 33538393350157) (lf 112155286667292) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967695) (lf 1035923578652672046) (lf 131405666967695) (lf 131405666967695)) (node (lf 909391) (lf 124809065988128) (lf 909391) (lf 909391))) (node (node (lf 1140973581) (lf 112159112134700) (lf 127555966140476) (lf 1140973581)) (node (lf 16443220153) (lf 1117010363385823260) (lf 16443220153) (lf 16443220153)) (node (lf 135804250415303) (lf 8855473085556978401338) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 7010429357724455305228) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393365) (lf 1135009369739460666) (lf 12416393365) (lf 12416393365)) (node (lf 4228341791) (lf 8855364983772758523934) (lf 4228341791) (lf 4228341791)) (node (lf 53332287299617) (lf 1135024762163740756) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211543) (lf 7674638246268285353998) (lf 3211543) (lf 3211543))) (node (node (lf 10625756950164884652048) (lf 1035945571099918422) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7047028805) (lf 136347495596076) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388489) (lf 9298276032309361573990) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342673) (lf 855766396733489174) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646725) (lf 113258623778844) (lf 990893084231794726) (lf 1646725)) (node (lf 97318524510351) (lf 95663551791132) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843418129) (lf 918836584202731578) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074417) (lf 11140882470) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 936845489248256140) (lf 138547391594540) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3825524759) (lf 1135032458745249820) (lf 3825524759) (lf 3825524759)) (node (lf 66526963769429) (lf 1135019264605585484) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521802424) (lf 1044912086343483404) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102265185853578) (lf 113255335444485) (lf 102265185853578) (lf 102265185853578)) (node (lf 12752191664) (lf 1026907583170691102) (lf 12752191664) (lf 12752191664)) (node (lf 1876069) (lf 1117019159478976596) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 118756785979406) (lf 3195173) (lf 3195173))) (node (node (lf 1026913085091496068) (lf 138546787336197) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5167996995) (lf 1035953265466703916) (lf 5167996995) (lf 5167996995)) (node (lf 909411) (lf 9396051980) (lf 909411) (lf 909411)) (node (lf 3539291) (lf 104463671476246) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155655) (lf 3424613) (lf 14765178902) (lf 155655)) (node (lf 127005338443943) (lf 1026943867054456839) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980291) (lf 1117024657037197356) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 1022401787338113038) (lf 614443) (lf 614443))) (node (node (lf 1646745) (lf 117656804573212) (lf 990896382766727206) (lf 1646745)) (node (lf 131403519221903) (lf 1116988373152940060) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085573325) (lf 8486421110491804434490) (lf 123709085573325) (lf 123709085573325)) (node (lf 132506789224625) (lf 1044959919931719728) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5570207763) (lf 927837189676056622) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 1135039055815114780) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 1026932871938129996) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056379) (lf 91268860657676) (lf 2056379) (lf 2056379))) (node (node (lf 33537319477275) (lf 113255738097669) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624713411) (lf 8486511167091189219358) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 1008923970718351446) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 82473304375316) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3285391) (lf 7674737332057157451802) (lf 1597579)) (node (lf 7046832169) (lf 1117018059967332359) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849485) (lf 7896125293534955274286) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444023323630321834) (lf 15234924564) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7453250302387237781643) (lf 138547525812252) (lf 990906279042613296) (lf 7453250302387237781643)) (node (lf 62125695672337) (lf 112156226453532) (lf 62125695672337) (lf 62125695672337)) (node (lf 8265082710607389065360) (lf 1026922976333430842) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007267) (lf 1022431477776384068) (lf 2007267) (lf 2007267))) (node (node (lf 83572884127876) (lf 1135002772669693998) (lf 83572884127876) (lf 83572884127876)) (node (lf 11584834534455804051498) (lf 7895990176750040891422) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6107521051) (lf 1080977167783460942) (lf 6107521051) (lf 6107521051)) (node (lf 3260675) (lf 114358605185036) (lf 3260675) (lf 3260675))) (node (node (lf 2214846487) (lf 8926216276) (lf 2214846487) (lf 2214846487)) (node (lf 8412634141899923931268) (lf 1026916379263352876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 1117015860944044122) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309881) (lf 6789149498030877360148) (lf 3309881) (lf 3309881)))) (node (node (node (lf 581639) (lf 3449251) (lf 12348489760) (lf 581639)) (node (lf 11745452195) (lf 918821190502694940) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 1080959575597416494) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 1022431474957811738) (lf 15906676941) (lf 15906676941))) (node (node (lf 113811198713999) (lf 1035914782559158277) (lf 7674701321951836094524) (lf 113811198713999)) (node (lf 1466531) (lf 6040485916) (lf 1466531) (lf 1466531)) (node (lf 102762974708232082422267924) (lf 1116994970223067194) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131093) (lf 2056412) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825410071) (lf 1026922978548154426) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860061) (lf 9150422816960100646942) (lf 68723570860061) (lf 68723570860061)) (node (lf 6107619407) (lf 8855446074954330406990) (lf 6107619407) (lf 6107619407)) (node (lf 3162383) (lf 84671925010446) (lf 3162383) (lf 3162383))) (node (node (lf 105014032031887) (lf 138547391594580) (lf 105014032031887) (lf 105014032031887)) (node (lf 7896134315035445444742) (lf 1026932871938015276) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751488355205487591464) (lf 9150621011627589025888) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260743) (lf 104463537258516) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598033) (lf 3539327) (lf 15570108448) (lf 598033)) (node (lf 90673421184014633310388236) (lf 123151745122332) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1071971074416656526) (lf 8855446057362144362542) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16175194287) (lf 2056224) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473613) (lf 6040158213) (lf 108864805060676) (lf 3288473613)) (node (lf 16443023509) (lf 131948912263196) (lf 16443023509) (lf 16443023509)) (node (lf 1108004270019068102) (lf 9298276008120105762874) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1693419988130267224) (lf 82472767504396) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 50029859676187) (lf 112156226453509) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 1008893184392724510) (lf 12819325087) (lf 12819325087)) (node (lf 15101296848) (lf 136347495645268) (lf 15101296848) (lf 15101296848)) (node (lf 3244315) (lf 101164599672846) (lf 3244315) (lf 3244315))) (node (node (lf 11476967587) (lf 1117010364392734806) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 1117010363385823276) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803241) (lf 1022401787203895308) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424599) (lf 7305658333195195957270) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 120956614082586) (lf 548875)) (node (lf 1035920284480454790) (lf 1080987064931844192) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679437) (lf 7600896323561772761134) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 1022425976594284558) (lf 2056429) (lf 2056429))) (node (node (lf 1006739467) (lf 123151744991239) (lf 114360350015526) (lf 1006739467)) (node (lf 105015105872015) (lf 102260219002908) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178595529) (lf 927843783457488954) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367919390896) (lf 1130512370469748792) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013707411) (lf 963865983540641797) (lf 12013707411) (lf 12013707411)) (node (lf 1515689) (lf 927828389891768350) (lf 1515689) (lf 1515689)) (node (lf 123709622509721) (lf 9150593979034708475980) (lf 123709622509721) (lf 123709622509721)) (node (lf 208915598835772) (lf 7231970430594467725324) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 18143888187405) (lf 1026933971449659397) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 8486529181489698734110) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229092) (lf 1135024762163773526) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440943) (lf 84672327663636) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 127553684439066) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1135033558861054054) (lf 12416524455) (lf 12416524455)) (node (lf 130306960662733) (lf 9298077843139431333934) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194637) (lf 1130500273559961622) (lf 7584194637) (lf 7584194637))) (node (node (lf 80999653353768227677749252) (lf 783713199668314119) (lf 127555160834096) (lf 80999653353768227677749252)) (node (lf 132503030849705) (lf 1117004865827602460) (lf 132503030849705) (lf 132503030849705)) (node (lf 8855446076609772716176) (lf 1135009369000935482) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023651) (lf 1022435875957178438) (lf 2023651) (lf 2023651))) (node (node (lf 84023517438318590189256710) (lf 927843786880041018) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584834533905444192282) (lf 8486285987109820284958) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15034196172) (lf 8265105228598277226574) (lf 15034196172) (lf 15034196172)) (node (lf 3482023) (lf 666610812324053006) (lf 3482023) (lf 3482023))) (node (node (lf 17044242358287) (lf 125353251864660) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630279) (lf 927843783054671916) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 1117018059967332442) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473723) (lf 91269397528596) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 3375485) (lf 12616957984) (lf 1630343)) (node (lf 12550758539) (lf 86867458637852) (lf 12550758539) (lf 12550758539)) (node (lf 5436465167) (lf 8265105211006091182126) (lf 5436465167) (lf 5436465167)) (node (lf 7584211047) (lf 124805710135328) (lf 7584211047) (lf 7584211047))) (node (node (lf 113811198828687) (lf 1134993976442454046) (lf 107764756545596) (lf 113811198828687)) (node (lf 12685090995) (lf 131948912214044) (lf 12685090995) (lf 12685090995)) (node (lf 5973401671) (lf 8855446063959214129210) (lf 5973401671) (lf 5973401671)) (node (lf 16980582645) (lf 6493893502061884063756) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972893717) (lf 1080966174076698682) (lf 5972893717) (lf 5972893717)) (node (lf 16980091067) (lf 918821191442595870) (lf 16980091067) (lf 16980091067)) (node (lf 712783) (lf 9298185947122674466894) (lf 712783) (lf 712783)) (node (lf 3326223) (lf 855761998686978062) (lf 3326223) (lf 3326223))) (node (node (lf 104464276209814) (lf 117656804606038) (lf 104464276209814) (lf 104464276209814)) (node (lf 1646665) (lf 1117005965339246636) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 9298276029010826690656) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440973) (lf 114359142055956) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1187975) (lf 86870478536732) (lf 103365099356196) (lf 1187975)) (node (lf 34637904994343) (lf 136347495268380) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523156041) (lf 8855464071760653877294) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 16845668388) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 125353251864620) (lf 114362497499206) (lf 5436219409)) (node (lf 1098979476094877844) (lf 1035951066443415580) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1108004270018969750) (lf 9150512914241415659596) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905775456473) (lf 990876589812301836) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50031738707979) (lf 1026932871938015237) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819341497) (lf 963857187716382750) (lf 12819341497) (lf 12819341497)) (node (lf 843875) (lf 1117015860944044116) (lf 843875) (lf 843875)) (node (lf 3490077) (lf 7305793436785970806798) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 123154228576346) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 131948912263212) (lf 14564270277) (lf 14564270277)) (node (lf 9150634525732254580904) (lf 1022420478901846028) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3277145) (lf 6936804516513626652694) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 6789149501329412243482) (lf 1204357)) (node (lf 2751782949) (lf 1135030260460388448) (lf 2751782949) (lf 2751782949)) (node (lf 12248998395249496195084) (lf 8264979110216524578862) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056431) (lf 124804502126612) (lf 2056431) (lf 2056431))) (node (node (lf 10403029131) (lf 126450682527749) (lf 101166881374256) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 1026922976333217820) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085556937) (lf 8412643141396086767674) (lf 123709085556937) (lf 123709085556937)) (node (lf 958547) (lf 15235219512) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 95666572050478) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 1026907583170314270) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930329) (lf 9150611993433217990732) (lf 136904298930329) (lf 136904298930329)) (node (lf 1139548161054703836) (lf 103363488743436) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10478020865789331144716) (lf 1117005966212005966) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 55531042054213) (lf 9298194927933650157598) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 9298185951520720978006) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244337) (lf 972858889278324756) (lf 3244337) (lf 3244337)))) (node (node (node (lf 565253) (lf 3424627) (lf 828753594659684384) (lf 565253)) (node (lf 15637749925) (lf 1135039056419192944) (lf 15637749925) (lf 15637749925)) (node (lf 130305886822541) (lf 8412643134799017001006) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 1022435872735952918) (lf 7315693613) (lf 7315693613))) (node (node (lf 918813498284261508) (lf 963857187447488517) (lf 104465953177656) (lf 918813498284261508)) (node (lf 16174686377) (lf 113255738097692) (lf 16174686377) (lf 16174686377)) (node (lf 5704933395) (lf 8486466146488078221370) (lf 5704933395) (lf 5704933395)) (node (lf 2056371) (lf 1044959922079203408) (lf 2056371) (lf 2056371))) (node (node (lf 711652314142883974) (lf 963872583899070522) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224227824150620029098) (lf 7600896314765679738910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553499295948) (lf 9150548944137946316878) (lf 138553499295948) (lf 138553499295948)) (node (lf 3178761) (lf 6789077437138304417806) (lf 3178761) (lf 3178761))) (node (node (lf 2080595983) (lf 126452763508820) (lf 2080595983) (lf 2080595983)) (node (lf 98531217821732469624815622) (lf 1008908577555300396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 1135033558256894042) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 7010609506107596963860) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335879) (lf 3473789) (lf 12751192096) (lf 335879)) (node (lf 33538124898317) (lf 1116979577059786780) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912858300559) (lf 9298122879135705120814) (lf 114912858300559) (lf 114912858300559)) (node (lf 909415) (lf 124807320944672) (lf 909415) (lf 909415))) (node (node (lf 7600842271574581174406) (lf 102258474057733) (lf 114361826410556) (lf 7600842271574581174406)) (node (lf 12013838485) (lf 1008923970718318620) (lf 12013838485) (lf 12013838485)) (node (lf 12617969311018801217558) (lf 8855464078357723643962) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2072821) (lf 666609712812425228) (lf 2072821) (lf 2072821))) (node (node (lf 10268893333) (lf 1116994971229945914) (lf 10268893333) (lf 10268893333)) (node (lf 4228341791) (lf 7896134291938117009438) (lf 4228341791) (lf 4228341791)) (node (lf 6510288977) (lf 117653784674388) (lf 6510288977) (lf 6510288977)) (node (lf 3293461) (lf 90169483231246) (lf 3293461) (lf 3293461))) (node (node (lf 10625473221738958618640) (lf 1026938369496236037) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7047028807) (lf 123151745450028) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 9298276031209849946212) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244369) (lf 990876590483390486) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1187973) (lf 102263507337244) (lf 14765293604) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 927837185984806940) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192783) (lf 9298194936729743179822) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 1130512369261789222) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456909) (lf 136347495268357) (lf 14765719640) (lf 11879456909)) (node (lf 3825623079) (lf 1035953265466703900) (lf 3825623079) (lf 3825623079)) (node (lf 66526426882133) (lf 1035940071327039564) (lf 66526426882133) (lf 66526426882133)) (node (lf 136904835801273) (lf 855760899175350284) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 837756402512576650) (lf 1117004866700378188) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 104466222612656) (lf 9150548917749667250206) (lf 104466222612656) (lf 104466222612656)) (node (lf 1892579) (lf 1117018059967332436) (lf 1892579) (lf 1892579)) (node (lf 3277089) (lf 108861181181966) (lf 3277089) (lf 3277089))) (node (node (lf 10773348921001831055364) (lf 131950321729626) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638143177) (lf 1080987063388209196) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 120955675107340) (lf 893027) (lf 893027)) (node (lf 3440987) (lf 7674692293861860409366) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204359) (lf 3441003) (lf 101165404979226) (lf 1204359)) (node (lf 3288670245) (lf 1080989262411497477) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 9150422825756193669166) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859755) (lf 1022421578950361108) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 136348502523932) (lf 7969876242132420296752) (lf 11476787339)) (node (lf 1450033) (lf 1135009369000722460) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 9298086856935755857978) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 16845865020) (lf 679987) (lf 679987))) (node (node (lf 10182728842672787832836) (lf 1116988373152940037) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064487963) (lf 6862972508620426952734) (lf 33539064487963) (lf 33539064487963)) (node (lf 1117012018962432152) (lf 9298276018015710412876) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9335178535360133824700) (lf 104463000387596) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 34636831121435) (lf 1135020364855738446) (lf 34636831121435) (lf 34636831121435)) (node (lf 112713432342723) (lf 837765192095219756) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777095) (lf 9298239994716249522262) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424567) (lf 6789140490831622602772) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1613957) (lf 3252619) (lf 936845484885409824) (lf 1613957)) (node (lf 1400875) (lf 1135043454599921784) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 963865983540953134) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177957) (lf 124804904779802) (lf 16175177957) (lf 16175177957))) (node (node (lf 81604190059559036492267526) (lf 86867458637829) (lf 114361557975096) (lf 81604190059559036492267526)) (node (lf 483379) (lf 1080977167783411740) (lf 483379) (lf 483379)) (node (lf 48933972369477) (lf 1008908577555562554) (lf 48933972369477) (lf 48933972369477)) (node (lf 9224480056518695862450) (lf 15235481688) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963857191810515078) (lf 1008908577555300357) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9224227823600260169882) (lf 8264979101420431556638) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794711) (lf 1080977167783510094) (lf 794711) (lf 794711)) (node (lf 3293449) (lf 82472901722126) (lf 3293449) (lf 3293449))) (node (node (lf 4228112407) (lf 131950455947348) (lf 4228112407) (lf 4228112407)) (node (lf 118211393151171) (lf 1135009369000722476) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642313) (lf 8486529217773582450784) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293509) (lf 103364025614356) (lf 3293509) (lf 3293509)))) (node (node (node (lf 335877) (lf 3383707) (lf 13288128544) (lf 335877)) (node (lf 59927477755949) (lf 113254932512796) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405532684431) (lf 1080959575597465646) (lf 131405532684431) (lf 131405532684431)) (node (lf 909359) (lf 15235514400) (lf 909359) (lf 909359))) (node (node (lf 2214731791) (lf 113258623778860) (lf 990910678028714046) (lf 2214731791)) (node (lf 12416491669) (lf 1135024762163740700) (lf 12416491669) (lf 12416491669)) (node (lf 119311441649815) (lf 9150620990736868098106) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 990873291277369356) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877013) (lf 927853678659469317) (lf 14563877013) (lf 14563877013)) (node (lf 516143) (lf 9150512888952648220702) (lf 516143) (lf 516143)) (node (lf 123709890961617) (lf 123151745499220) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227927) (lf 990888684574605326) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884619280) (lf 1080981565829988357) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5973352521) (lf 138546787287084) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388457) (lf 9298276037806919712880) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391829) (lf 120956345647126) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1253521) (lf 113258757996572) (lf 101166210285606) (lf 1253521)) (node (lf 105015240155303) (lf 1008901980485435420) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192777) (lf 7896125300132025040954) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 15235072038) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 138547525812268) (lf 1204243) (lf 1204243)) (node (lf 4228276263) (lf 1080990361923141660) (lf 4228276263) (lf 4228276263)) (node (lf 66526426865737) (lf 963882476483821644) (lf 66526426865737) (lf 66526426865737)) (node (lf 9187586568371679461560) (lf 9395503116) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 102264984453258) (lf 113258623828046) (lf 102264984453258) (lf 102264984453258)) (node (lf 12617973936) (lf 1080950779504443422) (lf 12617973936) (lf 12617973936)) (node (lf 57731139018789) (lf 1135033558256894036) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227941) (lf 14765113358) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 138547391594586) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 1080989262411497516) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 15234859020) (lf 909387) (lf 909387)) (node (lf 3318163) (lf 107762206408726) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p32402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf430b862323de483435a8621242e0da48fb8297041e00b401492130792485490cc15b026d47de35686a50dfa48448fb52178d5a1a9437e91ef2422486490b91f781ea022c28991f723c5486e8f98da8a2c7075c3a1d1630e8548669088c630a7631aa90bd1ef04223a0470982711d19485627891e2a42712540458513079611aa908c517241f128c04551ef940247bc29d8a16a41b3a94905c35306f948261ac835f18411e7e423879e906f211c41b86a0a40f20fc3f652058ee21d1e4258746a3f707643f691f1907e1dd28f1d1f123c6363a8f8c5490a9e350a739d1e714121ab435291f10dfa0c5c2f386ad0d0e1ad431086171ce60ad4045914d009613b48fd4e738ba21ab435286fd0e0e0dcc8f0914112ba28c4493835b1ce5480e8e987aea40303cc8a651f1a3ce1a1c2f38a090c42185c8f885170a1a47ea8ffc84d0e8547ee8fd85490a9627b469c808b01e6119a8fdca011b1e022c2a780f308ce350a8f8d1e70d0e179c50486210c2e47c46d48a010a8214fc6a18d8f08ce144c079808aa3e3282429d91f10a2647ce2a48d94a3e3285c8f051ef8922152c4cf51e78d4a1ab450e4e73840239ca1d8c6ad0d4a0ec42ed8a1d86261bea504c6ad0c2e1a942f2868912e30fcc37c43b1862625c41d886ad0d4a1bec2f28e9f14121c1c8f7837e94131adc35282ed0076282451591e106fd28261a28991868e29a24b8c3b10d6e1ab435283170dfa057c17643b18d4a1ab418986fb0ba217942f386fd23ce185c8f991fb0d1e0ec428691f0876325c431086171412022c8a68049143a276c75a846507622642504cebb0c42185c0798e1308ce113c5048d3ca3fb1d0c426875ca3f73b1c8fcc55f0a6147ce35286ad062647cc37e51f7891247d62968ec6a3e7145c8f8c5311d8d28262a4854b1a6128165028a09011547be4a4894723c11e76883879c8e7b01ac39e87eea3d747ac39d51ed8fda47ae41f87d692e33aec310803f007210fc7568e01082625c28f4c74b0eff20fc3bf51e78d5a185c35285db0d160dd437d51e581ea022a0bec161011505ee0be802302f5478e2a58d38a3c30ae415b808aa3bf090c1a2832aa3bb199c14c51db8f661edc3fe47e7908e1f9a8ecc1610472475e07d808aa27705a489d51d58f6e1eca8e9c831102945e61ac9178a3a34494427471b869a1c6a8e7c0f301a54736364863323970d4c8d351c9813a05e238cc6410e31471e0568399083547161a490c8a3871224232511b87e2022a38dc7070e361c74355911aa3831ddc8dfc73d00d546f63ba87a3907e1e8a3d3c7ff0f4d46ee2d085eea373190c34448518cce1a3a410c8210c111cae3958850a36f1c1c1248365067546d61248626a367033c23347f390be1fca8b5c06b22d60c328d8c11302f146be089813ea35b18ec87f451d860e0a7c1bb45198a32021c28e51938e0e464a277c0bd08cd13a627786b109d146ae32f835f0e45421e1009086a3531034205802ea34f1c2c8d2c72f2347195c391459d8ade16728d0c5770cd20f1436f85aea33f08c4115858e903715dc2bd820c8e6b1cd440d8608a33b1c4c3fdc609109e217c40d47318e621fea3fac8530fe9466e0158178a33316cc2cd5197a2fe218a8cac5790af600ba8c9c367067d464642b87d190621f428c7c52b0c921c728c6c7352317217439151898d921c328c3c677230b2144429882aa30717ac414478b8c6245f433b878b10be20a28c0c6510e4545be8b787228f57415c7e3818f1e3d1e4e067824906d60a62397d17110b911462b787ab0f5e1cac397878d1022208413b859d08a21822399c7330f251e3e3c7917f908e204a8bec241054a09ca8b7d16f04e545ee30487f9106220828bcc2bf064d45de1229175857e0cba8b9c7f322e3217c427479190621e428b7c791106221928b6c20b0cd6083a8b5c7a50e7b209c39e42f3870a0f22174c2e90d560bca8b4c04d045a09fc10551678296040c08f81db22cb1d448b1c84d0ee5044607281d6821f044408786bea2c30b1419b515f8d661af4273515d80760574045514f8b420fac8a745a38aee168c313515b83ca07f436c82eca2b307940fe5157809e0e2c20283c6a2ab19a48a9c4050c4d453e026914ea2a30134117808aa29f083c01683caa29b013c1f5808aa297419c3399060a2930cc40bb40b5807202d23bec84d0ef9450e0269142a28f08ac02681e5041d451613f9140a287083c00c808aa283013411682108f87212c3e1513f892e022a89ec735109e1c4a89dc32d0d3e14a289cc7050c8a1b5438c5137862a0c5c045513587ea022a899c6cb096644c68978713109e1cd43d48833064e1814350512f8bee17ec35083270f0b20dc42387ac8e5b0e6436680ad0ada161c403872d0f0a1f3c896d1050c0e106a895c07f0a35208e3e986090e62208a894c53b1b65449e336846aa24b217c3d45123857e0cbc255d1090e4512962528083095544861fd8418a23f0efc01751058c7a441288ec707069a0d9c38c911b8c260cda88cc6490a5d445e16282f0a22b15d42c651138ebe20fc3a5511186260bb2887c3ef0df14436382871aa2170e84017510990c2441e42987aaa20b02b413551038e0a1c62880c74710961f5287fc65f04821c8c304886110a6207287ec2bf065943ee1c283e50da20ea22f5c85f10b917a62f480890bd5) (ReplayFast.packedGroup 6 0x4ee025813a827f012c09f413d809604f206bc04901ad034602480d081a7012406940b7807202da05dc039017504de02581368b1f15d42c745918aea16422d6c5770b5916ae2bb85aa8b5315dc2d445a78aee169a1d3c03f074d0e9601f83a4875700fc1d543a9807e0ea21d6c03f07590cde383833686731c1c19c433b8e0e0cea19ec7070679164e2ba85928e3f1c1438f471d8e0a1c7238bc7050e2d11560248454876318fc1d8481b809a206a87dc03f21f51c963928012a497034404f92498142189a923c61f049e093435f9245897612f401752418cae166a22ac0f508ae49021c5c45507160f22921c6a70d5e1be2920c0a101a548fe2a88d38a47b1b442ed86f8a47748e42a2853b170548e66d4854d171948de02784e8a46b15b42b78dd28b1b1b44887858c8e0748b43815233a03a061478452319f6a060c80f522f8dba13ac35486fca45b15046a5c53b1a851c0e6a5854b1b511c0638086a30e053f1678e8fc5031e4152915c40d0196029a4c2c515130948a60c1818f1ddd489e0ad81590df9487e28b8568a42b19942028466a3ef144c27451a5a01e3f7c0d78f52a27b007400f81789d771994244868e91e7199424a868e8f5300f401d87a90682207618982e88f5301f403d807700f21ea438985d11d76207401f83b1062623cc89e89471436233e12187b386b245e43d987b7119d44f631d86c9227a090c8bc86c91ced44f631d807d00f601dc03c8ebb05660df41a9921e91e700fc1d888f311b223bc364913ca31317ac401513d86b2469401f83b123ee23ba75dc2b30cce09241b2914305291ea640e803f076200ec0368019007a01ec90a86d30626258417482bd0d66082c1a086fb12d616c43d4881506b244f240ac8d506aa23623d4cebb0c7644f412183270f521ebc42f8831109e205491391891231489e8c48a1b244315bc32d9220a27b18ec4a38901129615b436482010cb6166c89e880e9d7723cc46a88d90ade196c10082451d7548961ad921ca447090c75a52218402166a90fd1a71295487632f9170a42f1aa426d86fc90bb217c42e91a2a42b1b4c1628960a4231b248fbc6330e1925ae2bb896a8f0f20c43c35037807600f43699116a02f1994248846888a3196c100845092d7174436d896a9f4f405c7d38183206d47d614f8272a3e33e7477f8189202147ae33284910d1d479e2e8918b8cc61a2a8b8c70d201745c48c54ef59dda3bd40c4900a9ddb060c0c78eec9d6b0c9c73bd13d0f51136626c86be92c300ec01e8960945f09141aa8326919f219c8d1481d903a0acc189837d06d239dc467481d903a174451789250cb616c401f83b1145215b401d803d0da60c4c17482ef06820d2c15e820111fa256c2cd824106aa3ad275dc59b1d6b480c1934e778a9a27fa739c61b0d1d39be3c887ae8f0b1e143504e01842e39ea50ac66509221a2240ec6d3103925ae33185a892d308041208272903b20744ce86650d12124450a853b13fd20762a0854f142a27ac36e878d8a1a1be2389c66705661a2a1d8c5750da2176c2c6427184e2479c1d8878d0d0e1c4c244881c92c30c4c177481d92c2204e46f854b11d11c4e2e888130e2627fc40e84910a96267240ec53b14291c4e31a85b10ada1c1c36487131039258601c803d12c12026418880892c33a34737825b1c01204e4b4853b12d612442a589608f1b09c401c803f23ce17442d883b10ada188430b87070d1e10fc3c686330d920acc409881d9262238c4b289b7134e0d14121865707fe4672409c6c90e0e1c4c49488dd12d2240c1a284b506b60afc89847138d9218cc01d803d0ada1adc35283990b02201c42388550e260d04178478d853e15b44ff895b145e25e432b82b30c6a0ffc47e892504860d6c304881f103a211c42988130f1a1de413a83af0a9602f4232899c94131ddc0ef47798cae166239dc83f0e7601aa284c7dd03b21ed43bc44ed890647ac03542719cee1a9450491e70bce185c138868f076239cc27685d10b621adc33785090dee0ae4045815f0d9218cc2b682ef05da07bc1a085831d5b1c343f6c807108e2152284cebb0d4a1ab473380ed0dc61bf476083df02a6157424187d7107e1fb4284850709963ad41e5802b070a3ab42608e2902ba049a75ac4cf1d693a3e0ac808a9cef111c8f3827109da185c3478a090d5a1a9415c91e1226e1bf4289851723dd383626f81d29c0b1fa43adc84b0eb5261628b808a89db185c3108049009e119490a86f71c0a2614276483590a620d435049859d763ad42268e1289db1ad4025804f0d5a13b44c28ec109a63ad2702c04b1c7909c68f38a091c1a1ab43528e050dfa1a1c13891369c6b0764488d1f10ebd09c67608e8d0d6a1ab4311861700960124026804f1c7a384c74082971d6a13b413884d3122121363f58751909a1d42717c77503c138167028e0d8946127c8fa4e058dee1a1c2f386230c2e47dc28b84910a1a48448a6804b0092013414b8e0d1cee38bc7028e3504e2114c4844e779c1a39dc26a8e2c9cef0bf47474e2d930a152c4e74e0d809a01240258e0d1c5a39dc26a8453130947de8fa848923ee4856026804b1d32484e71e82fd1d014836080812ea3ef022c28991efa3de14ec2a4854b1a5d47be8f78d3b0a9e361a8f7c53f0a8234b2739d1e70ba2179c50486171ce61a3c18986ad0d4a)) (q (ReplayFast.packedGroup 6 0x4dce01380b6a6e3474c40f536f870a0e929b6c1190d7d4dae0808120a6d3157c28d53678456082a9b2c4df02754d8e265851aa6c30434093535f8a1a04ea9aec097016d4d6e1c288530b9a0ea29acc08f018202c48ff8748a6af047c996812e8ecf04240b8812f0ebe1d9a9aac09501e2034a9a9c69d26a31c8c884d109064d447e09a911ea30f461c385534f846a07f29a6c1a3028a4d04084874b0ebe04ba88dc03f22354d2e2c583aca693201c37453478bea1c8a9a2c74110814d0e3f68580a07f038406f903ea683024c060509f81da038c7a447ff87be0f6484f47db8ffe1f6a73cceaf1cf2165c75e47398e721ffc2e4533fa48a13aa99ec6b30d7a13aa99dc24504e9214e1f28852a673201c431533783c607d299ad1150746214a999c6330c762f92998c349265f18ec388532d8ea21d72995c6690c4d4ca604b8178a64f03c405d53258dae0d3c16291030c260cf2991c223237d4c86361870ea63f0d24936c6cb24d94c2631a9308a63b0ffc20d531b822604e298cc07f024d4c5e33486df078a169a98ac3f70be54c4e365870ea6231b5c881530f8dae4c361a89102a61718cc31d8bfea6130e642c35307858a491c8b05305a352189a981c50d25e54c0624392ff880a4ac633492b0a5fb191c97dc6d922294a76368929ca5f318ec38552f78db64baa96dc36525b54bd6361870aa5e71b7497552f18e1e4bbe1a48beea5db13dc26152eb8da60c4c37e52e982ae04da973d19724414b962b78836a5c70b1419c52e18596082a42fc66110bd4b7e127833aa5bb16c42d452db84924ab296cc6c30d96360296bc741109d4b5607691c1a382075a969c201211144463699110897312e425a8d5aa5a30afc19452cf82b604f2966c22f04214b2e1e0802ea59301fc25752c7858a0bb2962c33102f54b0e03f8522a583191c1d452bf8bf21c2a95ec4b309854aee16286bea57315d435f52b790c21cac38552b58c661b2438552b3813202d294ec6db25394ac61e28460a55f19a435486a3078a169c37984e6a55b0d2c8b052ab8b9a1be2954c6bf254f0e241d2527786ca49da3ebc7b70fad4a762e685a70b5a182c335919f253a082a952c5b1254713cc37352a18cd6169a94fc7e510b14a760f2858ea5370e141e352998fa21f8a94bc16524a949a62959268a52b066c7fe5293a0c2417c2268f54a52308c4105528f875e1182946c6cb24b11ed61cd87b500d54a2e32286d50e2d4a263738801108116362f0858c8747191c1d19114a4d719149355287813a0342942c72b108546761fd919ca507044c940c159026d49fe2498568a4fb08f42f6527b8d8a16d4374527985320a6c123820ea4ef092419b40d9813a036293ad06720c61b94823479b8e721e6c15552738b6a44ee31a913aa4e3121c2958566a4df45cc386526d8c761c32935c6d52229452636e80850a261c048a486fca4d3192438b5267813a473a932c487080a1182931c2b1055a022a930c3af0ef1497e2c084c324bb1f94405525b8a5e1c5a92cc6390e1549561229254a4af0d3489c5255868e1c34929d1d10655494607a80d6a4971924881519d848a0d1c8ce52419eaa069479f52178d9e1bea906c23b0bd945f63f087f6a2ef0f240158136a2cf044c09b515b8d8e13f437351498da217b289dc3990b01448e11d85f09ddb03cc06b485f84822082231c61908c5214e1c283ca909713dc37348478092492a422c3ff22751e2e152878a907f060c8b3483d807a456a2c6c5750b191cb631e872c90770d6489148398ade4902419c6b1242d20c60c88eec905f010c90647798ade1de2413c65522f9205e1aa9176901f025c8a445818ada160208fc033023d16662b7859883ef00d40fb41f5806a07d21cec03707390e6e01b839a815f00c405740b1806202c2097c043025d048e0198122817f010405f40c180820302101c045040504960198124824300cc09043b5808e0ed21dbc047076d0ece02383b28773011c1dc459b8ade166a3e6c8530f991f7e42987de900b214c402474190be1d02400c85f101d1c9e41387268f7b209c3de4799904e1e623a6c8270e991f6641387d88f8f209c3e347c5907e205a3ddc83f0f751d7e41f875e8ea720fc3a947b7907e1f123c4c7b70f111f9640087e48fa720043e9476f90021dba410c83110412066418882e900f211c42247e1908e1f823e0c847100d1ed63da87c08fe31ed43f847dd8f6a1f723e4c7b50f911ffe3ff88188f371ffc3cd47818ffe1e02392c84b0e491a8641e86a0904b20ec350481f90721a823a0c8330d41182641286088e7f207c304406b8e8201aa39cc73f00d51cde39c806a8e531cdc03540138e52004a393c72700254666327856f2331160e2b685828b0b15b42c245878ada161a1c5c04f07154866025921892c31b4c4b051cf8092473a90ac48924293aee3218eba84e31c1413847198e0a1c628b6c04d22d9493e07b80b4a33f15d48cf42f3809e0bca3c9c66d0f2546be02591aea31f1c148c751618e0e45828acc22b22b1453e118914ea49b025c05a420b809a082a106c04d0419083e026820e8427013410943cb809e0f2a1e4c04f07910f1e02783c6879b013c1e64211809a08420fec03d03f90cfe383833e817300e405c438f8af20e3a093c03b024d035602480d481b3012406c45af8aee16ba09cc04b0271) (ReplayFast.packedGroup 6 0x3dcc0cc811302163d1c79986d3098227144d084f9107e3d522e2c5a51efa011c7bb80451eb6453c7c085c50276055c0ac8f331ece1c0437289c513ca130427a8f731efe28441c283a5085215a22e2c0570056042c79986d30db20ea47b984c1138a26c4372857f1ece0b847ab45a5808e3ddc02b815b07d21b4c28f4057808a3d6c0238f771c26384402b815b09be0fa409d802b274e16941e540579eaa01147ad80471eee384c708805709c6139435f93a703da17141078213010a08b4117813713b30da41be45c5808e3ddc7088e1309ca4e9c27186bf09963df42ac80451eb6001c0298055078a1684a0a8f810b8a1b947b38159026e0b3c16981991ed63ccc0ef819113331dcc3a8811e8b8b014c02a80590a0e26649038553027d015e7be80451eb6011c7bb89d90b2a16842d2941500ae3e0209fc77503bd015e7088e13274e15640238f7700a6015402c805728363d9c37289c5027604fc043815703323ccc0ef84c10eea3dcc3e283850b8a15f41d4541b82b24ea24eccf7d008a3d6c0238f7710a63dcca0d9147229e3d5c2c88f810afe26c44ec84f7144d506e8a7941b02b21c02a0dc13b229e00a43809419845e083aa0bc10b02ae04eaa0ac5a10b4a1be2a09c2cb049a0cdaa08c5af2522169aa07c593046e44529ddc6c52775503607d837aa80f03dc07d843ea797190c24c839f087d4ed6342867f0c4d2a16025804903a912c62588a7b10e7152453e44b1a76a29fc2588a85279629dca0384910cca21cc3218405242a3aec50a8461047603cc405914ca80f4ed453f84b1150a4f2c53b8491280e502e29a8566a813101424492b0a80f1f4c9da8a7ea80b1b7c98354038cc6174434453fd8c824c461a793108d274784348c6930c161a429fdc64309361a2238cc6cf0e314f5e38593d5a50a1b9a9e4c3c5262e500427885af243208c4014820aa5c34f5433a52b9875e11b423052a382b204f2923d2850dd52a0e400884e8f1b215c40c8674896329f49da8a7f0fa62a2431693d70e164a8c9da8a7f10ae215442791d30bd6152453d92b909621ac49238a8323464ff42d885b70f1a2a1a923c7070ca24ed453f87d31512213c2f5854914f64ae4358887510e64a8c35e924709624fec42b87f3103218b498b85b10cea11b495883f90a52058c9e4833ea573152453d93fb25461c1c95c8a830aee0f1498b86690dbe16bc35f823125c14ae653c84b5109e17ac2a48a7b10ae474c42a92a327ae1c1c2b791a3106e0af49fe85b70b662a1c54086dd257150061e286df09cd38be39d8e2ea7ff0a7c1bf53fba79629da957c46d0b6219d2951ca790d521a8c9da8a7f0fa62a24316865127ae1c2c42b8855109e474c40385eb0e4629f42a484b50a9629ec53b93fb27fa2a0c95783c5150e4a8c27353fda7ae15bc41c82ff106d4fee2d89317150616dc2d98a870da22a029fcc5bb0dcd0cee04b833aa2ab15dc8aa53f790c6201c37353f586a64ab29f9c7d315114fc69dc86e68fa71b5c3e953ef8e46180419353ed8dd24f56403882ca61b1b7c2d347d38fa62a14320930c94eb172c33186889017143c2b447d3a7aa2a1c9348a7527ae18bc1a8913922062a0430586110b7629e453e8399096a0ffc2c08803101620043e987e5082a130c236847309ee29dc53d846125620ebc3bc8a82a7d70c1c1be53e98e6a1e0a9f3c821103d4f569348a7514f229f49ea839927cd4f569348a7514fa4f5431a93e6a7ab29f49ea8a850a9229ec286854b14ee4f8e2488568a7ab49a453a8a7d14f24f8c9ea93e7950221cc43a854914f61b7428686fd0df217842a58a7724fe44da953d2a7074a0e1427353d5a7ae16042d885b315061b6c37c850d27a94f8e1ff84b527ae4f8a9f2c8090ff14f8e40587d30fca105426193e188da13cc2b453df8b0210549eec7d31015443e1d683f1221d4f5e9eb8a810d9a29e29ebd3d715124f6e322930ea7b3173437f53d78d9629e29eac54914f54f4e1c88414a7a30d4488653cf8ca218bc23d8674a79b192498753af8ca216ec9d78722a797152c53e53c986a61c8a9e3c6b305d54f163168710a76f4edc43253c3858a445c175815d024d4f0631687110e160d243658ba0a77f20144155349a692218a9dec5bb0b064ee437453bb8b7616029dcc80510854ede40c8676a76b14ec53e53b38c5a1c2a9d8c53b18294c1e3839306a75f460c33a53ad8d961c2a894d1291b89045e08b9218a757179c3d4808aa67f129425780f508d5045e08a81170de61bbc35f41318052008c098933ea6570f2c1e3915726554ea609d93a7822e045435f53a5812a03c405a474f8f921d3a123c247041219ac14a53a382b6137c09c44458c16186421f443d888a184421e44278872109c313450981da142424051538596093419e47578f4e1d5a101c597040516261d483a50c8e454a215c58908560e9a22fc59f08be0f229d0c6130c4a11029cfc029004a05fa9cec18f02414e6e081818302414e6637b93830c7e17ba9cbc55f0d1d4e5636c859288d31f243b2446388c611a29c9c0850a414e4607d84aea71f10c4257538d81f212b29c5c23b0e014e261f583cca70f182c30c8440a70b16cc1ce53838dee17c29c0c11324314dfe09385230da6043a8c3c62d230d4df62ad90a8a6f70f5c39d5379861e0dda9bbc4230866189a9bac45b01a9))) (q (q (ReplayFast.packedGroup 6 0xfbca0f529b87ca4a6a1c5c3e7071509c6307827085e70f941795159807a4562a85c66d019e0a72255c359095645e2a84c24306b20c9aa83d2b70e45536e16494da8243053c09043a38bba0e8aa82c62917ae18ec9878d70aa0717d42fd9350aa030fdc291417d847205f29b9d373074d0b8e0ae82e2a9ff03e405d54fd87e6147a38fc6490e3d0b8e171810ea9f7010c0a4873aa5f74bec0fe54f98da2163a924c0f301aa50dc92454f78d060aeaa7ac6650d1a53ce3088466a9e31434274534b87e24d2aa77c1550e7553b6a538126a9d703dc92654e981e64a1aa73c0dd011e113c2ad945d2203440424054e58c36189423554e38e8604424d0c9a1078a448aa70c0f908624d72a59c15f2966049a89ac23b2269029605280a30c4d537e07d823b0d0e0aeaa6ec59f08b20f22891c6872245536e163802ea6cf07949b354d9870a3b52a6bc0f5094d535633284050f3b190c3134305857e0c143ce8326a5771c1c95d54d38c86101490a827d01e6211aa68c3fb0829533e27e86eaa99b461433c54cb8d9e49a2419c4e90dba20cc27354c98af215dc35c86af09ce531e1f383c88537037c09f42938536186c14954c58caa09d239ec6450e79530e1a28a94a5834b0422054c190ae20242c351dd85664772a5fc245107551f61ec8383089651f29b5c14326d552f68df87ef0a0d52ee1d29497070e11829b6c11b26d952e604780dd016152de1c18e34a96b112c71a534d806e0f648df47678126037c0a2819b269a1d9c29c87a6a967007c00b815f07e6022aa18d431016152c62ae81dea95f0fa4045545981265162a37c185006203b40a2946ea95b103c24054aba37e1ddc0ec4ea781f23a9a9cec18303360762376d2850dd90e56047818f00ce47fc3a880b1072a4e72a54c469076d529e01180b4a94b1684107499993320762a51d42f294324440ef549f8312523a1d4c3f1075152761f583caa93710d405b549982c21bdc1fb851ea2cb047c8b281d6a92f0e141f283a4a92b10b4253549387de146aa48c0e9082602c2a47c091016138d61e983b28f4f05140cd8e35025d1d8e3d38762a91b1844235548b811e037406054898bb6521e31f868aa90b0fa41e354838ee60782a40c113027551fe0e1931aa8fb13541d9547b8216072409c547982160162a3bc3d9090151d6086944ca6f7011c9bd5473802e007c04542e1802a0074045410f821e049a168c2e105a21afaa38c3d3089612023abc757024951be021819b238151b600680b0a8d710d41d254698dba1b6c1e547b5808e0e0c3da5467847a17ba169c2d305c61afaa32c1a7285d518e2498984a8c319a42d4539b82964e6aa2fc0990136189aa2ec44f03560302a2dc77503ad516622680c0a8af0e0c2cb83b4a8ab071c943531b82b64c6a22eca490a96293a22bc45708ba189aa29c6c30e190a1e31f8a1484fb09f41438626a8a3134c097544f81f2108c04d80b6909b040c08f412182422134282544d82be049a895c0832255512e10b81e303ed00163e391bf000a0eca4f2c0eb13c950de04f827d01a944d607d91349dab0fb421483a4906320c476a81871db5390e7218193030e379a75ec5591d793ade04e91949d53037c9a64e6b9c2e053c72e4d738b6e35ca734c14d023d34662bb8d19286e0e6468e8d1b8b66346a68cc5bb0b6a34641cc8d7a9c3b387475483d91d6d38067348e011cd5388e0a9814b1c455126078809501a1390e72181851bdd511e8df86e50f4a0c32a22c091015d510e0af8522a883055c0858126a87f03d404a8ea7886202da734c223043a39a270ec3e107ba3a9a70ace1d0322061c70a4e1d9c3a060c721543da87a1cda6fac0e501da37d2a1ec75102493a1e00e806f016d382e02280411c1539ee04a80d49ce339c474382191cf539c6113821d1ce150ee0b083e90a45391e3b0812e9a9b396c0c18e4699db353467683991a4d2bfe57f8ec8a75f18ac9d74aff8aea15dc57f543995a2359c0b48caca86f15d42bb8d811afb35dc2d98d7ca6cb04bc702850495ff4d9457f94358b6e16ec57b54338e8e02faa18c74303b150be0a2812ea85b011c0218e32a8571abc35c84eaa8533b2475f86e51d2d2bfe2ba857715fe16d457c5427818a119aa12c32d2847181c294525f8c6a0e6492f54219d56130475f541f8aea15e41d4541da3fe02baa0dc429271f0fb41d353658aea15dc8ddcafb160a16cc5804f5787da03e421684ae944f21848838328942337e40c78e24940f03e49c749e58e7604fa4e2c0f9094d25c635786a707ea25c21c9c63507260ff420d49b18aea15dc04380850bd926861fa86870f7b03ec256473d8daa1c7a2d2c5490a7632ca1cdccb10a7e32fa005c04300163cfa173c73d0a09048e3058613053101660ad936480af00ac09d405582b6137c028c3e90a3d002e02b80471eee16940058f730db21712005c2e71e66011c7bb805109be3df402b84c10996002c003805500b21b5c09187550eb21ef43f8839b0a0a103c2aa85371efd0b9e2d280471eee014426f8f7d00ae01147ad82e705c61b4c36c8f571ece17147b989a11f0208c48dd49a18dca15fc51345c5870a0ea22d2c0471eee014426f8f7d00ae01147ad83bd07d60f9c1f291471f023dec7b98f570aae15fc36c8569140d014602b80471eee01442d28f7d0b8a021c1f2813d0276) (ReplayFast.packedGroup 6 0x58862dd8dbe904b1ff439891d5065a1814412561f868e1c3ab0ec34524d9586e11682baa6174c2c3855619a9fe558434756178c821c5a8efd1d123bd07e6ac381f8ac2b0b5435f5613878a449ab08c03d00760bc2b07c69f064d54be0ab952eac1b0f1436f86692821582e3f9918982c655b23bdd18123125682161c5cb262d0b0616182c10e4a1dec0fa4d878aa2361ab04cfd121ee13048745607896a45222cec2010b39581632f8722a6df19449b756038cbe402ab00c7ad2c0145268a486a1106e4754b00c86327dd57fe8d1958f10c145263029148abfb57d42a9854d1a7557ee0e981cf013a0352afcc53121c157de7b581ab209d57d65bd854b16b546d633391b4abe732fcaf8c54b192957be86c90cf09823efaaf6cb150a9a2faaaf5c3ef0a4557a6a698eba931b152c4c655e7a0ca3f440c78f2aabcb3dac0de8ff8aa7f1224a9f55e38c861224ac055e18912101421f55df814a5662774c1951dd157761e19410980b2ffc2da8c04a9a30fbc1d6482390465342aedc46d08c5576636a95d78c8a164aaeac4fd27e31b1cad085bb27e1561e01f803d0b2507e60fc9586aba716c498b55d187f61962262c4b3098926660c18998ab9f12448d955cd89ee212cae284c2ab23213c3f9956d096a21543f088570fa2564498e55cb857e44caabed57d06594d7e28b935eab930f8439d55c78cda119aae2c5b107224452ae1c3db2979570624395628b4f1b6c2d3519d8c7219848ce55bf8cc220829ddc6e7097e4eea195d1250fe612d40b4832aab7b013402785aeaadf193cab755bb81120832adcc8550e1d56de1008826ab6b193c2db859aab670304ad8d20503b150c604880e5030a50c2ad7c64722292666081814b133156b60198037099156ae2db86e8ab53303c60993171835569e23994d0ab4b030c07e55a38c6e16029eed3dd26391f9626187e5104919662b786591041212e363884a865714a4303832aaaaf1b1caab52ed89664bb2ac7c6c72b1d56563299594ab430e649dd559f812e05faacec1692ad950963f991252849566e01181268fbf210c1c887df098556669b6817eab2f021c04285f2ab2b11cc33a53bf8ca616ec315839908e64eec9df8674ab271eb4301c5290c0620daac8c18909914b763c8881904e619dc0ff92dcab1f15bcaa344c589ee1312ac6c7f70ffa20dc8ea8605065d562e1f783a4a2f70ffc8bd558982ca05ac5754411882219e2ac3d3952b06163aabfc0272afd56161c4958387e20e92ac0c405088155fe0158180aacf0e64ab3557d8d3a2082abdd3a503a155e6056863d04d155de07b80b6a2f745ecab64fbb9f763c4c0c7904aaaeb18f44105573a3a6546a7efc19520953d2e7a981bd1fbd3cde79b8fdb037a3d2a79bc1a703563cdaab8c15d26c155be2db8676a2171b648854ddb9bbe37542da8dda886f16ec6ee4425884a10dc313556d896a55aa9dec62b27793b860c881931dc155ae1ff8528aad3517c05b55678c5616ec9dd93bf0ced55963a08802aac710148d9556181ee02eaa9ed53d06794f96366862b0b7612d41cc83ff0b024f94294555f8caa19daaaec6db0b51442e32391152216163a0fcc1f9005d466e013919a870f0e1c1d2436b86d654caaadc06b0fba1202aacc58f0b220f941c286470749555e27b86ea8787013c1e1802eaaab08bc106555381f24932414c801105155460ad8138aa9f12d4294554d809601240e9554ba92e44541f5940eaa93486427842cb8596546419f540fa81e17c488a5547896a20d2aa2c0cf03a1442e0fc910aaa87190c3328405242a11849d285c5087d46ce33691b2aa8309241b5833eaa7f10143219215274a1102422c3ff0c1220848ea87f91089447636b82c5264a4474a9ed519269d54ee78b90232a73025c05c471f8a561c7a9a7c2c52a72043488b934f05d954e616293c303fa021411a812705d941c683882611e3d4f1e35193c6aa6f202440c858304b219daa9ac159027154ce1249160aa630314231552f821604e2a96c6010e4554ae5688cfb015a2f72a94c5b12a4f0a7c34855258c661b242c155238252073289fc49d227d54861a3834514c1547ea8c9152aa3b16ec9a4d34923014ede328862b230216ec9db551b8b6a4882a8cc025005205e29f4c2a504824fa4134551786f60de414f830727db4fb433b433b8172026419d5339a6724602907c4a1241d54565b4854d1ac9544e1b4837a9ae716ec6b953ab8bca4eaa9cec62d2a0d4dbe3169170853706a414d439582960e523dac3d10f690016023800493430f9c4d052bd8d964af23b3c1090ecd1e9e08487a68b4b05149ce439b8b4a0e6a098c07902614ba608592e8a66b191c99a535387da4dba8a4c5fd26a520fe04391488f1719543c5483d806620fa115c22b1079542615f9508a9ef08eca7b5511829a0492a87c14d109951660719458a8bb038ca2e545787ba515aa28c14928a14d6606e935884070874101539987ee4e629c1c23d27054d6e1f8935a88570fd421554dd87d65372891c3f5224551ee0ab947aa94b08c4a52546b87de51aa99bc217266d4f2e20393caa77718ac9dd445f87d6117a53ac63f14e950ce11981fca07f038c81f509f81de427a985c62d261520be0a1882e8f2b038415594330f2929ce2588a72a86f03cca1b400b8082002a2e2c3e50b8939ee0788e7aaa1b)) (q (ReplayFast.packedGroup 6 0x135c14f83af2bb619e2886c6c72c8144166628549197142160b195449b932cdc98b8b428a3b18b43858855100e1ba428e91868c47188c14c4dc186d2551269dc5b70ef1343636395c497c71c8c18fc8610e564afc18f870e83f318fc36c81f8941b57c412195270f5d20d625a85f68fab44948bc478b8b6e08043c545cb86a21b5c9879119221912deac695932c7d0e4e89d84b32ac907c63198eb4805b00b42e581f106ce0d341c986130c8a1b5c162953c87274c3c2e541f18b9620d469d930f057e00b41a986c70c521914324908517c60d0caf882430f5e475440487d10f0e219c8c08a0b141a34346e09655220a55e42b6913b0b7a0e641c981f10d42107420d84b701de0fec20087250faa120a6d4c66b261934ee41a85cb005a0d4c667918110ca202498786c70c8a19246658c830b7644ea41ac7fb0b9700b42e5883506ce48e401683530d8e59046d2854d171120d62e5802d06a620d46698af51b9a460443091072be22fea41ac6c7005a0d4c2e5965b057e20d22e5c02d0b960d9c1b28d3b0d8e37246d492389b93213c2f591ab2ca631626d4d25925f22f122e5c5cb1b5234ec01683530d8e372442785eb224a2b8465f961d24d9372692c870f15520d1c6414d3b805a0d4c3638d3b23e60d941b396431b922bd40b38b8ca3e734ec2e5c02d0d8e541c66985cb23e5541e25a83530bee153415f8b3f06d258ba69dcda9005a34ec1b286c718b246ac430872b25f22faa397c72f256934eea83802d2bda0dc475d836916f6154c69d55edabda541e65f8da92c3a541a93cd50324f158be60b91ab10c21cac97c8bb6abdb00b41b48cbf1b522dec2988ae102f60d1c0b29020aa0f3164570834726a149e68b886011d6949b61a393eea35b1994af44dc9896a49e42fb85270a9a57b434e91ad165531ae331926c8b970afc01683530d8e36a4b1784b52bfe2e346e4836918d646ac43188370ada370c2e593170e0520d6b2085f7096a36922fbc8350bee17f4a83565d896a4b5ab2dd641199d4eee31686c70e164b5c42b88551012201c9dd55378b7654da262c6c70989596611c915cacaf01fc15d564b858a0bc408693c2805b00b4b1e964aacab2fdc0568af0aca71534595439f89320e7c21d565186220c3c8f0808b093e1a3a96bc56d25ae4ad2b27c5eb2355592e01692db069614c486d90e106be12c463583491749590e93c923aab7f0efc1c752798a9a4afc59591c590c246aa2e7c25b1e5507761af91c483b700fc01c8442805b076c1a881db2272077415f802d06b24604adf88610ca249e43638da32a8e181441d816917c500b693c81dd1b4a15345c48359057e076c38296430aea1b5432295ff1b8a152c2a48d471b2219a426386df262e0f142e794110b5e00b49b381eb0b12164ab21d2790d8e07746d28dc1096a0afc2b688370fee1eb41ac963f15e157e6a2084e8abe30d0ca84508597ee1e7c5fa4be395e22bb43cfd5bf23010c0e12184aa845708043d6879f060507b62a48be283bb08ac666865703da0d7c60b8361167e076c3638cbf03ba333c2db8ea1105a152c64a866d019e421431284050532320c14f862f0ced42168d98bb708da18c433a41dd8c820acc33381dd0d1e1224af84ea18b6e45fc40395b505f21ba20eec6410566199c345868f03ba590c1fa80cf094d08ae0f6835f182e0d8459f822b192a131c1cd422b8a9632fa0f6c6c724f2333c8c0886510c621848e9880703da33342b795ab2b6a0bdcaa38cbe83db4604431822b03b61b1c36f8cbf0a9a2cfc2a58c950cd24c5c1e284c70b6216bca089367269207b418386d706a20baa263c0cf2c9508ae40381db0dc6146465984f72aae3a84425830705ee0af42d885bb210a332c36b83510c8a163c263811d045549e60ed87fb8c824c3a0eec081018649e20edd5f906b21fea031c1db00c60772b26c62d0e16592642b885523a6201cb2451b9891246e2af9ca8324411fee1cd95f906be305c1b08b3f19a61b1c65f95f3096a1c84067964b199a15bc3fd8ccf0c5a16dc3858855100e4b9417ac2f50dd11fee33682b3242a0a64641823f07fe18e43fd9258ac9719b498b83c5224e5394231840505320fd41599390ac9356ac17c95b4ac8f04cca805203902e480c9105627868e589cb0f5645868e572ab21c293046249e2936c63f24d95906328939c9d431b1c750563f82d2508ea11832eac3b0afc65f53bb8d8e16ec9dd51d184860d14b0e91d1064d58f61a791610c264c42b1dc2432aeb0fecaba4ea1896613dc7508836a4e71b1c939478f8f1e09dab1cc2012b690c861908820906b20d441b886110aa4d1a052c0a502fd550e2449542aafb0d0c12186312af957362bb85e91d91571625995ccaa4f02b41cc863710121f443c3913b083a55e42d8846d2a4d21461598850898f13dc25986c70fc2201cae284c6a6a30d6c32f824526a15716ae2884a944f05941ae8a270e4558de15293b6ac6b1f6424055bf8b7615b4363886510c6202440393bb106d49b62e5868aa3bf0d148ef926c8807100cadf563385660a4ab18c0cf03a558be0cc923aac5b08a48e0562b83de099a8c6c65f2319445631f9114a68f4d1c385562987420e3ab13c84f0bd644949f756258b6a20e2952d317254a5002912c3450c764892b11c54916e14afe3fa872b257e553a929d2530e1d) (q (ReplayFast.packedGroup 6 0x5941858d71096e1f4a451c79f02ca0d6415f86c702d620d458386c706b20afc3cf883502d60594538802d0f3e0d6415f86c7106a05acaff847d02ca12dc5818ab1093629d23cfc165099a0c64156879e8fa70594515863f11ca059415f830b15a633f41a1849b26a21f4a3cfc165114635a2292d2590bee149442785eb224a443223ec47d15760d6415f86c7106a1e7a6a5c347158d2aee0b284cd06320ab423ec47d11c92a266b8883d159128ae6c1883d159d23960b28bdf11475484b29483d868e594a23ec4b708fa0c2c0b2879f1ae2360c5698cfd02d2126c32192390fa72144625479f82ca13341ac82bf0d8e15340b58a59160e2bf42b695072a8e471454444b7896e11f22feca29145637546a78d97092256346a544b7881e0c2c0b284cd0a6a152c25b8ad30686436a25bc40f061605942668359057e00b40b58549160e2b0c56f84911016228c6a5447d861605942668319055a35a2185c3452ca50b9e32f8245104105ae0b484b682cb172c26683590aaa463c89c81652302218c40385fd02d62f545e088e511c22f64362951d275e4fe42a4830b061211e423e82e682d70d648c08861220e19bc15f82430c625954af8832f149605ac56345fd86b2460443087f5099a44e48c782bf0f3e17f45f68a692b3a2f1a2fec359057e1e7c363918110c2441c26686312be22b8caff854b15ee152455d8ad92ba64ffa0b2c4cd0ff605945ed8359057e590ca8a416586b20afc0b28bef2c7612dc53641658d8e133489c918f06b20afc121930f0c2218a42fe87d3107a05941a18a550a9a2b9a0b2d149204612d4573816516fd20f68c7855506b206646d9951306d25584865907106f2415c16f883d1f8d1f4e82a834315f22ab457387d30ada0ffc87f5055a6a2452425a8c5e9b67090c1ac9023204a20ec1a183690cbe1f4a2fec359057e0c640b1817b065e20ec3d685fd0cbe195c32e8837096a12cc62f8d3f1b66362c06796129e3b41540c98f1ca7f31b149fc5655899a0d6415f82432c8619448c084ab10ca0d0c56595378d8a54dab21cacf06864d44865939986d2311a958c4910acd12de36384b5096d352e248856906fe47ac3488611256208f49cc4bf38cda590a266c341099a594c1a88d4b0a762fca6a5c341099a594c15f93510aaa0d4412184ab0cae197429f853b1a9648ec6c78c63098e36dab00c5511b1d474615989d8a243126c8e84603815a18f489044cd86a2180c1a096531ae213346c186510956090c5ef44cd86a2180c1a082bf26a2594c62583592c02201c1598bdf048612ac32b865d1afe34ac635849123d635e434886110d8a16c495891490dce13346ae56538d8649e2b21c0cf052d58fe32091eaac772fbc0b48a6c898f0da4263562f88f64ebaab5c1692ad5589e3ad942eac0f0f14278460386a2180c01686c709fa0d041ac82bf2c02201c37385b1229212cc25a92792c0e2fcc6c78243262e12ac32b8db6a37319948dc56078d8e0d6415f9149096a49e45f98d4304861974255552d8c821c4a301c3410d8e49e41ac82bf06a2180cb038bf31b7637de121952c8c070d441a086c724f20afc3018aeb14e212d4a8487ad106e4b942b68b0315fa29d42a58491158528362a58ac28c070d441a086c724f20afcb1387ad0f621cc430186c724f2589c6fb8491057e28349a88c62ac4f0d64968950902d22fca6fbc2bf0f5a1ec439886030f5e474c4ff8a011a8619748f195db1bee159cb1386430a6937de5f9849b29fe14d4685963b015a37dab13ca0d0d1e1a4463186630b6248846db4603896a05a430155edabda1524b0ec54f156d57b656a854b156949e615f835924f157167df8f9d030e064c7c7935d1dc5229e45381610ac954b632884aaa9fb184430c868aa3a3190c42848a78aca53f42b348a384860a7c45195f106861ebc3c3957912f625e4ac948a39146229cac95119831a3bfa886d52d065d25a6ae286e8855b00b48e882ad19921b1c88c8cb10aa22cf4a838c1506be197c8d5886510c621843c888070e56555c4259259060e16c4640837f27f60a7c3318bb512d2330a156ccc9055a3314886836106be2cf4a838c14a21b33241568cc5221a30548d588610e562a4c98f8bb4a21b1b1ca838b3d176a2a4c664863b0692469c86d8553198614d4a048c92855b24ec49e86c70ca218b4886835306c20d7c59e8c152a260ab415883792a2e0c442d885b70116330c1de8da8aacb0dfc8b48378a97f126c34851d18d8e52fcab282bf06b2589c8e88a64aacb55946dd53718ade4dc49104a0d90a218fc3218bf31b62342c1a18a0cabb75634ac9849b0a1e14d42b255c58b62483c3485593856e483cac6c80b0ad2142c8f0556595d60afcac68b832a0e318cab29350ab1b2bac0cc816502f6408cab2c34317e554f624d8566aa0f0acca8954bf86b21b1cb2094bea7ff460443288190ca24d2433b830727fd52fe1ac918110c2441c986cbf32be22baa3f2c56d07321f92936c1cd039e0da473d52398cbe52fa8f9cb232c1a2cba8c4c5531a8544663639105223246242a48cbca31318b42a596410e1615342a4835306be213c59d8c9118261fccae09545231231fa88cc6510d8e3324658862d096613dc886835306c20d7c59e8c150a9e324cae080cf2a8a32040e992590252044c09d885710aa056440c87e706ee) (ReplayFast.packedGroup 6 0x469c430862d0c721caca908cd72242321265bc165152d31ce48d830b005a1b6465b8c7319be17f436c8c731afa375e430872b2a422b8a6bed1a31b5531ce0b285fd0a9a1b643608c73171e469c31d8b1698e717f42a586d90d821aac63991a3234e218431c92bf02c6550464295c1192d32de48d8cb712364b6c36c8d7d1b930d8466e4d7d8bfa1b646be878b1b2f541c16e8ce09afb195c360862d0b6e461ca8b829f1aeb0b741be4d7382ca325a670c2b306f9337e96d8cc099bb05945a04cdba51a213cb058dc0923717f436c8c6d19b60d4c48d4cdb8d82469c31d8ba692371b642fe830b005a31b462d854918a2195c36b86c102ca246c60c8c6f069616dc28e491b923624640b28c19199b0d2caed837a86170c2c36c853b18b5330e9448838861717f436c853b25b60c2c6604cb782ca31ce96d87f4950718b42db93d68f17059466b46058c5a56d4541870a8bfb1b5c36c86d31bae35e42fe8605005917f636c86d30dae375c65b86d90dae17f42a68db08bfb1b5c36c8b930da6375c51486ab0d460d9c1a59277255a0ce4a098c730c36093c6018db102e60d7c2a585491b2e17f4aee878b1ba532de0b28cda99532cd41528b1c993305946424c879aea36042da8d7a983735cc6be4bf382ca2a4a5a1c5b70b66375a54cc5db0d21095612a841a929b11844a5c3e90795201631f85db291248f42c6868923b21bea0c0c09d03011fd60ea8b4287774a6426141d5998607542a48cb683ab07542a58cc283ab330c64c8ccd03aa0eec24892a7256107566548ccd193207544a5894d24e2321c1ff8ce119ba18bc3fa911f19be37242b4846d091a2fcc402882b10c219d439191ab0b620d4c60d8a990cda033ca4b94e50531201666f8cdd0c5e1f3440284152b420e4466a86450daa503a5f9c46d19be18bc14f91230cf22a645f9882a99c31244ac6963e877733741dd8ce0a54f37242b4520187e6118a1ddc62d07753726287894b0abe4b846e48c870c86330c2a58c99080a199450a91eb242a118411d92009b934b842af850d19be142c28784f3129625346618dc923c258fc9534dc99b9232a2970ccdd0a1a337c65492e1190e18bc2798b4307764fc49ed8cd496872d0c2a68cc2a5c333742958cc319c218b41dd854d16853726363894b129a338431c928d10aa213c40385eb0dd61b9c18385b125c21a4c66e83bb230237241a9836306fa498c60d52e1929625342a9865d16861c8c1dd83532b260df2875c5b122752a669358cd50b760e6487547f587761c1466e81d50dba1b3c28694cb19521be437e8c871532330c3fa8568a54f152c64c47f587fe12d411e85b108da0fd433a92a70bda20ac2ba87f50f9a0b8c2948419030a549288fc3bb19ba075494585650ace3354279850d08da337c9fc85bb25c10eee1dd835319ba33840ea939d27a633821ddcce1223e306c1dd93d38d864f4a1ddc1d512962534385884f0fe6330c2a58c99019e19b4ae08dc103a6321c0b1813307fe14a434d8735047e0a64931848d0776118a88fcce1223e4f4e9818cdea56f593c427511fa3561b0c95b4bf38f9a4f4a0eac1d50ca233720eac1d50cbe306a0eaccc303aa4e7c32e8c9917e61244666c53b19992fce88f820f0cba3264067864d08ce18941598bf2a23f197464c864d223e1244666853b1985447e15780cf08ce53d4312823117e5075632e8c990c9a252c4a680cf05660da414c829303aa07ac125911f29c909e611681eb04f2082aaf0c08f017d04f609e81370dba4e9aae9c6cf0e2d57361f7803f009203cc0be55a3a1563ec426090a0aa4b416c83184c11f3949ee89d839927b9166e05c9539049e0cf225fc8070d8616d493d86e72b46166c25f82f725c91fb6a9287ed25694ebe32193ae873f101c1cf55758aea57328dac70723695486365961e9fbf063c7ef42cb849a0b2a098c07102614c263669308aa2b190caf0513b8d9a44ea9c1c3f727054ffe8a6808b0092118a73bce7725a14f46afd80f303a508ae15f822b14554ee609d802301a9110624d8441087a4e1c20383a927f54ebe24d868ea6cb4e9442995e0a6af1224230534784660dfa986c6d724d14c16a2f924e8e3b192438e52c38dae4f42916cec3106d44363229586a0e301fc25350558b6a49cc731d3b922b5375604192c29b67033c893471d86a21c72411c3fb10451496292837c8f1f08043c7951a9a9f4ad4541951a95774e9c09b4a89ab1a1a42517c46d0ad128ae15f8a2e92d315b49a293f891cb04049ab48a5848a0c9a2b9c6df2c0d15c62b98dcc874f0e141d3416b89f235720b2c35902ca05ac2aa830b114a468c2b8853b245a14fc91d8db7098e363a452c16502d60c2c43091070a764c32451c4770cf1228623d862f0cf11f4e32886748f3f03948e047258cba55d2302c53b1b6115ce29d8dba8ae346ac29d8c628617594c185834714ca14ec0b544cd8a762b9a23ec84310821cac2f59346855b1994982416f86b259020b6c14926c905ae1ac847d230221843288165099a0afc18c879f0d8e0ab42a6816b106a551c45288a10c0a15c42b9883b02de05b4392877100c6398a3cfc35923022184883879f0d8654849b7479f97be57c45694525860e0c3c1888968896f15b431a82e688fb228c3cf847d02ca12dc544816506b20afc5ef86c30a4a1f4a25bc8a308fa))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc36986c1252e29ba303c3210da628542a98bce84ab1f441fd82550e490ff630382548583197c18583990fa202ac31983210ada1b4c36086ab05820d6c1fe84b71892106c3038bf108030d24a9342c18cbe0664404830b227616c498483990fa202ac31983210ada1b4c36086ab05820ff425b89fb1892106c20086072a4d31260568bf093f70d245f844018f221f4420e841b08da181c20083fb0d220a7c13a827301c603048f49336896f0e64319931d2b221c340c681952ada45f465343fd953a0d9c63992ad15d2058c11f917a85830c2c36984b707fe2ba418584b707fa10041ff824510124c2489d8223006a02ac31983210da61b041a38eb52a4e27ec1604a3d8da60c8436b8d090a9614d49588cee8f972b441a48bdc8e7f2184395830b256a02aa39ac54b16bd13b68d58c6085bb46ac54341f3848a100a055c6d70da636f4190830b0db2152c6aa8cd51816550c36b86d31b0a12d416e8c7b0cbe312451e8a39064219bc185856d0d82347c638839907fe1554410873f0e6a1f8c3e087cb194e130c984913b263a10540a783e303e602ac2764cd58c6e302a638c6d30dae31c2653c4b50732132264cc6a90d4613c216ec6d30dae0b745ce854d1b790b761908c9905ba541a64cc36919c20c82638cdcf0a7636f2624c6d70da6302c1218c4919cd31be1cc93dd2611312612092db18f5311635486a32a92139a616c34706b239da3c2c2bf0f0a45e251ac34722e10c8619086d3185a31841af8a350da60c846dc86c12c8130b619086d31b7228d4360964118570d6496d8cc6946b0c8436986d71b7913d627a8da094670b741bd481f8c560e64615928c86431b4c190881f0a76372a40fc6d30642207c18586330d821aa42a6853b0a9615245c58d491ade364c25a8cd7256a371c42b91a723a64b5c17f9198903f0c8436986d70a76373a190cc6f06161b4c36b86c1064231c440f8d81188a3124491c35f2c81207e63886c10dae1b4c1858c6f06421aac40f835306c20d7c51a8a33080a121cae08923183e24841a592ad18e6504c30d824f02e61524230802f077e315251acb4725b62cca519ca33183e336c6454a33a5b631cc6428c2c903f31c418586330d821b5c3698c6f06425904671881f1a3a0e645829591263e301a40fc6d30d8259041a58a35146631bc3558405090e207c1b392ad18e6504c30d824f02e611842a4802f077e367240fc6d3103d31c636086d70da60c2c63783210d56339c96d8c7b06be31c468f8405090e32642a68b9c99330d2c51d8a3f06ce4ab463994130c36093c0b9802f08c215241df8da098e30d2c207854d173a0d9c584853521920cec78e43218ada0c846388d85096a0afc3a088030a923684980931721d6347a638c16f1b0212d41ac82bf22620d1c582481f8a9a2e62190c56d18e218cc0b78d811bb212d41ac82bf0cae20dc40f91310f5a1fdca118527064131c62b68d851bbe377425a82bf0b6615343a09371173a200c63d913b2b82347a637cc6f18e2152c36986c102de354a638cc6f06161b4c2a58c9d25b64ad495b8c3a98df1b4c36b854b1aa9314615294c4988b4b6c6564c3781f612a2615d1912b4d2e46756913a968313d48554b2d90ae4ad2540c1030bfb052c8b245f786d2365a18fd5430a690c2e36986d9061635dc2fe86c1063e336415f8daf096a0d642fb431f8db20c2c3698daf06161b6436992db18e20d2c6bb85fd0d821aac18f833902c61e2e95f91c4863f0d9c2a68b9086170c2c36c831f188a17f436091ab10c21cac97c8bd8863f1b64185816525b6329a185cc99063e0c2c016431f9682213c2f58855100e215c3c3878b0bfa0c7c36c8c9915022e9c1a48b2d0e464604300865d18de30dc2489543192e30ac62895792a52212a596c78b0db2326448c831f0d561a8c1a9816518320d2c19b94130672186c1278361165a05cc62d95dd0a92314264cd2b71681325e36086a925492d0636c85fd0d820c7c5a08bed263e2b8a5a0d28d0a96152438592f926162f349999409178d1e2e96d86d90f160da464b478b863e1b6436086a919321e2c18386eb2aae13cc66a94011ae6152c66f478b8db22d04670878a992f33742a68cde968317f436c862d1a7a213c2f591811b92337c0b28b40990b058c5f14b418a962d046428c97210a2f8a66fc16519bd34f62fe86c10e1532662fe86d90d82210c395928d193244849d9878a9a0f18b49d64cd7a62e5004b23857299ab059465a4cb78cd24f225f1d56d22e64a32195c65f06b6402ca90431f865617f436c86c1063e2f8c1a983670cbe1c8c430872b196e4be42a68b16996f0cac32f8be306a61c8c43291d30db236ac10096391b5a17f4195865f17c60d4c39188610e564a344328791063e0d9c36c8cb7048209cc14f8d0716fa154c75d8d3c996f1b645f64be3865609b418f834b2826084c5f1831f06960cac2fe86d906be2ff4865834915ed2f8e1af92d2863f0cac2fe86d9063e36ac660835b1bae468a18fc32b0bfa1b64360831f06be32da18fc6c10db217f41958be306b60c7a5f1c4b519aa197c1ad8be30bed0c7e41a831f234532de3fa91a70c762ee2639c34b0671246e942928c86570c2c016891b065631ca5a0c54b0a9a325cae08b4086570d4c2fe86d90d824b6c65b8cd70fea54841a3884f0bd60cac6be4cd7a346) (ReplayFast.packedGroup 6 0x13bc40385251b2e3312292d2b5109e17ac2dd918105ea4eea277c4ef061512fe96d831f0a4a0efc055830b0d561a8c48a891706960d9c63992ad282629cc0b981750c3600bc5d1931f10ae215440491d3097e3174a0895dd078231342a78c348a4b0c2c1df86c1256a215c3e892db0a4a12dc53945258d820c2c05583bf0a9612d496b92b510aa201c42785eb08024b6c2928c2318722424483885e8a4b0efc055830b256a213c96d86c1096a4b5c42b880910aa201c2f5840123a615242928c53192e31d45d484bf8cae12fa292d2db01560c2c1df92b510aa201c29d802d0a921b6436084912a86309c482890306ce563429244018b760bd48c0431f8cbe0c2c36b864b063e0d4c200854b0a92166c64f8cbd0cbe02ac185872310ca218c8e988072a36325c0ea459b8e5e1c8a200c41519910c7e18f864b077e02ac18586d7005a14ec2008cc8863f192c18f865f01560c2c36b86d30b360a7c055830b0b7618ac3608d752a2d1b4e20a8ce48b370d7c9db431f8d821b5c18580ab077e166caa686d90faa0c7c369854b125a576c64846d39276576c658459b89ee15242598cc9256a21543f088070986212c9fc83990b6216d46628c810b360752325c26d077e02ac36b86c10d560d2c1b38339255a05cc30986250c96132c29f84b3005a1e2c36c86d70faa0de418f831102764f42325c6d30d560d9c1a5833902e6504c0ba92ad0c36192c0b1954d0e7e02ac18586d70d820d7c8d588610e561e3c3e58377060e547495a8dba8f970a7ca7593b71e3e432c82b819315cd1e3e1b3834b0dae1f54aed90cb13fe23a41a4888a8da70d2c1b386ab28260ce40b1817302ea4ab430d864b2a9a1cfc32f86d90dae1b042a5878f0faa576c18f88df10fa267431d86d28f1f1b5c055834b06ce1aaca0992ad067205cc0ba861b0c960efc25a86250c2609b4360878b86f20dec183830f057650342b385690a6a13cca0387df0dd50c7e18f92b08e7f0efc055830b0dae1b0439f878f0f16366c3e591aa8f1f152c13683bf0dae1b0435194110f1627ac9658d388e7f197c6c78ad517c218cc369c35f069245c2325c26d077e02ac18586d30dae00b430385310a8214ec325873f0a320d7c86f473f8da61aa43518cd713125772325c26d042610046db835f210d100631992b727590efe055830b0da61b5c35483bf0aaa15142a0853b0a7e35a45b28d231aae335c6b1816519464b6c6a78c40877f10041df851d8616105639791aa880302ac1df841506161b5c3608c43188215342a48165164a30fc608873f06960d9c62384010b7614721dfc4150dae35a436b80ab02ca32bc1a58c4b06be197c4e489c706161aac351854b0a9a15246958b6d1aba0d9c63992ad282605cc0ba823f0c3657740178d7f077e1e3c05e94e4882b02ac36b864b25b61052325c0ab0c964b6c519464b8156059451e83530db21b5c35386a525b6328c2a5854d191e2ce4ae0866d1b2e370406781d30c96044c0524a3d8d824b6c651854d16720da46cb9641195528ce0b28ca4933719b436c86d30d521a8cade9401078a4c5c285850f0b5e3114118801728e617cc90780c708c5265e4cb8b650a922d8a4cbc54d0aa2355a486c66508c1217e32186ab06ce0d2c63992ad049e09343ea837902e653ac30d802f279659423edc16519911f56519837c8f97465ca8d473f921a242c0b28c1106ce3332392c165193d181e27e802c8bff059467245c7987a315c9808c768b37198c9fd456198a64b6c65c44ef90aa4ad2276cb3b09634b6c5934449966e4b6c591441b86920d14547441582ca32ba200c6510cbe311a1fcd2db096109565a492db166902ae12a853f0a761504055830b256a213c2f585550da61aa41fc8d411b1a335c6da91a3185613b21fcc2550a7615143698b808643096c84c425581561b4c360825506422fe41fc92db19a20ff61a2927887f31b4c39f825507f20c8605583210da6126c1fe912108022f3c694899b132e30ec6a085491a6e56349d786911582198c2d8931f2be63542200c6d92a850ff61fe8321224202ac36984010a962fc46b38c6115d2154c1208349263e2e044278367224a45e466344018642448424d86d30a962fc463082410da6359c18580ab0c6615b45748349263e215c427885f224a45e466384490696431a1fec54b06421b4c890835f18c10fe68d58c6884ab09543698bf91ade0c2c6878399015618cc3608af3263e56446d34255861602ac31986d30d8209541fc8341069632b45ee82430e1a1f5442743f98da602ac36b86ab0f9654ac29a8f132a72166ca1c902084ab0c2c055825516590b0629a856084ab28f419086d304aa181c16085f717550956055880906164c2489d82230b620e643e88633064219bc2b686c104aa0ff43928491189210541fc85ff08021a4414f82b309dd10563e88821082a106c32b83e101d2171c3ed848298930c84392830b015618cc3e8839910124c241fe86c108020c842488809061644ec2d886910da60acc54382c114ad27ee1ac8c1e8e4b0c2c05586330fa20e64404930907fa15b412a83210da61b042008ac089df1e4419086d3150e1244332836309de09d2303c30b0642202489d85b10da61aac58d86070c1618443098553179e124434882b305722eac1b18725177a0d2c956833d28aa119a392c30b0156)) (q (ReplayFast.packedGroup 6 0x3dc66bc2e1016933561fb823b10f92e463198b9099a35084713420d8aee15ec15b82b30419333635786a70df9325e7368e8b04b637fa647c231103532362ba8577010602042f6459b8aee15e42cd4c798ce63a2a63bc5750af650ca63ac6fd07ee4832639c1131d6d31c61fb85ec98d30fcc2564c5d87ea21f2629c0ab189358449834c4581ca052c0c781d6987f0fd42b44c3587e6483c2914c2f87e64792615c02d0839255e832855b21e9252683290f70aba43d24a1c60b29e524f66ff8e27031e3992497c535125e3caa2e7c039007a41dc2e790ac87e30fc4a5d49378bca179c045492fa0ca063c0c28fd126c240b2351c6a30d522fa2495cc351856250c02780491256143449b8949127a24ba4a8c4a90abe585a4a4c6cf08c6157c38b89338c165232495c957126630bc61a8c2b1286013c02484f308c6405c61e855f12a224ac94593f1129130d66158943009e012461a8c3d185d24f62a3893c987b121c2314c3592ba24ac61a8c2b12860124027892f08c6157c025893d0a923dfc80390651d522f8c4994c35986a2544495806f00ea111c2548473009e012461ccf7b08a643ba541c6c3150530d6024804f1856250c80b8c2f925e152c49e4c2b8a7624f2613c665009e012420291c298470fa41f98460980f17442d343c787d2016426f802b078d2fe65fc853f0a9236925fccd910a76362a5f4c04b009e13c25e7cbcf0aa2153c5ae4bcf96ea154c69a4ba384c602ba5ccc18f011e56ca5c5c04f295d076e312861303b52db607b80fb27412cce1b0835f16652d8e29d854517012c161628c728fcb1b343f24a3d9b7214ec2fac5f5173215346dc473f8cb61cfa2fac41d0bea2c123cbc34504860d6c390c65f100117d66038db9147a338c0b48b6d1bbe18ec2a58d530bea3474ae08c7906b64b6492a45f58f2e1cc41a18b632ad61c842fa4b6d868636e40b4930d1a3a02b41a8953a96c7090c1a1956b0c7a1a6c4224b3987ce12a251ed2db147a377c596c3672c792c8e11c82ba947b4b6451e8c7895e718ec1a4870c947b46ac430872b25f2301a4ffc3592b9527260c78f0c933b034494392de914b1ebc34c88a493371014ae34917a346465c41c491587ce0f2a484c29f0525107620e8da6920f12cc8a4441d883a172c6e7490584860d0c422488b881a032c235469f909e1c4220ecbf915e61a7c66881690c760d14121841d21f917e634d86950d3a44c220ed1d510b61c4220bc41d0bf2105a43ec5770aea17ba42fd1bd03c120068b887230d3244223efc3452a111f561ac91808f9718b43864797868a18ec12187b110b205a4386869906591e3e34c870c8e7f0d5451582011cde09ca34fc73f06960b1434f83388f1702ac9b3820b045e0baa3bfc23703f91cfe6d3873f0efe4f34297477f8e7e15345c583670e351cfe579873f17f2373c1a4853121c20cc486d473fa5b60d7c634469f86ce2e2c2a68da68c03025c01745f58d3e1a5c30085f51d691cbe0e7809d03a51b66055803d00760bba36bc48b284d1b4e05582c52c225012325c165167518ae05582eb05c60bc22dec40526ad0aa60b28b3c8013087c15487970efe1cec00481f4872f0e5c2de85808bef20ac39592588b8f198ca08459b87d60f222b0ce63227514960f382508a3b18cc9a192b489df215494644ed893614d225fc34b06ce0de220ad0a10afe41a21dfd45f01690c2e83181931e510bd629f8cbc84ab059464941d589ee12fa055c1d5077e02ac18586c1082a12d42a5854d0a92095495a92d710aa213c40385eb05ea0594224d1ab08910bd6055830b0d8213bc13692db09da325c0b282f50fe913b60b284ec89df02ac2778c9723562c9a277c0ab06161b048d58b2f05eb16d417a425581560c2c36b86a90d462d845bc816504aa09b48d58cb710ca55cc5cb441589de0754055830b0dae1aa435184151706318c2a885532356363c6a18865196e474ca8d8db6882b0c2c27781d50a3a1054594451d861618cc27781d50d821aa435185510aa60d8428e8c4d186a32dc8d38c5c89df02ac36b92db0fb64b6c0ea83bf01560c2c360863309de2cf42a285510aa60d840168cb11926266c8d387f489df059405541d5815605940ea44bf87324a3494f92bc88034ce49fc431f8a6a4ac20eac6d7063e10040ea8cc925b6318a0eac401063e0efc05586d70a76152c2a4802d03aa13bc25f92db0b8e30ba25fc31f080207542a586d70a4a15841df84ef063e10040ea84b506161b5c25f92db18ed158618f840103aa152436b92db18ad13be18f840101560efc29d802d0a920c2c36b85b509de315c8f195c11a0a2fa456f8635015a49ea292d2db187913be277830b015616d41df856d0d821b9c66188431082551c2f582ff234513be32b830b015616d41df856d0d821aa435184f309ce0ebc2cc881122fe474caa3886310920bd617a91a283ab02ac1df853b005a15242a584b506161b5c36086a90d46308464f8cbd2b82323425f81d50b6a49cc92f880309e6200493084e6897f1b043549317280216c4279925e88030c7c1df80ab06161b0425f84ef096a152c2a492d7256a215442788070bd610042b0852503a91586055830b256a215c8e986330d82469c17f96248a4b02ac29285f7181e325c60945258156158464b8c9a89df12fc18f83bf01560c2c3608c1506d2) (ReplayFast.packedGroup 6 0x4bd41904977a5b6251a4b4d2db11b20594190c8f904b6270c365896924f20c824b4c25b068a0c8696d895484b7096c47c8e611bc6096c19088e311ba23bc36388e9096a02ac1a896111bf61c7c15e860712d1096e12d8e608be70d3c498425b9bc60c84512897706a21b1431b8de3007600e401e807b00fa1fec1748dfb0be60c1c32885bb277a4fb412c825b1e2937ee3fd92db1bf537d60b2887692ef4f344bb4321807600f47308e711bea0e6473a88f925b60d444aa82e906b20c8444dc34311350c8601c803d007e41b48628f0f06e60c8273ace7502ca4b6c46c4e759ce20e646f18039007e01ec03e816525b61fec1a8894f0be619442dd95671e4209748664df59cc2378c512ca2525b637d2738c9c31cdf0594731d2db126139867308a3a9bd74b6c49d4983930637aa730c16525b6256a72cc53b1399393e31f85929c730d4440e4e378c5218cc3169587144138ce0d98f349c4b3b6c7c981851f1537ee0b2894e9beb05946f9c9471bc6256a6f8c6330c7623ba4d4c63b2445076e0ed84c78a1a15920edc369098e450ca85862503b612bc8d9498d934e14ec4d44989931a27bc2a089889bdf1b3492f4ded879213c24c6c53b131937ae4e6854f1311260e2a4854b1305246e48d884a9bcf18b48d34de58a9a22e26f1c6d52219262e6f0854d0aa6262a6f0c8b50a96230a45cc8c10a9222e26e5c38300d61f249b183b28b4703ccb0d43e581ea372a1d3c3e5074d028606a8027004a027c05085a32b760f226ebc173059a55026e5c3e708b612a2647c0ab021d244648881d6985730ac5644c7382ca2c22636d3170fe92e3e3938a908ed318fc248958d23d51c9e2a48a928c030edc54a457f951a152c54943b78a762a4a0fbc453089e438a0b8ce2509e1055e1d4839119a1036e732801380ce0ea407280df1b96323c6fa8de11a5e00446fd8ded1c4a37cc1c185970026379406d8de70212066c0ab83b708d250ba0abce2509aa37ca06dc3a91c4a37cc1c181f71bc6069c26a8053a95220ba009c0e5191e372c6fa8d2f1bf6037c6f080111bda38946f9859700a60124639801280a70ea42ba8577007a036c50d4013991e03946e580df1bc200446f68df51a5e37ec7128df30b2e01241d486af0d72187c35d85750aee379c009803b02ae014c6f7833d0fea0c746f881c928f6139c61781a104662e3c06dc57f1bd5014e009803b0c02323c0728dcb01be37840088ded1bea34bc6fd8e251be6165c1d48c771bd615fc1b88de70c3e1aec2ba85771be20cfc0cf87f5171e03241ad8c6c802703946478de71b96037c6f080111bda37d46978dfb1c4a37cc2cb80db0c3e1aec2bb8c770026375c6f8833f06b21fd2009cc8f01ca372c06f8de1002237b46f581e3075237d46978dfb1bc6040c0c18e251be6165c1c1805300ce00dc011808d1c6637c40cf80130e4e1f243b49457076e151c0b84e338d761a9c0e4928105dd323e06f8c8f1c21389622d8ddf8aee15e4a634c8f991e372a6ecc487264d375e0e4828301a134be1fa8d2e9b9f0e0c1d94dcb81d63a2a6e4d39b0ea21dcc0314dc787a646fa6dcc3d7237d04960928751290536d62ba857b1ce250cc7004d6f81e635ba6d6c1850f4d36ae39b91ff1b4f0614a474d9d9c92060c7124d979c92061c74d460180961802282c3df090247b42824d93833a51626c8c047008a39d2698c1511d21206e10a881b1c0131e60b28a90875704240b643a99d560ea46988ec52a1a1abc30a861d0d7215d42e284e708c23acc75c8ebf08960eaa57fcc791d910ea6755950d1d560ea457f8d319a623aaa57fc6150c1a2bfa44fc87902ca227a472c14311c9360622385412bf935f667189dc9a73185430e846695ff1a249218afe875315d42bc83a89a5f15d42bb8d2e9a670f54a774d3187da507a697c6872419347655b85491569132625984c897973b2463c8eb88757133c2ab83aa8b033ac426a8e388a3b1b2428e43ab9d563474a868d2f075634e42c08349179517d62fa84cf09a238ca2faceaf09aa38da2c0c6150aea18342bb8d311a6634e431986c90e1a215c40485810b6216cc2da8689248617d2082c04b022604126a4c087024d280e1f99442922b342450147a382be0fcc2904601821646521cbc0f9086202ea0fbc0491a9107d62bb85791229041e28286070a0d04162bd857900721802008c22d0502206a003c7750f461dcc3be8751029a00cc1109511023e0c340038011020e0414363873b03ea07dc3a0863710060e5a6bbc5750af61dfa6bac63527bd35be141945498bb040c62e4d6381a2008c09b4d3d83864a1a647c095249d31760a5811e853b0a741078298841b1854306820d18ba323c3454c5d9a7a183438988510462317269ec6af0d4e341469e86fa9abb19dc8c287ca9aa71abc35386fb0dfa057c49b4d4f8c3a1834a03843f05c2493a63ac6af0aea15dc3538c750df5083e2bb857b045a083a6a4c03b0af615e404e810d005d060619881809a870afc9114d3d8aee15ec118820e9a531dc40eb4d1f8aea15ec353943305d50eae2ba85790d4e49a41d54d0f9a1e396268ec5750af2506a687ce4f0b2e3982671cce31d91342631986c929824ad2682c5770af65062677c4d32979338e73f85971d653386a39812699bf3b24755857f1cd933760b9817523292e463668b9099b7))) (q (q (ReplayFast.packedGroup 6 0x67408846d981ea4dd232ec1c5250517ce01a9322849702ac16482f0819b052409740a78496033405345d3802a022c0be823b0df5173e31f85db29f10f2e0a784d1037a041c702882e864300540258e8e84b7137c02c802b079507e60c4950e83ef1b2c937954e83d302ac1b982e905da08cc0edc1e903f905be3218663093201f62e9868880f755841bd40798d86461a03bc78710ae1c4201ec453214500ee39593ac8073091439f401b83ee3dc42258f6e802b076c01c803b003600541af8165129e2364b1b8df2807300e40ed86d90036197c47c895511360c0a01cc07d007200ec03c8077007a01ec15d906880fb005401d8a3700fa006a01cc015007628dc00d803900fb0a9447e4039802a006c01c807d1e1223f4120826102de006a03ec077007601e403d82ba80771fec03e8341002a00ec01e80ab05d2445c189895b02ca28ea03ec7fb003601f4120816f8cbe00540ed84ab12b501f600a87fb11f901b612284aa8037005403c89250ff6006c03c8015124a247432888d500fa0d3c036407d80f2235448e8651003602ac01d803d222e01b61818900803702ac00a8079124a00ec01e8341222e24040b286d9124100560ed806d00fa005403c801b02de240200dc1db003501f636086cb0d9225a44d7406d83b6005403c801b1206242c480803fa51a213c2f587d48037005400d89310d96248a00dc0150c5a0d6c00b83471106005400cc6cb2c81005e1ad865c802b005400c89bc802b00fc2078079002a076c00b85cf11a9005e01f840f002a076c31c865f002e23bc4a382410641005e01f840f002a076c03e86c9244a005c1a48876802f4adc908401580da005c00a801b03f100fe12d85f311ba00e401f88128247198c603407d80f2076c091834100fa37c446a88150cbb09143904123807600f409182e88be7096c47a41238626048a12dc01904b5173e48c89010b231b241fe432186b60b061a2880084b702ac03c890b12ca25a44d786c903b6489449841db807600f4055834b222d00663658019024618ec48286cb00f2076c1a0834b12020d7c90e41db81561b2c03c803b007a584488b82bd120224ec1af8834824702ac01d803d11f2059403e911711b101f61a588d880331b2c03c803b007a258418982bd058a0ba41a0801911aa23644748815048a12d48978eb4803301ec03c801904161b2c31d870d120a215449d894f096a25ac97287f480f30c8432e86cb00f21d0405592db1c6e01f40918905129d048e01e825b062600ec17483410642197436587cb109e449403e8961057a01e4055896925b6542449d965d12ed01f696d80790e820c8432e86cb11b205bc47a40798642197436585cf0ca201e49ce83591bd501e62a682c10b9e19bc091865d0e12096c03c807700f601f429689890b22076c46242c18cba173c337870904b601dc03e85f3103a260c254850d058117ce12d83210cba1c2401d803f0be614343d4481d84b60c8432e85cf0d9619449ce83530e1200ec00b803f019e074c9af87a98a6a58222e7c07b00f201dc03e865d0e12096c2e789f70a9a152c2a488c91326278429a81da8b9f197412d803f076237c42e7854d0a96152440e825b0cba1c243d48611024623ac45495cf11bd2076190865d0d962414091825b25b6250498189348b9f197401f825b076237c419086cb11d224146f541238cba1c242aa81230a7627dc2e787410a59173e09189f70566173c47447418cba1c243a0825a824715544c4881d0cba1c242aa81230a5a19bc12d807900ee01ec03e81db0b21048e32e83211a0e215c40c862d0ca215543848039007e101440e8369019e219c2368679053e048c298844290cf558c40e48378a6210f240ec5450a7623023d6c65106c24e723a0c6430f51197696d825b0cba1b644ad465d903a26341ac825b06821d04a8491d510ce1eb432e8de3144222e48d18a1a8f5b0d04a8487af10121eb415f832104b615b43668837096625fc51b89eb0dba1ea43218979227616c40558a1c92ff1b6412d4741931a0c8401c803f11fa25fc47a952d0b621d04401913b11ba204ea8a8812931b263440ec25b007600f440e498d8ca20d041a8830311f925fe47e8de311dd1d0619086cd0ada0afc89287412a1212d44744969807a00fc3238592925f194433b492d8c82574a482c359068a350a471c63d238d1b6601d803d1c71197601f8a29076228da190c32104b600fc4d78de30762271c4de865111c64b6c498841b06050c8636c898d04b64ad44e394cb134e2594441865d11c618d42b6825b120a0c82494c18503063b8a45cc5d12a591b664c6884f0bd6197439183591cc5197612d864d0ca2197432b89bd12fe26dc4b585d109221a2434886110502119a2f9c8b91bca15444e645918b2239644e945918a7e15244f74321926217cc81b425b864239bc2c892db04b625a41a48df50641164612d83210b2215b40b286c32422215449486d9106e12d46f546d9860e0af436c49298642164412d921110aa201c0b286c30dd21bac2dd860704b61c2403c803925b6253c890892f10ed16464e18855100e215c40c825b12d218ec19086c3007a00fc03d807d01564b6c51293950b2218fc32385b10be21ba4373830709e61b6435e81651262253c49484f70ca219d449a8473280224b2512c165128d270e12d89690c76) (ReplayFast.packedGroup 6 0x18443888d70f6600c401985fb0e22213c42c85eb0ede468c192819680c30184121893f0a7624e2030c63b006200d403b405d8d96231c94f93b2802b025c0bb4001802a059c2c280010b65016e07b82ba800749fc00185688003000400a816704d613bc3b4858d0bc21dac4fa805d00b6570448989a506be017e3658de680bb22fc2a889ca80b717844e589a50992259a001c48d0f39000600a826b09de1da42c685e10ed61b442aa800100b60174030805f006200dc2a4854d13be22dc2c380030e9a0014060859910a64cd479193271ee516660b3803520ea3ddc8a380cf211a080448740038aaa000c02d805d00c200cc3bb87ef0ec2077c283812f1f3a418c7f0810b26bd161e02d805d00c2017c01a80370b62161c2cc80050eee077c82d858b2069166601a803721ce162c83a45878c5a059c32b805b00ba018401b83af10a6166482d881122fe077c3e6882d0eee161cb1a87d28bc31b4428686dd0df21bf42f085e3062e1db493f89e08edb1434a78927f064116362c6895f130e1f8c4be458d930e191c43486d10a92260428686dd0dfa16342b4849d0f390e8e36885db297e0e8c4f5851718b91dae2ed82868ed3263c3b4850d13ae15244f8476993e215a4243896f0fc626b2277c0150a9e4c0c2a589ca802b09ac0b38a230ed227044f1886b0b0a28e436584ef0fc221544fc854b2766265400a8a3c89df1b2c46389f889931b2c26487e109dd1da62a489f88b0f00c401b931c899300dc01984c884d7059c2c2826b0b0e16ce2d9930313d11cb624d85688b6715244fe4587806a00dc684426b82ce161451c86330b0e20343c488f70b0a28e401880350b6609ac1a488988b67090c120895325b6247a2c2c5850b664c344ba45b38b0a27e49ed8a23006200d44bf89c08b0b16142d993db13e116ce2c285b30ade1fec9ed893b11da287c44989ad128a193c40745b3a9964f6c4b74585a996161431a863711b5161601880350b661614473897f11c116161a885b3006200d438c8585111225fc4404585806a16144d2872d068624ec49c4585806200d401b931d12fe1f3c4dd87c10b0916cea65896706a21c644b989630b0a1b3492e88c68b0b00d401b85b30b09059e4f988970ed228b40b3876b12761fd23b5c34311e1059e3b48a2d02ce26d43668a190c8a1dac98887f48ed71a6434b8031006605a40cb94250ed5059e018803302ce065c3b687e1136a231e25a95ac82cf058c0b38169118e1fd4637c3671609317618b87008ed327cc4da87690d9612d4ad687e12b711f8e36584b52b5a1f8c3e88031006e18e498e47698ed2225a2c3c035006e1b242c34769869223c203bc07704d5005600a876898a700546a94c2f802a30ba61ac01519b9301e00a8c34926f005449b4b8b802a2e2a544c01515111a4e00a869297a300549ff42ad802a0ab251dc0152bb928de00a958c878700541e14a33802a442a514c015227d289600a920e94430054a6d417d802a05f250dc01528c527ee00a913493ef005492249ef802a498a4c2c015130927ae00a91e093cb00548a849e1802a4532017c015005d022e00a808a93a71c1c0bd49cd87a2372a4e3cbaf17a20d1c52f49c386be27ea108c211259a08c438049bd802a0fcc8eb41bba48206ec0d48fe0896f1b3425b49b78c6e54da4a0c655128124ee9ed893a9207011c48143cb87be0f2a402c80526cd1c860a88720935f011c69949a7858a314a4c9c02d1465263635a87a885630ac4ad249898d8e4bb236bc4050dad260e3668ca692ff18d463746058d861812115c355045525e636592be920b050c48248c582062312441c0f5110525de1e88dce92d3060c62e40a7881a029a12dc3e904b5168e14085a292cb12ecadf496181ba57821cfc643073d256e05592c692ab02ac95d42eb81560baa178c0ab05e10bb605582ec929f1b34a93494781564d3a4a0c63127d124ee1a8911c8883190c22048358d9620d249ac66529a524c636394ce8b13507c2c449258dbe32da491c0ab2c951ed601b87b4924334641d4491d81564f0a48cd45d0ab64814445490b844a2792482c101023d240e0768dc69203104c40a48fd837a050c08084d51152391a1e5c557079523e60c9905680f701ec78f48f591ea415c0e08f5491eb06b40d58f6c91df0d1c92948eba56e4962474c19d1e79237e0cd900688cb182c308846491bb214ca8a48d9a372122420286650af215dc1d4949d072211949d2951491ab00548dc8ebb047612243328405242a1184af480f307d6453435386b90d5e21f4289922709d5201600a8667228e1b6c8ac80ab100923260af944311921b7428d48c982be4dfa462c18b1cd10bbe05582ee84f347ec083416f8c86048c4b5857704e2479ca01816f04f2455c9da45d58baa462a3cec015226d034e22a80d701a612b4253809f0cce1e72350c4d50f4d149e25a865106b21a849f391d50a4e0cba460c0311b5522e60cd812e91531d343e380c1001e0eca44dc3d9006e03b40a88736911706ac0ec488388b6034a43bc40f07020e92407c63d02d2090c8bd4209822607144074135802a19b436f83c50b5e36cc44582092352491409a84f090cf1b0c3658d66903b153c2a98b6e902b03946d3481387b20f8487247a982be323a132c63104820a9413247419f7e063c78b473f804e00ac0bf4721830a)) (q (ReplayFast.packedGroup 6 0x19dc20e803b10c2441c47c81630c620b1444f88190f221adc35986bb0d7a0b4416382c915d214f429c8a571582029c2d8892f04d60a7c543836906ed029e0fd8a6f25f628cc21a922b014e186c54393670b5256dc58042bd877a0594537863104860af457d856d0a4d19de38f8aaf22722b449848afa8c031f541de452795a22ba4366852689d714ec56a44178722105a1dec2c5077a2a7c27587fb153513ae16284eb152a180454e83bd153e00ec9e693db151658bc54b44eb858a13ac54d8601153a0ef454f803b0d5649a454593db152e1dec5474601858a0ef42f68a9e89d70b141de87fb153d0ef6162803b057a2a3c41a8a92859f26d43fa403b86b222fc1ac82c500762a442a488b680770d64162803b153a13ac54f86c313c62a6c31682cf13ae21e41a982c705921acc1de86012c9a1fd2300c66b25420f0c06489a503a10ef61a9829f0c021fd41de92a08c033a84416956e877b0f0c1de872f026627ba275c2c506b2278c54d803b153a275c32886ab06a213ac54a871f151e544c9ed8a8b053e559c54b44eb858a0d641db42cf858a0d644eb803b153a278c54d88790b620b3c1fb84eb153e0d44300850f13de544a275c4f30d861b9c421872b27650b3e162835913c62a6c01d8a9d13ae194443c83530d5619dc54f862d0d8618042d886bd0d66545c2758569059e04cc4fd89d88cef16c454d8a9d0ca20d449ed9103152e18a4362951680770b141ac89e3153617b454f862d0ca20c4c1a986b30d561bec2d8837d053e19dc415803b151d278e1ac89d706be278c53949f18bd20fac179940e93d30fb425749e3a3a20b3ca8349df8a2a25ca4ebc35913ad0d5e1ab83551485275e162836114891e3e07b8b22864f0d14121863b0f1e0c9a4e5c50d0ad10b0612182c0939344942f582bf06b24fba4e0c651095526ee05596148f2f18ec3cb44ab84860d1425549b5a5ce46aa4d6c10d2651269e0248c2e8f77037447e43b587061edc3dd938507690eae08483df0756181c06649a5813a028c14c4995885a53fa4c8c0f907da52524c7c1132a69261e080946493070214b2b4981896a37ba4bfc54b192125f614f837c92eb152453249738a2e25be4f789d892cf15246b2485d86b221724b1c129234a066c0d18f4483db203c0f6495f95ae15245704959989e152462c4953819e47ba4a2d53117a124fe079808a9273411c860855d217d1ff65a5854d19e51fe66b28df717a917b61a885ec8ce302b4318824307fe56740b487f90ffa1f443c391d5083255e4338957c923f0134118808a9227194433c91832301242e0a8890a921f1b3447dc2bf0a4d23e6121917491ef03cc1bd48f181ea071c943836502f523be249848d011523b6308860b0092013c23548e790d6239c6c38b7a91cf1534b1147cd88ba15342a98ab68e631cc477b9049032a3e52398c73103221f32470d61d15a9236e46c881d1a5a15445ac48d98a9215342a58b5691af11ec2388abe91ab2bc455484731571217e42f830c8bdb0c4c36791030c1a44e43fd8705118e235c17688d525ee1c043bf82370bda00a46a448d78d660b1c3bf921691ab231ca2688cf8052196a463c313278e0ba43d492ea917f0d7c53947f787321fe43fb87d10fc24c740ca8982916f0d6454948978a7e2eca449d24b0a5d222604180890575220680e90290ce640ba438c31306f118ae1a1862a90d7151429f853b16dd21a62ad855921e521761af8b9e90b30d641af8c1690430d7c1ac8361163d07b60f68bea901f14fc29d8be0901b37bc3d7960e900708a4a37445188a254223f1d5fd1b0214ec2a28b588f9f2a143e0c2e128e605fa34bc089010a146a315c2430c7a211222ad13b10ba200a146c28d08aa189a197c8d511b246b203dc32f177201ec1b387c1162d0cbe34b8bd90c56059460086cf24d22f1c3e08b1700f60da45d3824514d20d4c5f6959d23b60cba3e0c54d17d91cc64e48fb680f71cc45dc8bd900f6300c365899124f101ee3e086cf0e622ee41ac8a690f9e0d0447c924b00f51f3e3988bb906b20d44865462b94d22fb43158c028e632fb43e0963d0a76152c2a48bf5179a2f9428685690aca121c3988bc68f831a5c5f68c0102ca2ee4b1e8c030d862f642a6854b0a922c5c5e68be50f822f1c5f188eb02c655145d347c1890e550c980856917fe2ff43d8c4f315051cc620785348d2f2fd429d8bec8c5705a43159239174d18ae0b483470a9a2c5c2a58bcd0c561ec4398853b17ea57045e386392ad61a5c616462b86b24b42087c62b0156021411a810f05d9196e0fe830f268d0ce60c88efe859b0b340b983388b3b196c2ce45838d8a1f0440385830dd207bc18382ea8f9b3e540c98edc8f67021c9644789846e08f4177476f85d60b1c1054411820239a20a4c62f1032104441040cd8292141c70280cc8edb0d2c4d3476982be524a3a6c10909a222e22fdc0dd2b6225822e6c6db0b9a1b4437d45e187ce116ca6b432f857e05a419745b38e32190436d85d123ce0dd490b45998e3214c22c6d2152892578a2c3c16911dd161608e830705d913be06281d28993444ca4543258c7a1e1c3e880ad225909ae152955e832f00ac0934167817202ec011931880c300c401a803700663e8c76c84351f410006000834b00c101de95b871080c3059c1a8834100c2256446788fa80c3) (q (ReplayFast.packedGroup 6 0xcce1998c350d7d3c6e417875b0ee22e9a78acf150a8214ec55b4f159572152c5704f1385f60be47f4460f860630422c4d581270e183c2c44f118896429273ace751efd3c3e06f80eb1ebd329e6539031044240f268bc0b5010207f25ffcbff1a2d3c36786854b0a9234da786cd410a9e3632497d181230624ba4a6c5790aee187430a894c852b182c309829489d7505c0e642e992be14fc27540a785d2029c17642c7a6ce084c16382ea9d0b53ac6894e839d0a3a0c3d4428d804a02d20d9c28d202206cc7f04efd81ea4a1a68dd0651e5606148164d179a36345a77dc097021a05fa76fcedf21d93be6189837e9def53ac29e4edd8356069c79f4c398d9e440a168c2d118713a6e07280b0851b068476e41bd9fc206f47aa40e9851a211a073c0e701d242a23a0c741209d24a68f889291d363e3a77acee7031e3e1a5e8c62d0c5e2ac206cc1c701b12c5e58b8bd083ef0ffc0fb4ef3832606447714eef8bda14d2648cc91200d3ba60a581451f0d3b860a581511f693b7e2298f789dbb069c7ec4ed381be03947694ed9831e3c2276bd4eb06f93b464c1837e9bcb37948294ecfa0c23c9c0c78fce9d7f411c75bcfe105fa40ea759ca5702ca2912758c1eb0415001e00390769d5b060c0c890229bf714c471c4df39bd622046f981831bf52c5e0758b169d5706240c58f169d37063c7784bed828a05447f94673a0123fb43399002978f2fb45e34e9186020bf485b4e8f9ffa3fac17c8ff29d170c4c1754e778a5a38e273ad3591e5539c637b8e389cdf419486d8187205939a607b85d2836339848088fe10362415a731cf091e5a19cc7934e619cc240940d28fd89cc3067c94a4e5980ea01c42904e479f623f4c3398fce992305147958c911efd38e687a90ad0ce643e2710cec50f5114f629e8e211e8e068c7ec4e37882a42ba719c3f3095d389633785770aea31c45e54e21833a066c79f4e0581e6174a46fc8df20c937ee7d886731fa5237e46f902c9a9b35347104963a0c23f3c0c1902891d337bc82147bb8f76258c47491a48cef19dc8324df59fa241940c1902c9be722046f581831f9d37c62ec808a9bdf3ec40c1901c9bd7452c8214de59e36063c7e14589887a4e8420283ef0b120e142304a2d804628b26d5c1c526353606a868de2881310f40138409258128b651681cc9acb35946c08f13030a40826c0c1871b0130b66d58c2c807b00f47ae4de38c1a187421d44438c1a187422141db83b60bb2404d413059a20220edc1db05d10a7630f829c9ba7504c0174dcf80ea01c428d4b9f80862e7a6e3c3ef070d36e616382ee9b67020c03f851e8f77258c7eb4677a4523e340c28ede8c031eec30086771dd23e226d5cee11e2a063c7de4da781124e4a6c3c23b127d36060c98eee9acb412c77d818d201d35760a8916a9a2735746898f989abb3eec0c981911dbd344e7ef8efa985b41347cd81951df92ffe2dd85b71a25235e3378d5c91ab2ffc61644778cde235446b847715413576a1a91ba879b0fa41e64d53a902074a6a4cfef21620c0483d45279f72434486a8ff71ed23c441eb85269a87052c8e04b4382b6520221bcb43086e374a699c047008a01047ac4cf3a4d60fdc6794b9f808e2e7a694c225043e3e7a616cc2d1f06051c7c84d1985f60c0483e4d0981260302679c5f10bd208dcaeb490381da0f84717481381da07643ba87770e76240c4094c8f806e03b46474c73808631ca66ec45321752fb60758bec978f2f1c5f64cb781da037c7b24bff82962ffa653c21f044a40ca5e3c0ef178d324604781a3022202fc3b982a52839323e1ec8e2e98e7011c0228fe698bb0134116808a837706ec7b6905703463ff262cc0332879290e1148a42989f03a40768efe97cb2f9420e4c2f811e51725fac0ed17e930b60a6814b02863f6a49fc049127d240680e8f0912024282601c23304720ba25e8cbd11e9203747794c019802300c07480e31d95300e77c80dd1ea1300607280ed01be3b425ffc151028a3e125fec04901e2022a5fac0df1ef52fb681f909f1eb92f962db9620824b052c0924bd9846608e41774bd181ca037c7674bcd8c5a1b0c6ae4757829a1d5c1864bc781c23d425dcc02302752e9e0a581d6973f010479d4b1781c2039c7654a8582b25202060c0c10e8e34a253bc0471b7127a607a89e894d30a3c9b34a4387c6511a51cc0f9095d28b60ad813a91371d4444d4a238eb6146c265882e943f20bc996936a94330fa426f89fd82b614824fcc5551d8e1c1429849f58a7615044f9c2551a81278e306861d087d1d3e22694590e9e25da3a2c0e90e521cec3a38745291611c405849d9838a4ba24ebc0ab05ae1afa4d2d07f0432425a47ec1e522d123e69bb80b6817f075c90280be916f31cc54f489f82b62e2a41ac2292b910a061408831845a082a404d2df005d1eee300819310611cf6a0983672a3d19de0c5818d1dad180677a8e248a7b14f40db8e328a7b3d040de8fd48a730f4c22588fc8a4f114c3dd44179ec2113485242d1889e112c7bb42bd957a488453b40a7877a1fec053825d82ca17b451e40a78bda0ef40b2860110c2441c43288190fa2202432882d503de0b1c3558a6f0c62542433b841d057a19140fd80a7155e11ec9e786790b62097420b92fa814f0b5415e873d0c8a0ef40b286ab03de1804432880914de) (ReplayFast.packedGroup 6 0x1c1b8871d03a61f8a38ec7e3000e0dc40e894eb28821c562988f268ba718b4a6693c482831b3c29140e18cde001c1f987bd06e2038438a81410bda0d3429180850e3a05ea0a0c715000e0384a75866f07e64e4420784cb0ba605040af85312bce401c7e88f2b20ca2b840728e0c8e3b03ec0e980cf0575174e38a80e10a6219bc00383f30f7a0dc4a7583f30a4651d46fc86dd01f60fcc0e9954d08b632642e940e18cde001c1f993911c761c7438a8e3b000e0dc4070815f1cc1038600383f30e2a03ec62e834b000e0dd41b88ebf06820382730cdf5039e375238ac00707e603ec0ad84e1009602ac2e9852281c3073c236829f1cc20384316871110ae20643288678836f06dc7a740a58e2a02920c4cfc71e3e06248124ee995823b760b28a8c9db3024c48c4ec387a64702749c18f1e153a0e76c8fb09cef156c0ec4e71a0b61d3c82f4e4d8eb61dc46224007800e38ee1a885309c1b38346224e219f9a063c7924e0d8ee21dcc3ad91ff28da04ba6fdc14503ad34262f68530917324440974443821222e21dfce0d08c503865a48df71639001e7628d09077e001c070950102c237ea070c4cb077e3424221950102be05840ad81b301c137ee962837c837b3b740de4df9abce375651d811a9b5b4ba4af34d099c72110e1df83f30a4605841be815b02be001c9628df508852e663619170962f044c9944ae1a0ca069c80344438366046a1dfc443077e2aee37b837c877f0efc2f68dfa88ff3f4441790068887110c2f683bf0a261b740038dfb0de63b1c55d92c511bd110e1b785ed077e144c36e8007099637ec37990651d8e430c22190f5215a1ea455d8ee9044a3f448038033008620bc3b0875b237e1dc423f81de947715142a68ae09117037c445491981da24620f4c37103d111660a58458858f4b341634a3581ca36b2000c6e300011d360a9874c84d718c41354805809a201245cc145117120762a5881c853b185414e4407880e58a22dec6650b7925962058964931b195496e4951a4d22542004c035001123c61ae8a3491830394460445981ca2e6221ec6df14750efe7628511000e0efc025843d01ea1e7422c47439cce06847264459a8820df4478845909e341940d0902c887b0efc26f8b17000e1d8c21e944106fa11649628f7f20ca0674816445982364b146fa43bf962e1b7400383bf08b613c425e898d274a37543a143bf800e2c5c36e8511099611641df4a3986620df222cc7bb02f60cc468443bf888e19bc76390070f523f44264882f01f23d5c51c84330ec243a41df87c708b225dc8784dd5a392237a684cf4b035a069c7fd4c91a0763fac0d18f5a962f3b1c36e87a90cde14449c68f268e87579c08d443d8dea10f2378c1851bf111d65a7853b16a110f6289813c8237293c29d8a50800f001c16d800702c210f4003811b009214443ce85ed01ea1bdc6fd411b8236001c0b08743023639c4003411b800e11d4aa9811a894b074caa68113005d11d6003816107e6148c37a86f1023611d40e284db2bce43847638ec51e4111d61b781d282370dbc0e84007800e057c08d843daa02148c1f98e3882372c5c00340e19bea41947e8902d1c72110c77081032a02075c0ad87712c4e401a003c007274a10f2003c66f023610f4003847507e612949c64007887a046c0708c910a22144c5fe8df50332419471c8fd121863b0c2218ee1046e001c0eb4c918236038423acdf503322f1c8328f1d0ee21d1c00590f51fa2430c8568ee1192200cc11284752381038621e93a50cde144421e938d088e28e42198f5701f21b74289811b0332073402584df011653943b1915501c1324681693411efd0386371800101c2273605586fa81c3085448f82371a6632447cc90451ea6410482c905d029a03844e64c919e1e37d478e8fd121863b0c00344a59e760732221c0eb01da429a21ec43d088612940af83511cee540458bc6dd0e433b1c710443d888612940af8199099610f41f7941f0a461b743904443894a046c33784431c6603d4a2081cc8ec7185c310846a888712941f9815f0332132c29186dd08861c86371815f2882049c07f8e830f5238ec7498147025e08943b1830c8887543422145e394de059452d44a5823612942f187208e87540471c47218cee255c61545e38e421d0c0628049094a162408d85110a261b7404585e309e619dc71c85b112ae2b245708aa913022bb23a1c4a50e42111c0cc84cb08c6137c2644721823619dc78a45e38da2178c37d44a586fa046c252866f09961c8406281c91c66103c803902d20ca3f44795898723fa2052390c11b094a111c0cc8677162e40b48328f7f1dc23422252c66f18d212942078b17205a41947e88f7f21863caca4f87430e41046e08d81c706f91f2e36187ca8237046c6ea924d19213cee09984df2402148a4c9c993083913267958fd11efe1324803411b8236324404b837d066207141b4817f005258341098f2da186401c17e9092992351d41be81c519211326264882e99232c5c6484e75abce39d208dc11b0b3707141be411b8bda3cb436e947506fa0cc479d80971bf605fc379811b09e2166c763936c9e772f1c648d5e720ca32448564f35a13a3fb417d90969e5b19bc288938d28ea3c9eaf38f1498d303d46344f2389c2074a790c03b0d7d0cce38383329e3b2e9c0eb81511f65)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12fa625c8e702ea0d9c17491ef1a2602d403f948109dd30d673782e897cb1fcc1cd82e924360d1c86d4bdf9ab215246af4bc5899e0f542834bb7a40a4d02577caef17432e841a48347176d2e865fd834319a52e461ac8bb695df2bd4a618a6695db2fec1218cd31b9a2ae6328883a948703ec5214aa984524dea53cc0f9148753fc95993768fb71a143ed4a0f95362c1c1a28a6c940b436c4dfd06503263caa4dcd06503223f421abc357117d26ce63c8adc935318b43188a7092db1e5c531494f86b20d845a240c181be030248fc64b16ed241e0aa8a4291f303e49ae48f384920d948ee489188362982428c63b1c091ba61a285e28d8b1b14374446788ce2e723f2ccbf0a9232ca24fc4b30fc9126624f8499011521160439070901b079c11992fa8fe741942ac90f68fb703e4ab447cf8d9a0afc48347bd82ca334a3d0c6110c321a3a233c165169102e630f86bb186a464a04dd3a5017253fc04d84668e0719ec51e40fd893e03f233dc165153518a65f98ae88c1f3c147d6818f2071171e36f85c685c30b841ae8dd48b2f0d9c0e740d381ea034a266c0f911f111fe80090090b2e3faa22ac7db1b7911460af95ea856b0fdc1f9869082e3190c0b8406d8bda01b2149c36d06f901b603685311d8901b61a585ed056a0a4c03685130a2214c44f5801d003e22440bf924f024e19da222c049009e118a15ac5ed0526001c6e68007052635b43658da515e2333c0b48a0f00da144c28889ef18ce2fdc1ad863b24a90a4e2f6829300da144c2888375057227ac62e804b0a623cb2149c5ed000e0af40368293056a1c1c36e80070f5214c422293a52bce1332222c3710a62111c0cc851103a20efca759391081e39d215ac53100da14443de8956852717b4149806d0a261444222837113d60acc0258049125606ec46988ab0f2e22c2157c2af056a022a222c29300da144c2888371057227ac15b87ce852717b414942e1968a0d6c59842bd8a8a2f92149c06d0a26144400382931b0632ac4df89ef188e1e5c5ed4293800e0d0429d8dbb1c1a33120f9c1d3066207320b8c4450d1d0386908863303e6215a036c34b0dba37e413887a90bda14441a0806d0a6e0c4c0b880e105260af45eb8ca50b2235aa15ed4d10dc6132c2a290ad21d23f448618225029a0c343d087c30eb611fc26f845121e10a4e36e80ab06261bec2e885ed19fa2f7c6578ad31afe35e491a82430c6e195c4228d6881c301b428886dd1bf205c4a6880ab06261bec2e885b10bda14dc138851306820b843658455057a0384149860f11e618a4386884f0fe619ec5c8959d1b45183e365860f0d9618e45c8870d00f635146df88570486574233dc6cb0c1f0ff45e244558d961b7405583130df616c43d486e309964c4c85690e91fa2430c42b8225029a0c348e987a10f86115493c87f488ab1de4228c54112ed0b8636e80ab06261bec2d885ed09e60b8457a8d1117f6334c6e18243129e114440642e18dba02ac18986fb0ba216c42f684510a760b8468544518626482a170cdb108aa36da15ec5db0bce16c449b8a05172225b2149caa917222bb2070cc831722332a036cdf90a261b74288864323ce0af405583130df6179c2ed80e100da214424f89a7126e247c14989b9239a26ca036c0e10dba37e415e80ab06261bec2d8864323ce09c43d485130a220d0422882e10d1e193433d806d0c1e2e8233dc7f5136a3042228ca8f14f21e5c53040e19bf21b7415e80ab06261bec2ed864323ce3aec2f6834117be32bc6958d7f1af203841218637093e2144625835908a10af66fc86430a261b7428883410e061b2c05583130df6179c2ed82bd0cce214424f89a7126e247c149829712560d4c11f82bf13510af638182bd1bf21b7405583130df6190c13887a90a2614441a082e10d1e193433d49a99352381475a467ba626213c2f5920b0e450b862f3864304e2127c33d893719ae0b8401082510c4e1084aef8676857b37e436e80ab06261bec2d887030c86479c75d8513068238ec49b849f10a2482c15e8a67152a2bbc55c8a7f0c76090c22842bda626215c8e98541057938ee43f854111211c0e6fc85ed1d761c0a070c51301c105c613881709c0b18cc03d4df9869637e4003834106260df47028e0d17b635b42a28b690f2e4e62706c6cb24f1381638e8cce9bf317b400385709bab0d8c60e4be58a762dfa38ec53b19890b5629d8cc882e3173c36883b105aa4aa2070c937133e152c5004007800e0384337837506e231d40b885750aee19bc73295751d72156c5f241718cde31d41f986af0d72148c0ad871d02e20a7264acef51fc116a67498fb48b130d6464a40e186a2038223ac0491c0910262d48dec81c3001c204837106ea03842c495610a6e37e48708f2b0a6e41944ab81ad1baa11d491d8b6716f606145f14df9877e033c8708957097e21622c4c40901c237e429893a50b1137e66fc8409000e0dc407085311efe419487081a91d8e118c2c4811b09ba53ac3d48df49bf31024003837101c20efc065924f0a62162238ec8890e2b260c2914409800e0dc420495610e3a1c5493385371a363c5238ac7151933057c41bd44126c2073a204c0e10e3a10241f78c9926aa20da204c00701c21c7464c91cf26aa14c42044c99800e0dc464c94eb28ea1c5264cc531039e3c54a208df48e3b) (ReplayFast.packedGroup 6 0x30f4a9887910c9a02f40e3879d12fa4cea102c6690db656f436b8493090e12343ce85350aca1e1450d85d928c20814ab2834108b11b5e33486db2b7a159c2b485350a2a1b5c3ce89850bb227323f3c1d3282e3f12103c2070bb2557234ec1650d391e1662b854918c51a765e68da08b7b2a1442544d78cca1b5c3218491088a487c9d591b889731b0c373400383e2000c0438491256214d42de9543242a29d49d288dc865b1e7437e4003800644141968359057e0d1c6ad86cb226212e46c5432d868e259a001c08703e228b40018ca1196200641af8c132b8237046428c7e8007000c12a85492766328c66388552c8212cc27b87e10fce201c1af93f90dd6305466082fb0156033c68684d7075e24ca001c69d278a000c4278515125617ac2a4918106a60d7c60a80cf065a25ca34ec3490d3715245da40038c5a15a493f846d091a4f1442b88190fa616c43808003062e0c5419080490f82073212ac6cb0d8632b20f8cc8303e21a6c12a854923a20c4c2a582e782ca34da12ac2e704a90e8e0b28dae85cf474418982e684ab474412a83131a8107c68f181f107461a6e2c385f98a9225fa2c3cc2d196114a634d869d104a14a21d1c3a30a96152469b8c330d8609141ad8586874727cc173c54f18c907c60438c8303e231cc62981f1868e2e842fc89b9068e09141ad82e70a96273c6ab83a30d960afc0f88d888bf330cc6968d21048a0d6c36584b50bf21e125d0c54f18620d6c2a496451a4526e62a58c4c914b059463d42e7848a0d1c1ad8ba1178618e41fd89b90bf20b9c4524bc399e21b2c1fe8bc297430d1c6908ceb057e1b2c5d04c31868e27fc6184d0b811627ac2ea4c3b82ca30ea4dcc3471371320e8f18c831a16478a664c5491991342e6298a2d19af153c66b4a2d868e28b266bc5491a7d324e6c5854b1a69320e5f58c7392fe32c2632c1651b191c963928d5498a71524616c54f192530061a3862d2302005c5fcc8610e564f025f5c2bf068e0d6434fc9c92a061a7a5e6c5491b7903862b680e092cf0afc1ac913312cd2e96a8a88530b792e8631c8eb4905358e4414826a86530f841944b918cd25572576c6b30df9021e04382e88653038c8809340810f0ca45968087065214c41a58be495af43642688ff8907b17b44c94329873620f42f68328950b16c48dc47e58c8648549b285bc86530e6c194921a8657199c159948886530ca43f2808706d20caa194ca8506521f941598abb86260df2542c087065620f60b2841c86570d1c97b832b18ca195c1818ba486570d1c00b832b2a091ef62db8bcc86530e6c194841d0f7a0ca441e841c8f9f1cac1a393c486532e841948dcd19a619441818bfa86531f3c1948ccf2252195c1818bf686530e6c32892790d322a140b48328950b0c0c5f547cf86261f3a516c9c9109e4f123e7cba1010e28b45428d9519a635c46e183590f9d2a160438a2d150a1b2c3648d6a950b49e41cd4a2d8db61b449ec47e58fca10724dcc5f92339256636193d526411f960b287e4810f021c28c48cfaaa6579a440c3692c610ce60ca83388e73367472f46f19cbe1bc4724472f9c2a3952293cfbf209e060c81144efa466410a22cc2bf26a10f360af959a83db0d2c39e41e988b23c5a0b7c9b921b5021e2f6808706a60d9c277827103da0dcc1b882b915de373c0f4816f079a18043b4815f024e314c1d888cf118d0f369d28a2d249d07a657a8ad7152a572c564416f8bda2bbca3a82b9249a36ac6b7837106e6344c29b921502de0f348a281e918e6344c46a8c830cde1b8c2be85db076230b42148c010a4e0f8439c821d045241ea0f6c4ef010e0d9c2f682b503da200428d815b02be220439785ed15d922060e6926d1d764c9a400c3411df11cbe57a8ad7152a27fc56441ed82c6021c1b383530bda486c0f6839b23be2f7a356c62d0e22213c2f5918089df021c1b3836906a617b4174921b073625645fc8347048a1954316880088af22046f581851cc5021eaa68abb010e1bcc37783f70dee13bc159868704e21a0c33e89eb02b6073c9e8894d097e577a05ccd5303a1021e55d954d0bda47bc27782b304e246e45c8815b02c2057c0e781d306f2021c34286ad10b202e419a84568d5b2a141744087aa9a2aec8f784ef172205840ad872f039e021c3328271129a186423084bf02fe1cfc055946926d91a9635286ad0df513be8f78abb19ae47bc55d84ef03a2033c444851a99af056cb18898289df47bc55d8b432c6213bc34b82ba97230adc4de8cd695db14c433b4abb95760df40b08315065a269c34885ed1a152a1699385371f890cb60e88a8503a50ca657693c5109e4494194832d04862e42685c5311c722fe266bc665088a186461186928c33184430c868883134e940c44ccb81560bb465fc6b30df532ce6848518995f086c112907881bb3b4c06e8f5493c74f149898b6889eb0ea41c889e282d705ac27e84f482d705ac6c24c83806600c476d4869844a089c85945df810e01fc25644f9995a13e4650414f8bbe21a40a745df90d2418a2eec5df0bba022a0f3c1e728650e1e1f6838698bb184430c868c891312243329487271d312e141836c986b0acca744459835611620a7c55720c1047e0a7811e836b40447aa81b520ad1f6e33f87da97cb1fcc5f285ed083a00b45ef4be597ca30d44738c4b2ae2)) (q (ReplayFast.packedGroup 6 0x3e42d7858116ad06d61fa813928ea510428685550abe253408793550a7a20745ab854916b104e609c818b836a1ce209cc3f50a1a145428b85550d5e185430686a70abe253409c810f227a39a49cb83551796323492641398d5e0fd430a850d0abe253430686a70316353409c86890df60dd457f835482730fd428686af0c2a1a9c2aa810f0a2a145c30684d7009604e47348023272e1cba26bc3f50d4e135c37b850d0aee15e44a5855f0d5e1554087894d26aa20741d48d4d07b2103c28a8517006e036ca16853d145222d4aad8e691aee250c49944d787ea1854286855f129a183429a956109ae4e5c0408e2506a90fd62b283f529c215a21fac56907ea03e421884d70a691cbe64680b483171cbc70a8e3f0316385a26bd4cb01750fd635786150aea15dc35386f90ad61bf41fa823d1a5e03e493e93af1d0e457439c418d9c86135c6f4818d1c7d2f4e35786a728ea55c437e4bcd80ea01bc2574bc3822600525dac01f00e2049a4f0c9e116bd2ece79781951d952d261a18349169113e630384f8974305741878ce09673337c64b807a950b01d4039887c945328a472981471c5528a60a281511c61082e9b38db90415286e01481269423409482b81851e3d10f621e90e090533a3c17d882893eb051c0a88fe093c3059459b49cfa6ce36e494849b98c7e50ca4d2c2b90c36184c4f585dd0d120fb488a47998932183a2fcc5f920c509462928db904a10aae3d28799055506d61d483912a72554c6f141a9995e26920cfc1b50352067c7a3497f935a05ba3c2ca111cbd1b5e8448e911ff9149e29387850dae3e724bed0571f8e060c8124973886227124b3c3d107b63aba2f7c6910cc617ba4a1cca7044a34a410f8183202525061b88600840b209410249339c3239440c18e40901320240ba802e852b0a548da492b945214d2157c667055e4e5a46ec0f51671229601980371f911b3e36e86cf187201b437e4829860241fa412c82522324042412c18703263bc21f5d047203e061478543c98d221a3c1f586630791205e076934c8b53205ca7585a9208d205e91890468fcf538437042f985f235247fa82fd21011e2e41989e10e011e16756818b20211d3ea7586e18e823bcc77f81951f39037676980dd1dfd1b5e0c38f8e8d6327d44c946a59fa240b40c590da8c5718ac854469d97e20a94630469b829e0e5c3f94695872e37d233bd0111ce23d52338cc3b181d1936286922e8c9301b4917462ba14a3d84850874f2039084e109820a8c1f184c73945d58cca250c34742138baa084a2fcd02b030a3ca22eccdd302fd0be66a482fb05f23f9221ecd191e263fc2127c24f087916ae11285aa8baf1924a9c44d989ba13622d7cedf0896113c7ba452981ea14a22d5c2191f4d161e81381831f9504fe903813e8a53116c205414d829a05447cb44a587be12048f684a48a0f144c288808a89d7175c6f844d79c863952252c3df0a0d10dea09939e88170f9c25643c182c2146a1d1c16518f90e361d18cc0871305946624377914a308219cc08301690b9e33b83311f8905662db8828821f021c001815906ce55341a582cd255a093c126802f10e2189430f861b0c260b1463792db0e0e1e2c17386e112aa043c1c4838d1246118497d8491091a17c2173d54d078216bc2d5846b08c21ac406294df071e4de41bb83112235026e33293a5242a026a14ec6c3276505660ac800284bb0e34a42415986ce4ab41a584bf06f60c44a1b80b8814b19ac14c4003810e000c173825d06721fec65c8651176649c463f80ad0bda029465d8c13054a328426b8cb12ace02ec1ff8cb51bfa44e41a08940814b19b4067870506d23704b1880b9053a2d0c08981590aca02941bc4339810e000c173825d0ff649c42f684d701761a6c1a8840b015a3bfc19c8f170a52061c778440b8a92320212ec2e70006097404341f187fe18ac1a181f084bb1fec252825d081649c42a485ed02ca2f9c21b8d02894b102c12e865124e217b426b80bb0a9233c45e980ad1bfa18aa205c40b0ff60972205c40b0bda3192205d2710bda12941a893db09ae02ec3378339023a14a46e084eb017a19441ac840b0e46219443187910fc24cec26282a517e114a6ab8936106f20dfc1b4898288173184614840b18b5135e6d9927e894b17b422b42e785ce17e4173858684d318c4152824104d1124e64d854b19890b9e00185ed09260b9c2a58c64892717b42a4854f13e5115e0b28d66886f0d0c338440b89ee4fc21aaccd7192507c634a85288007000c0f88cc9197908168278f17030a408a0f8c1f1010e08141aa95c1019e14d41b494ff06b21f9a19cd5c506721d02196c0ab06590d5606791b3081610341b48dc1273e1292102c20500061a72108c4371bb5081604381f1000608141aa8493090e14d41ac87850d4a091410084570422424a22bc51708ae135c09380290046084c80c9039030a02dc78244d79cde19dc1a093272a460c1222bd39f11f24d84109860e86ab021c0f88003040a1e142b3853509ae15a428a894d088a0d54326879d130a176422b823b0b620dfc1a08a2b0f5e474c91086a59b3615246db44578d4a02ac37d93a50d66115c5ec8233282e231c1b881ce88af115c6cf85491b7517662ec84628c9b0314a9885d984b607321aac3550ad2145422281630e7e205c4a587af24ca) (ReplayFast.packedGroup 6 0x2dac23a801925b606da23acb6b166600621fad3c507ea4eca20fc7d51d421fd21e1c3c31b5110262a9923e87eb0d1c12a416782ce08121d4cb7517362da4b228b44838306b40e083a8876b4ecc36586c315a10ea65d98f4c836f0d645a3419f833e0ea40db900c875306840d58f42870f154c2a88ab486ab1b0437e42e18d562bb2160cb610a9e2de214cc6cb26dd09e60a285ae833f0d4c0cf42139062084a11bc64d0c9108862448690842f060c54042118abe280a0a6c1550299081e3358206841f107c1c3420d806e372a0fac0410e8906d60a98278817f037c05f418d87e625420c5ce851cdd055e36a8cf2827318ec16041058c6a1fda06dc3dd07690046762801101b604e4542804f009a012c35786b90aea15dc5f48e590bea279c4ea89db13ba16d475e8d0e81b704e40088a85009e013402586af0d7215dc5f480db0abe17d46be40db80221ae43578be900e201d409c851f0ad10046008860d261d00460088530810703ec1f9817c80271fd4535834516050046009860d0d4e0044881808302ae34bc2af80db2852157c09c94410a6a50ac2438f0c81b7004c30686a70022440c041815702ba08e449540118106004c0ab8d2f0abe155463b8375036a50a4a208d2f02720ea401b857701b650ac0fa820f002217d47008d992b8639e2041c157002634bc3068083142a377c008855f06aa18549fd85552ac231dc0c5820d0209055e0098157031a1fec0098157031a18549d78534831b04e42ba85770bd20e5c0c683f506fd063609c85770aea17a41cb82e50e71055e00981390c2a1aec306808309421a2c3c4887c820b24f40c640838abe085a009c139075218542ba860d0aee15a400984f5020a335434480831d91041635384f50c2a04e42ba860d0aee4e5c2f48bcb147a04148818ec9180a0dec10889210c760d4c96c91a71ba104161a8853481073ae46ff892108261be2009c6150ad2187435d85750af6004c0419475020a50cc07b82eb2cb2142c61186cf2bd9041630f86bb067a183430a81390aea15dc9cb85e917961b3c381408380261aec2ba857b0b02004c2b486150c1a4e5c1bf81390aee15d42f486bb0de20bc2009c56902721abc35c85770af2004c0af9441274a53b469c80831bda36ca009c6bb002631dc1ba82ee80271aec2ba857b0026041404b8d1705dd04162b486150c1a4e5c2428bcb00264e9469c8555075215d4082852b046e055c6764105a74a0ea41c88e1d0aea14d4207810522b239946da8e0b044211d2082c6bb05dd004e2b4848517960ea41c88e1d0c2a18349cb86af0aaa04e435c861f0aee15ec2bc82d906de4e9469c82992aaa206c7058013020a493404184091b65004e30f86bb067e07441708e571c3e39140c1801282af35342278156842f04e41d4839119a2085caba4485827218542ba860d0aee1a3c2f44217827215d42bb8c1b090906361d480371cca085c0c646f997fe3452367ce651d3a061c7254485827215d42bb8c8688eb04e42bb85750c2a183434785e917961b3c1d4803700d61f742428eb8827304e423a83130d76347a2c0d43305e1135e1f9855f272111d677c813982723b121fac2df0e71004e1d480370026052c7174237875215d45678af907322ab209cc3f500da1abc353813902be0b6c11b83f50abe253437c406d8a1a01b211bc51b07ee1bea09cc3f5027217b48fc41398e5e1abc35381390df508860a581511c3504e61fa872f07ee08dc110858107520e4430e860d29d610fc09c85ed07520e4430e860d29d610fc299413998ea0fd409c83a90aea145c26b89ea846f18542ba860d0aee31dc11b868f18e1088609c872f07ea16042bb857908ea01b44a58011044100e64938039146108861d48e651d7239b47138e4b1d2e088444d950e88eb160411d83f507ee0ea41c886af0d4e145c23a8d4f2ac20ea47328eb91c2237fc1ec841329cd1be609c95ec8b030fd41fb86150c1a1a3c4d886f90b011ce61d483910aea2ce2397c3f50e5e157c03683f307811cbe37c85770af20fd4036894b0dee0b6409c83a9072215d46828ce319be2bda37cc3f5027214344a695ec831b004c7174011831a00446c846f187520e44306857b046a4bea367c0131cb603bc72844d7912a22141cc887a86ab259c1d442179cda085c73f41b5836a34c472e418d808e0104707418b9c4639aa09cc3f5031604e40c681390316135c1fa839728ea0d522d7c1a303bd04e60c583f502be135c1f981390b0301b428d418b8b02062c3c245818bda04e4298418da8ea063226bc4d70d5e1a9c50e44d787ea04e437b83f709ae057c28d858107e9135e1fa86f70c2a1aec2ba860d0aee135a2c0c1390c1a1b3c0368bd30a620d5226bc78905de31c463b868e87eb0c4c66643559b2e397a0abce071c12060c701413982ae0d54a3a813907520e4430e860d0de2157c21f8eee86ab15a40ab86af0aea18342bb86a70df21bf44b88d2f047a057493e91eb09462894a648ddf064217d471641b582aa054c72941579d8a17b409c81570abe0ea41c8861d0c1a10fc29a41578ad21abc2ba860d0aee1a9c37c86fd12e234bc11e927d23d6128ca648ddf064217d435386af0dfa1e740ab89a2827306d41fa85170272049c01194750aee15e4286894b06aa360407c94ec86ab510430a861d264e02dc23581cd0a7a))) (q (q (ReplayFast.packedGroup 6 0x37cc2bc44c382f62aec24e836d11b610144cd866d274a11844a5802b289a24a224ec80115760d4c356824d95362b6c4ff8ace81c302a428b85150abe27ac34986f706fe0d2c054855f0a1a145428b89eb0d261bdc1bf834106fa0d4c54c860f04e21c241f291210dca0db42c0824d0a9e038453d43e58e1214d21a7c3610c2906de0db835d06c22d1a0b9c6dd13ee1932054c34f015205cc1f293fd093905ce1a780a902e624ec24eca9302ca17b4574445788ae328a1a7c0a907ca130c1a785ed27c6211a1a7c4c307ca02a424e852b069d12362d885b718d90d3e38184f5090a18bc9ed85e3069e090c0b28afb0ada243a1a7ca97069e2a72242c6d515150f9605487fb02e705cc26180a90a560f9223ac48514790f962aa80030ad253fc1a884750c0251040e683e509d111d69ed83510aaa000c9878569273e196c23a83692a2612344128c3728820f9c8af82f088eb11d4ab88ed126c1130e0b98b2d015112762f680a8892f2a2c2f686d4869f1b1c1ff83990b7628bc6ba424f869e547c89c824e88eb149c2eb86e0849f251c9924173815214ac2b4893b02e617b431485ed0a9a3aca0b9c17b06a253fc10241318fce149a070cadf156a2b5454880e115b102a609880a915d611d405481310ad215540878535090e127424b849b049e05cc22a44758ad202a40988b830a6a121c8c4438da50e06f2154d21115ed093655a8ab32b962a32054c56909da04c42b4846d015214d4214882b049a2b9c574862d076a215c40c87d30b6216ec97e8ae2849b15a409880a90a6a20ac2148497093a121c236886709ee215c40c824d02e61ae41c4862d0fa616c42dd92fd0719093643384f7109e17ac433824d09860aa2126c24d25b611d492881bc9057125c24e824e904b13a446e81d2891b0da424687452c6204cc4b740a9826215a42aa8535090e127424b88e1021e10c4054879d0e0216c4412826916fd2096236862d0ca219d4415872b0e220d244128b1302f646bc96d8efd0379212e4258c94866f0dcc1ba8336909706fc3d5466b94720dfa098c1310ad219ac29a8487141919ae09885690a6a121c210849b085e57b497988470a961c1c5598abf15821b2c1da964110aa1b3c7508249157a19ac1fa48478a963ba2165c34b06f50a5624895ec826315a40988535090e0b2c2aa8321021e4c0c14a42cb8ad214d424d8487026215541658320852b152c392401180220a5226cc01109b120fe00889d68fb700443ed48338022290a418c01114f1133600884cc81d30044074481d80224ea240dc0111375202600888c68fef0044ab4442580221092069c01101a51f7600888c88f5300443d447cf80224c1209ec01102791e160089598855b0044156473180224922171c01105c51b9600894d48d7f004449a464d8022255213ec01104f9189e008936c85a7004416945f980224ed22fac011274d167e008932a822f004408b44278022109a275c01126ed101e008884687eb004431343eb80221afa190c54d0e6104c62b4846d0a6a10a4243849d092e126c21881310aaa0c8408780ab2606101c1f5854b02ca326a1f5c62d07ea152c42b88190fa616c42dd95af1ae50c860bd892917420c842a688250bf20fac4f1854b10ae2d7c5ae88190dca0cb631687d2864305ec49494410c9a2362098c5690a6a10bc210849b090e155409882cb821e4c0c0b941318936125c24e84870aaa04c42a682cb00b904c609888d8849f1b74196424da8821abc187832082630044383879d0dba1c0491788330bea167c275862702620924126824e8beb20fc8bb4407947a101c43087cf0be91d16187831111dd13d627a8ad08e7b152436586bb149a4ecc42795ed0bd6570436791808e732b4456786c30a924ecc562854b10aa213c55985eb25fe46047508acc8e63152c5b0418f831e3c62154c2a9170111d60b98b7f23024b6c30a4437871228f2203c7d50be90b2e16588610e5611d420342cb8596101e2a58b5c82e70d9c63780ab06961b4c8b08173086e05d420342cb8a9611d45af885525b6460436182ca88eb4ecc361847487430d9c1d0472fa3562cc21d0c34b18de1cf416683a085970d4c1658ea1235647ca27bd3b325e1130e3d683890d7112c63219402880f18d44fb89470c26101c4f88a32874318d44a383a112c902a602e886701522dfc5c08b6516de4ecc27b88550fc2201c4c4884b27f20e442d892fd16f902a605482698aa2362a054c8670f5901762a686f90a96265c2a484b50d962ddc9d9885710aa1e1c40c87e1100e017426184b927f20e442d892fd16e501765bb805d0a0213fc5bb8651123e22ec2078b11096218b41a4826b054a09a42e086790152556a37cc54916e91bc60b28ae88dab059455746cf86b222fa360c6c30f591aee573854915b507c60b481f08d7328f45168cc68b6b16d43258549055116d62da8b80838307043984699868e23c434c8a268d5f0d2c4ad46a786c2460230fc3490c3d15e62bd85788d17152c5604649869621c231ad4131011187e1a38b0c8c3b339c1a18c0a8c2b0d7c594460d82ca32222ecc36718de0d2c0ba85d88beb152c64e45e986920d1c5de45b58a922dda2d7c12d1ff116062aa810e8af715342a88ad48af3293c2a48a4c8aef1534b004575970615245bc44f582ca2a3a244c359153912160b28caa88eb) (ReplayFast.packedGroup 6 0x103c02b83a490fb4c9ca4d840f28ee428243dd04308723fb40ad887b2902407243dc14b03063b62425c4391fda012c27980a8887315540949043215a209421c90a90abe42ac268884b0152012400e83a11d4e22f47848003032607cc84d484ba15a10e4854855f2156134405483a1110d10e64258439215a2ed4054484b90963d8421c90431d1a51d40af901d089e3aa426584d5214a51343d483e900a200aca34484ba74a212a439cb8b2149212e0248439215a3c24439884b09dd21ce0248439208603b42368145104a15540ec877323fe21cca4880b12142103ca4b90a50ad21a8443ad475203921ce8568091203a212ea3a80a88873410c0768145104a15547d884391d06167a21ccfb1208603b4412855527c242ac4cc93a5203a410c0768145104a155421c859f8b4e076221cd0ad1096135485283e90996410c09485551d1a064484d887303e60cd4a9c84392336167a439c00302f5212e82180ed028a20942aa94a1105d211e29c94711ec2103c99346278c4e567a41ed3271ec120de5118770905703b406f90a9134e3d82412c825034e3fb2412c199035606847b0901d02264a0404e866b02ed208697493a51d0513f662c84fd1ab920060a2814b1fda4ba47d847f7a74a3d823dec7f70c7e4dca3bcc7791ec6112c7b24779889e3372396ceff0ab23ca2377c241054a26322f3c66923420fd48cf8eb08bcb07fc10091a11bb90ea6343856a858317b40708535098d038624d89cb058203841388581075257b2160c7bd09360b04258c6ef0ad10ea632186650f9e3aea160c72d01c21ef42f385e50a2e2ff437982710bea143424d94cb096239a475d953d00ba0b0429e83a902f512c62868c2711b51106025853c81c31cb43de85db0882126c258850d174a03842aa877881c3532c3f380e1110e153c43f47e795be153c56147bd8e5a126ca5f91b90a1a145c28a8693062601245da8ccb06e202e446d4779821e236a09fc13f020d019e03381d88b4f1dcc3a8890483eb451c0f2916d0b4d0106047804101ca00c40fa94aa8edf05945ca473d9eb60bf479f45f58bea486239cd2e90a791cd605485648af740ec0d081ab203612747ad422d845a15ea38dc14f0e1f1074384c02d02e51be617e908285c71b74171922e8dab0de41bf835323e90e86025923683db57f4b0688e682eb4a3c3bc41738df22d9c36a8ca51356021c0b98d711abe152c6928367074214bc38d417397ae1b5465286f916ce1cd40ba87091886021c1af8ac90cbe54144d583490e1e07b40b947358df22d9c36a8c6f19491c3e5cc841c8e131b5496d8ca48dab0c6436a8d6d132619442f68d7109562f5a36ac31913261b545ef46f98a9a357a36ac31304e202ac36e86fb0dfa179c2ed806d0f52076a35cc31910791ab632787bc8d1f1b0c9b7465b8cb62d342a68cfe8cb7196c2aa810f1549158e05485628cb733fc29d8d008c9328944f5868e8c3b0594580461594fa17a429d8a7e8bd321cc53d93f314e621d40b28a870a1a004c2b245d78bd218722dac347068623fa2bdd3670edd14ae2a68ae889ef2fe435344ed81561b7418992eb0df6144c49b444d81c6113445444c38a16143c4f5447d8d864f5a16cc0a90abe0174287850b13d61a4c00984c30abe183c384853522423aec9d7866305b211f425cc735170111f62d884f30d8612e49fa847c85b33acc0bd836d06fa0dec16d946705b224a405584351c9d130e054855f00ba143c28586930b6227ac27980130e1214d475d84c30d861b9c421872b0e1e0d041bd835308f9130e2a685531a810f961fb861918450e360ad80550a3e24341fb861880bb004c054838d00ba0f92126d2db0d9d01762af87090a6a130c126805d25b613b202ec55500ba1cf439c44ed90ce0d3cb2044c39b664b3c0d981bd053251d49d28365109615ea24ec3791ade0dfa1f2c0a9259e004c0bd81b30b690e361c687070e1214d419788da87531a44a4c866a871b004c1c680a9259e0db40bd81b10b690e3638491210a690a661c681b280270a6400983670c910a66054850d0532004c4cb86cb2c820d4c324429981c202a428682990b021aea14cc0e101521434134c26900be2dd2134c5510a922dfa126c6f916fd017e2a6826880270384054850d00261604126850d0b02145c02f835301721b3c28a89df01861e72103d057034e3ff2009c0e10152145c28a850d0abe004c126805f06a60d5c4f7837b06fa0b6c276405f8d5a4604430872b27661b2c44840138152004c1a988210a2e14544f78aba8027017c05480130db6081c75287a912fa1eac76b80150dea189a103c5170a2a0db44f7918110c21cac40093c480bf1c2407080a90026253c28683a9259e017c0bd81b080bf02a428692cf06da081c4c2805f02f614f202fc0c7179d004e07080a90a2e145428683e505321604126801306a602e449f803b106e2f62009c7090d5a004c02f8890849b1c24507824c8533038405485170a2a0f944f7850d06da0a641ab849d0d5a0d04438449d8e12283c54d8adb2b962b3a14cc0a90a2e14541f289ef10421c2407080a90abe14341f285170a2a27bc24e836d259e05ec0d8861f0532265a24ec36d259e253c1d481b129d255fc4a58463179d0f9607080a90a1a0f942c0849c87cb0f9407080a90a1a157c26144ed82f60d4c4a7837d0dee)) (q (ReplayFast.packedGroup 6 0x3ec40f980df0332015c0ad84df2bd64294850845307a222a43bb8ba6882b0ccc856805719650eae0f9904301be06642fe43a7922220ba199d0432156054c0f980570ab2222c3ba9207074e0f7c19943a7a08607cc85581530ab2222c3ba92070ee647fc3b887470406407485680df0332015c74490a929c23c2404780b1015e17eca45863d0482198441183db0667041c148c4cb010d07ce101901d2086015c85681f31fda071484e82912156156404384cb053642a4a7094411d050a6e2ac815307be041c903829a8523080c80e81f31fda071484e804b0156410c85680bd00ae51047d88e830322538484d90a90ab6113c04384e109b60efc199858883e702ac82190ad0406407406f80bd00ae3a340948291212e221404b94e121520e9c85594751f62064484d81f30a72156c3c290a509ba021a1d3c203203a410c8568291212e2214a7090a9028a037c0cc80570aba0f7c04384cb027d0a46101901d05130c1c0949043215a021474682fd1e6a41e41d38e8304160a2414884272a710e9e82180571d1a51d48558559010e0b8c20e860702e5080e05e8163039a51040b1904301be06647d888e904061d441cec773174d080e7d890430296058c474884c83f306645d341e587e60fbc1f4862a83c7114c4bb40e789a2155c1d540bb83ca5292042c08527d6078a042c0851f62078c07390ab02aa02ec80e819900ae07140e390431fda42b47b084d10ab2037c1e5898721521d6ca7087711d060762042c0bb203a02149b040e7810a022402b8523017640740f1904328ea3ec40738fed0202066420a81c71ec2037c0fc806d213606442fe41f9a08602ec80e80e71fda078c85694751f62054404280890332015c043855b215253847848e83106e0442073c0bb203a07e408980588177410c07380bb04060e5621890ac8407080c7b0800b03c6054407380bb02c60854040805721524df404384cb1db202d48568def004610d4081944d0fde42ac3ff810684074e940734103886210d485488172141039e05d840f02c6078c0cc8f09208613bc0a894e3102902ee0b181f903c6085404080890332015c74680e700163d84821815101be080c25380bb088e3c24277948b006211343a587490ab21cec85690ab0fba040a101d04302a2058c10a80812152080c05d90431e1213bc020420387b2525c85040e7a08607e402b85e12152078c10a8085010201cc0cc855b264e058c919815100ae178478480e7006242a4a1881d9111e104c3ba94ab106a428423c90af074e17745784103a9b23ec48508103072907e6821839d214a011c0f182150332054421c8f09246600c407281f91d8642a20fcc199011201cc0408085042a078c8528203073a407421c8f0924660394018804700ae12bc2cd90af0bba07e41ea83d12156534485041f981ca00c40a880571d1a52ac8df85590eaa42ac0fc88768b37078c0a88047042a06641eb91c08873080c04080ba873b0e7410190a501024d748218f0901ca00c47f681e3042a066426a8439038e3d84229948b0e961d7c4d78987215651d47d8443983c610561838f34873b078c183859a841b011c01b83d12955080e856904304063c24018840f214a011c0f18215010a06640a880e5041a42a421490a107a2230480e93611f623a0c6a1420d81ca00c4852804707a63c442ad955a8407103c85281e3086210d485490a120860544076844b008e0f6401b82150e521f0c3da80850112015ca5b955b041a2d020f1c0850102022484b89e5046a08f483c9069215e078c821887f044210e48548415214a172420790ad086a428471b8383073a1efc3dc87810f86080ca2b826d088e39ec20b45c9a15208f4110823520d20204044808513ca41e410a808126ba407443e80ed006a011439487471b2620f220ac87f010202ec84b8235047a21fc85690af0b9210d420a45c9a12e08f443f8221046a41a401a8081011202144f29079008a410c21c90a901da08542e487370efa512a2e4c14502a6052c7f690ab28f23ec221cc87f0112015c21c8973215910e684b887f132a022402b8199208610e450390ac8873111c11a823d1c6e42841109069006a0204044808513ca41e402290af042a015c3378ebb26ba10e4993901d1ec24d043a587b70f8a1ceca2b85c9028a054c85286e31fda28648554221a15e015c1f083dd07ae42a485090a513223d5c1c2822090ff425c43f88859e12410c741819305b6426a43fd097047a42bc43f83e107ba0f5c85490a1214a5364856487f8332085484b8081011202144f29079008a08d4834803520863c2407291c1208621f60a2814b1fda21eea208fb090ef1f747d8484b89c2136c169444d81be2edc445405780ae42b221cc0e501be20f4784405788723fb42aa884b2156157ca20904321523ec441280ed029621f402b88e910ee3d8443d84df214a0f4c2268a0890ef070c410405790fa212c855904308723fb4a208fb10296157c85480ed104a15540ec87710eee1f0c3ec80570a16137c852844b296e52d4a388877214121f62658057909642ac2af90a908723fb4a208fb110f63d84a3f88e90aaa410c0768825029607643bb87d900ae0254078887d088e57b202bc4391fda212c855855f215251047d8887b1ec251fc4748555208603b4412901d029607643b991ff02b63c24480943107de) (q (ReplayFast.packedGroup 6 0x3d5c33289c480af18644864015a086005485480a1104a021402b80da802b022480e80152156021407393811fd9039e08180152156022480e94751f620fcc0738f0901ca0284412808500ae04a45d38773106e47fc03f8161297202c484b8f351ec2023417e80d1051e41e2081c0152156022480e94751f62039c78480e501420214400882502063d8404e8883214a060c7f6810109aa22e20c1c0850112407400a93812155040e0738f090142022480e8015215602144008825011e040c7f681132746429422980c08207039c784840f002a42ac044901d28ea3ec407280a1010a200441280570202040c26588b88207023c1f9851b108a111c06040e7a15a0284044901d104a021402b94e12152036e2ad8a508143022480e8015215602144128057215a51d47d88e83032253849d2909b21523d84227855b16b617545c4800711cd022600a90ab00ae3a340b1808909de040c6f7408982c6005485580851002209402b8089014205840c18fed0212036c28c85232bd650ec26583f3214242940f2812f21520e0c9aa8761088e1f1c71a40db8142060c7f681090086005485581610112039c0428801104a015c37b90af0442036c1e084cb025e1d842f99069046a2ff43b38f6081b70224050801521561bdc857882507e60fbc15a83e921524284852808500ae29449d28a551ec2105c23d945901b61d2a0c1c0152156021474681830309028604281a91fda4ba405041a9a12e039c00a90ab010a2004412804303520f3c1f783f7214242bc01b962c8353005485580571d1a1f74050c0a11f6104462d38ba68143039c412821681130054855808500ae3c240d4815f25d23fb404490970142044428d40a1802a42ac1e783f307ee42a440190ae8113021400a90ab03524ba47f681091e1220044128057036a02241e783f307ee0fa405090a9215e50bca378223043a132c834907903ea14620dac0152156015c08883c0835320947d880851002039ca2d875312d1061600a90ab02b6015c387852307e64df20c1c15b0dea04f2088c109010a200441284cb014204ba073c0e501be039a081d44d00460ce43ee40a18eb60282073c7f71e1102863b88110802b021400a84cb09a23fb4a9780a111d23a0c4c7866b178502860428559104a015c52840158ab2015c4128085002a2942033c7650eb61fc43b88067020d005602b88250ab202145b884f31d1a00547f680a105c61c3a050d0ad00ae3ec44748e83274a53847b083cb21510056856808500ae20849748f611f6223a474181910226538400a909b21520cc414d909c810b015c7468199208607cc7b081831fda010c0a280852156040c784803101ca039c85480a1203a0274856855909a206142f085290db210bc21084290cce42841fa83db051606d408388850fde06a48df4185810a42ac0c190430ab2015c2748086814307cc7b080e72152410c0818f0901ca02848ff80852156060c7f681450332015c0848185102a103c2f090a512225142073c0852156060c7f6819900ae07e4073901c83f3021485583df208615740818f0901ca060c7f6819900ae13440da88850512425a081c0852156410c08190a90aba07e2081c1f31ec2040c04290ab03063fb426990a500ae0e542f041f980ae0a44081c1f31ec24c9c0fc87650fe21d8404290ab2086060c7f681450086015c85681030ab201a408341f983e63d8407881831fda410c221924d203902860f98f61014202543b980852156410c0c18fed028a06648568ea7215203b4a5840a18ee6410c0c18fed1e120394050909703f20a2427741f9a086060c7f681450332075a050d0431e1203943b981831fda05140cc888503ad021682180a126fa060c7f681f31ec202144d3815f02c2425c0fc82fb213907e67d881f31ec2410c0cc8057038e407447490ad03f2178420784311e12039440a91ff073907e60c18fed0332429426a88e48143060c7f681f31ec202140cc80571d1a080c85489a702be05847d8909703f20bec84e82fd20f20a3c050882f09aa4292050c0f50bc214a422d8643014107e67d8909703e63d84821875b0ee20ccc07281f88667060c7f681f31ec2410c17d85a5213a071c80e4203a086060c7f6814503e63d84042819901da080c7d88333038e427417d909702c20eac41787610eb61f643b881d91d0603c442388728757015c148433383063fb41018fb10066410c07681450086015c80e88e90b4a1a843d38775214a132c1f483c1212e20d417e90af229e41e2101c87502be410c0c18fed028a066402b82031e1228d4a1884cb08261da4850420383063fb40f98f61208602140788bfd17160fbc85290a109aa51f423484428307060c43d41f99e12025475390ac8307410c02b811d030603b407290a91e1226540fc90ab2b4615640b941f9a08602140ad882a8307080c0f98f6103864074821818303f1080e821814b023a07cc7b081c3203a066402b87730eea1d44903939b040642acad185590c0e42b45e290a5292e103c21a94311e11080e0f98f6103864074821875127360724042805702b6269c854855b005a1074043806d06f507ce101901d03e60ccc7f681c506f50cce101901d066651d47d88101075507ce20a84cb2086080c80e833328ea3ec40f980df0332109c78d8fec884f0ccc20a806d0996080c80e904328ea) (ReplayFast.packedGroup 6 0x9ac6e38a8d0c2a19b4010430589e60c1454187f4860b14343d8861c8207143456884f3060a0c9456986c314c20c9c37386eb0b620c1c1918acf0ca21a3c2db81390682106c56683bd0e0e1b7c081432790862104883872b0bd60c9cb0283f9151d0c8e287850b009a1a442488322864b13cc2868ad1060a1fec9ed8acf08022b2a182c50d0a1e142c18284f50d9e01c43c98323958e152c559430586c2046a13ac04d2c7d014e1e2805281ab118406a41f782b6080a08dc1f514b2046c42785eb03ee29040fa8a590236213c89287df25b629120fbd1ab0c2907d652081f501561fec2f6835114aa292c49d8a570e3e4f6c52786510c621b1c25a8a45148e294c12183ff0ef615b49f2832327cd07d605580770ff617b452a8a570ca218c475992db0c2a0d5c8d582a5048221949db892f0f0e1e4440c8a530b6209d40fb88a10c8a163c9ac962a8237046c0fa8a55149e0c14523845d22420b0c2c64305a4b2152c36486c31492294c3b58a5683eb341c525401d803a07d20c2c01d03090bee00e876c85c700742b142d9803a1cd2161c01d05b10abe00e84ec855b007415742a3803a1d12150c01d09850a6e00e864880bb007402e40a9803a02a2009c01d00250a5e00e863481070074041428b803a1762144c01d1349099600e8798848b0074283422b803a342a111c01d0931088600e89de841f00744774203803a26f209ac01d026907e600e8c06835f007449b4195803a1b4a0c6c01d151105f600e869282f3007451b4147803a28ca05bc01d1449022e00e817c80eb00744fd4073803a3122038c01d13dd01be00e8984809b00744f5402f803a00ba025c01d0115012600e879c807340147f0855d2005008632785b71a764ae433a401f8b0620b200ec203009a3784222801d0042012400f801d031a157c1d0401f8406007c45e85491185007e00e80390042083c00f8049a79a2f3200fc5552c7a000a00ec04d040601bc00f801d0092012c461854b116a121c05b8549176a14d4264404f8f1a514a026c0392a99007e101802100e201bc0398075009e007c46587c10441007e027804d003e00740bf8220809b013c01c846d0406083c026804911a622cc3168651068e005c2e989091161013e010806f00ea12b401c804f009253949564131826205ba01cc039003e00740a3817786ce05fa0a3d13d0073083c037801d016a00e2081c7a905d90086010801d003e05e4010807100de01cc03a954d06ce1f02010c22103f20084107804911560d24998884f0bd627248d588b311e622c2056c08700ed00e65da892880431fec037801d016a012401c88f3124e013c01080ad06ce0d2c500835f02060a242e3854913d9040e1078071009a007c7819081032a049c7d440ad809200e447988d3009e008405685c70aa227b2056c8d311fe083c037801d016a0134024804b0512154c4cf8c2712f602b47668ee5035e44f47754039841e013c08181770dc617b4091886d12ba249c518824511fe16d41448359007257c4115830505460a843d78147061a474c3d2859d14ee20e20bbc7fb0515040e11183690536040c2f688d30a8a285a081c22306d20a6c02482b3009a199c14b8625003e00740bb804f00960a2c29e912704ca1504081429b80920acc0268667052e184c111836923d6262a145c95d02ca28fa132c0490096073429e88b4831b1594037828b04ca1c5c476818c845725741158a308523420c17e90b484cb01c403a8264851701bc03a892d2ba6532c47684a88513249c1008a3084cb1a8c28f4223809a0124b19420f841e21bc2a6888c841f55341108163041d0886024804b0399083e1b3836910f248e430a4203833244f40fcc049088107de32988a283e74fdc8c0413da0ae068481240c799522e6a029c6df0cd2468498b95bd04620fdc029850f018e23bc045901708c203cc3d0405380a615cc0ad93172a021b7c33495bd262e0fdc8d0823100a615cc0ad808b0ba21bcc0f9813d0916269c887933f0ec6259420681f4827b1184a9886210279014e98b91a100a654040f986f700da1af48ac82ea80a7136c354931707ee19a4265859502be07dc23092ff07e2184402941f7a3ee1aa498b859503ee50241618681075a132c029d25b0a5a3f4487490f115c2401c1e8838300a507de35a86a9262e468433495970f661014323846b07ea0a2c2f340c7a62e0fdc8d082310dbe19a4ade850d24ca143c98a88ef128a022c230846307e21844063892526ce1aa42c9416982d2480a0fac0ab14420faa0f9c3c5253907b6957931683cb411c0d0901e836b0f9c9c641a98bda30aa0c2c7050c820ab20c1c5f509c24b3a03bca5102062e340c18b3f068e01dc6fb8b1483072c54384841d25b62cac03b8103171a29441a4813703de09943c185eb06be4602081c5ed083a040c1a6951f162a4b6c03b8b2b02b207b45c341038bda10740b28b3e80ef1c3c2f68b8900ee2e1458a8a51171a05cc98f88570fa2040c5a884b716f5040eaa195f480ef2c545288b8d02e64c7c42b80770cce040c59f824906921c1c31f85db0762173c1fa839103de083c1928c5d16a21afcafa4077962a2e3431d8a51069201dc595413786960b147454103962a1ae45c68a51068654248ea885b265d039e31c81f681b7021c52840a1a5d204dc16482ec8113042c425813a810b))))) (q (q (q (ReplayFast.packedGroup 6 0xcc39d877500fe056c7fc8dfb034a57948659455051e1be215ec2c905d50a5e1ea83db21a60e14867428b861e4d1c17540f9881e4d2a042c42d07da03e404287bd1ead094e36d86df0a3d09362659207020d07ae1c294dd085652942d081eb07160fd2124c0ed1ced091e1f9936883130624974824700ee069c82b42479fba01dc08681ab23923ce20d4c1430066010c1ea8cee831301dc0cf80770352062406d41a9a5d206c206dca3b0352036c03b83670e1e1b7417d41a9952a06a40b986cb07fa299a052c0a50192091c14b854b15d2059454986c3049a5902123c0c9014a0a5c12480a507f6194c145862f0a96207c9468ae310ae1f4440c84190cf229941298659048e2b9214dc01105b10a5e2a58aea849302942a58ac6848f0c4c2e640c98bda0294064854b15d103261a880a5227203242a593bf15c503262a58020814b029456182970dc63ba4052893b1585029614d8ee9057a032430a83650149032614d8ac10d8617da052c2490ca20a6c560828b0c5e0cb433c85b10b6e0a7c55e8247014a1f34af68dd701920f0a15ec29b15821b0c475429b9e2a4c0c68e428b881e11dc239828b156a004451742978bda2b02145c4730a922ada0d4c1a915e90016076844b0009097612e8adf15220a2c56c86c907fa298a145c28b15b62a4414b85db13650a5e31f896d0e261852145c6511522097456f84ab14c509deaf695c10af109be166829684bb31e42f68adc847b126c07085ef275d007e2dd801f279d08be5b1841c845707cc15e8da483e714ec2a6807682af055c60986150aaa000c117417582ae304c2a48c1482af08ac61087fb03e630741158c21099605d4607823d04ba1fd4ad486df26020f148d08053181a3044273958502ae4d9c3bd95d91831097660e8c11182a05d436385b702ae4d2448b82f72bfd08f69d88c16845730440ba822b183a18b4361870b109e17ac0ab9180845730549d88c170a96303c13a93e283e7152c60a4175982a05d429d8c1682eb307c0ba855503e608ac60f8013098d08ae001861483e7307c11581f3183a0b04609822f8aa22c7a0f9c5ed18422c7c0f9884f0bd61a9a115cc170a8a2c7a0f9d3c10c2905d62f68c2082af4ec460b8c1502ae1fd429d8c170dc6152460982d900a6152c3384157896a1b1c37185b71d4220b40ab84f301520b8c961846d065a0dda0abc56f19861b9c17f93448207040c5d840e981ea03a209bc137184a09dc09b8c2525b631f42f68cfd02ae19442558bc0826f05d411e8cfb02ae08ac67e862d03e616c4136813718fa08bc00b413781561b6c18986ff0e0e0b1409b864d26ce2e442d684d904b908f60ab822b19fa1b0c5e0835f047a4dba115c1f302ae17b467d85bb27b633d20f9c1572356219440c826b178105d667b81570ca22f0412082a504020d7c8b7415799f21fec0ab828b184a05d467b820106be42248a092cd06f9055e1378cfb02ae2d2c1b383a282af08ac1458c2506a6581443281f302ea33dc67c849102ae2f02145c26f04ef33ec0b292db18f909be0f98cfd19f2004c1608cf12562153c674423d86922a8a115c55319d107ce0b9853b004101f603e86630456020414d407d8cc6128403e417599f205d467d81f30ffa059463e86df0c9a12ec25e828a845f0d1c55141f399e21524010417582ea31f44b58805026d0776348856b05720adc03741758b6633f45e08123292e0ec42c88cf4820705945ee40218042040c2f6845700432b1c1a592db058a05d48888e8b062617b49b394411ad22f541a4802105f205cc1b3930316ca16bc6ab417592764b6c620835f1ad2219cb02886117aa1cac57940218aaa00820abd1d30f22199432b824106be08042ce922104ee09cc1d785b1017a0a7c232868c8207328c18c8d6908ae040c5ea834507fa1fe4364832b1ac1040e15f8c411a964d42010cd6902e614c45638beb194600842a28b6480430d9c96d834b188207745ea40118042143c28581f3009a005408184910abe02dc3e6836706fa438411e822f29fa424c008826e8207055c18281f30a1e142c02681030d8e13cc0be85b10dce2124421884123a61cac2f5928d064a05d41914325a24246ac2f44323954e152c55041758f42014c3328ebb02ea2aaa182c30515d60c8c2a6811a864707cc287850b009a008418fc367059507ce0f9850d060a055c08186c700421c1c2798ae7063e1bac37383070b6e2b9436f87a90d5d0c7e5758ae710861cac1da426f84de17a20f9c30502ae040c36384f3063e2c1c1918053160616dc0f986e71986210c17f958e86470c14506431f8206055c363802125b617a436791ab2c82218439592f914d9055e18280210206143c285850d16121b2c18f8ae902ae28f42a5964115821b3c0388792863f046c286852a860b24ec010c0210a1a014c774854b0c5109d6287850b009a09d2010c3050042143c285804d17e6152c76e82759d7609d418f43058042055e28681570a1e142c0268ae9060a14d4958868a860b58fc34541578a1a143c285804d1d761a2c57440218a1a00845808305279a055a182c50d004228f45808aaf02ae040c28684f327b62ba457d88d71301055e2868a3d02062c2436584891bcd008633d81030a1a0c140b286c709e602ac54f87f50b6e49a452d8a8b0dce18c49f88849152e474c40c81572b2a) (ReplayFast.packedGroup 6 0x14648b180b1081e14dc38c8e3281ff408c0078fbf06721a92035c06b099600147fc800f1f7e04040a180d3025e1d6c3b8904f01fe311478b40ffa9c2436a069d04f000a069c7fc406b801e04c40354089800a3fe400781111f7d01ae86d94e11e2e01ac86994d9219e538478b904f01ca0fcc12383c10112011c86e4089a16a003c7df80051ff2010c1ee8229051d01ae82780051ff2069c0078fbf020213547269464805b110c3ae91ff102a103c297402b912614c2007d04f1d3e003c2aa855b0ab2435c86c83f30fb9003e0028ff9209e069c0158077001e3a7c0b9802d083a021c36e87a88057003c0af80051ff2413c0d38e9f01d601ac265812728ea1ea401580ff20461374a1787a721a61d8486d82050f8e157ca3590d7219e112ca5b406b801e413c075815f000a3fe482781a71d3e049ca3a87a90056008c07f902300d6434c35084d5040a50bc86d8ea70ec251ac86b87c728fa433a035c3e904a6252a023c0051ff252648a78290801f0b640028ad721b23fe482781a7028a01dc04384e921b6003c86b94d9072e433c78b83db01ca04fa007c0051ff2069c86c8ad7028a03b41ef813e800b003c023800500d654bc16c808680d70014023800f00d604c42938569011257dc056406b800a0b64023800f12bd00160238005001e413c0358117282e2d0c7df8dc92045011e827855921b2156c86b83f3001e15541ab4005801e413c002855b0ab2435c86d90d902b6091a002c00f01a6413c00290d902b601ac08b814b22561a5c28d889f07de0fcc1fb90d3219e435c86e8047006e2d0c09d8325204600a4409844d044e08747b5909b0502420a0a5c00521b2413c0758117001e413ca0b8b431f7e26648114117801e413c0cc81a12636408a075c0ed04fa435a035c00f16860c8a002c4f305b2413c0a984f3001e034c016870f282e57bc86d806b21a60f542678bc50fd21fbc3e187d907720ecc1c08ed5000a435a035d29b10a643ec9ad94151721003e8278e9f029601ac86c8559001e434c27284e301d6045c01695ef083a02ac16986fc822f413c03590d90ab2052c0b940eba09e01ac86c85590296132c06980eb081e045c86b842d0852050650280da822f054c0768505005a1292075c00f292e434a007d04f00d643640a985590296132c06983d5020e1fa43f587c323fe25dc1d990cf0702003c07590d707da0e94827840f085a10a478b8a051d3503ae26580d300d643641ea904f02a6052c2ac81070fd21f0c1dc83b3070225dc86787ef0fb200160768005090612042dc840f2b064372044c1c325d24e94370406b89be434c26d84e102b6052c8278327064a01ac2ad90d721b60fcc29180eb01ea02241e88305219d0226371804702b6413c04490dd0dee01d485a8015044a3572044c199008e056c8278e9f022e42d404480831f7e04c400a82271a85045e2d88307139903d607282f91e2d03ae0a5815b209e0c94035855b21ae0fcc86d8e9f03060504298406b829605cc016841d0a22034c827806b21ae045c0cc81e920460c8c2268f6b01ea07240d780eb2136022e0458378835f01ac86b815b01a6413c0f483230296137c86984e109b60c9c0b9802d022e0664811844d1ed6269c10a80f5083a011ca55820d21b60f5c86790dd085206bc4f441e98296045c03590d701a6413c0e18f6b21b651d4a7081e91f7d045e827807703424e04811406b829605cc016841d0a22138426d832709be434c0ad84cb01a6413c74f80ed00d608541c580772bee06b40d0893f2196408c00a81170cba21a21c5c14b02e600b420e80d30996137c86984e109b60c9c82780ed00d60854122846d033254c41ca8323038a19342c490ca864f3a7c01980351f7e20fc837406b87a6011c035414b8996034c8278555064e435c2b480ed09be434c02383d307163efc019814b073a01aeaad806b081e1f241c8439da09e0e2c7df814b064e15a426f90d30a16056c86b855509960854025839d07420e54afb81ad034224fc8659023002a197411290b487430c9c2b4938106450e76827838b1f7e052c193856909be434c86b8555099606641ca83230dc2071407b837a872b0f4c069904f049214243b8840f0f860e46a5b8e35219e0e04ac5438b864e15a42708e9f0f510e0e2af90da864b056c8278e9f02a2052c85a80891f7d09f607280df04fa3c5c6ec8f6a81a7034c192832785fe436a192c0d3088e435c2b4844b0649034e0698327010e034c827855b0ab2435c86c83f306af056c28d432781a6510482783270ab6150c86b813102350c9e8278077034246bc81140d3a09e0c9c06990d90ab201dcafb81ad0342432c811865d0939034e19384471d3e137c869844b08a6435c7b583f301a50c9e223904f02660d5c2ad855921ae436c86c83f3064e148c7b5859918d10d5e0998199209e51047df814b0066111c0b9802d083a0d5c26f832721a63dac22581c321ae149c13e80f5134e31a40ec8215035e1ddc53b90dc86af1b7422395ef21b60d5c2e282f321f64aaa1abd0d309ce112c25d8ed521ad09f674f80eb01ca037c84d8f171ed64c9c73d8423086609f219cc3971d550cce3eb83b8864f111c2298325878e434a191d4410a4d0c1621494d1227214da17fc55f01510be607680df21b6435ca1f8f6a85ef156c86d94e121ad0a3e82790b502a2)) (q (ReplayFast.packedGroup 6 0x5560aa80232bcd05b60aa814b00460adc15c85672966579a080c1550046579c0a5947502020dc4011808903a10556080837129d64e940e895610046026ca9e87e28203052c01182b70316057c026820307de0fdc30c8155020255820aac14b0046062ca3a8d64829701bc011856500bb1fcc38740238ff6008c2aa8530804701bc38787fb004602a417f82a1021e017429a815516f2550c0b6814a827f07dc0e7402385660ae40cc802325d20a6204fd4e911e9008e0118199056653aca7488f506e21b82011c199004614f49748023033e0dc42934023827e066415982b901a23bb40128023013e0614298413f83320acc15c80a9054204fc1b881c1044e14f4a2480d1079a1802113c2b928825544a5389408383066405482a1048a236a09fc19901520a8402e855f00de0acc11394eb29d251d40e08245027e1022122c9d3065e05ec49d8534844f06640cf81b1071a3bb2111c06f06f9087e03b853f16e908661608580842b0b8c25184a1009107761608317062a077405b949905c5077618b80b703b908362f680e10a69082e054872d00ed07ae5b7820b00be07ac3fd8d8e84172dbc10581eb0aed082e5b788e706a224ec2f6918f196244e40108d8d0cb60d743bd8d8883d715e4105834903d5082e1058269000a15e43288b6f0c5a1a641a58cb08417236c473849100ba159a0f5c1eb0a9a15445f041eb9626152458841e9869600120ecca9d068a2c220e1c27705d106be1ac82bf0d3d06a629d80da834f0f1402984e8834300442b2418981b6053c3f982230a6505b62a38b8282ab15a41508b7914ea2e0c2a38b610ace1f9429a41538896114c79841438c7e47ac190814282971fec5b041438ff62e0a09fc34d02f5048e0d8811a81af035c332840682430c4c037837f062601bc136834b008e04843488123027e160414a413f80de011c09f94890cca47ba09fc06f06260df41a9826d0696048c0238087068217b409f845905a904fe42896030e21048e037829282430d2c090826d00de0c4c149412186960d0409085b10ba2176c2f682cf14561ebc8ea91d310b648841548b02824317b4023810f00de0c4c1be83530bb60d2c1a0918d109e04844288710824317442d88121244214fc6cd41219022441c51582f4823f01bc1a58ef881df1aac65f406f81de0ae415b831300de342203cc079141d0446122878a820f1cf47b340ef823e0ae415b8111062601bc083812102be1da40774121856e0c4c08f81db0bb6332a08fc1110626041c15b811f0242056c026813b07de00a408a83b103fa0bba090c371062610f408f82b706260acc105411f86e2044415c82b70626041c159941702be2e2c0918117a28210f2088c2b9056e0c4c037810704e20acc5f2870106e219f434386831292044442c87cf12be021c0c48fc482230c4c380868712921a0c33e82b9056e01bc0838be506e209c43e7895f010e02b41b0818905cd01be03780a907521c02083c2b9055d0406321843a81ff2bbc2eb81650a82327c1a48bae81eb203c1a1839a81df0ec4048407580ea080c38040eb90521b5a074c6e9116d034e0528484819b15dc2ba40bb96922c72048c1db024e00a4a1982bc80f301e41a38343181101e65dd834919c900262dd86510c664ad428e87ed00f211f442b8855109e0f6c12c8819100e17ac19686c50e4603bc0aa835f001102269d28d1a80d71b7403686fc808f01b49794005800a03d4827402d8cfe20ca002c02d21b200142ac904e800b00b40028ad7008e00b486c80051ff2003c7df810101120244035816c8123011c044802d21b200147fc800f1f7e040486d809101a60332048c00500d701acaf24089805a436400783df0262435a023c02d21b200147fc800f1f7e04040238753023d011e01690d90176434c0078fbf008e024486d80051ff2050c3ba904f0f4e076481195e5034a432c6b78015011206a4069c0a90c0d02ee01690d9001e3efc0028ff90202047c01690d9001e011c04895ef1f7e436ca4b842921ae0f7c0028ff902861d643f880a9020d024601690d9000a3fe40078fbf02023a7c0908a1f07be0f6c1f183d5052e066486b90cf21ba434c21594dd03d6420c18090cb01d25792023c02d000a2b5a016c0051ff2003c7df8143005a155482780eb01a6167c023809121a5011e016800f0262435c3a0804700d2034c82780eb0aaa00147fc8fbf0202050c22584d50a7204bc7b58761264e1f64a564091801e149c3a094eb008e005410c8227043e420c86e80bb20dd011e016904f01d615540028ff9001e3efc0a18033008602447b580ff0262435c023873b0eea09e207fc0d3005a413c0758555000a3fe40078fbf028600cc02180ff29550246016809101ff011c1c190d6808f034c016904f01d615540028ff9001e3efc0a183d307c20f6486990dd219e0e1407f81d90ee21d6c41784cb008d03fe007874128d605ba048c0d3005a413c0758555000a3fe40078fbf028600cc021806b2955022610c821f210629a4837406b801e4e943a0402d800a3fe401681a7209d00b60359023005a435c82780ed000a3fe40078fbf0202050c044874105ee02b426594a2811300b486b904f01da0222035c02d209e003c7df90d701da085a016d04f00d603fc07a9023000a3fe40cd90db072e3c5c048800f1f7e050c01684cb2256) (ReplayFast.packedGroup 6 0x9f21c2c3810696270c337801513060dd41c2957b14210e1676b93610f550e061b88014850300141a4833d06ce0d7c8d592ad0526219430d8791070256dc14086df0a920b4a1c1c005002a0dc404f813c870318c43c886ef2b6e0a021bbc0ab03050b4e1698adc86bb0d9c00142d385a60d745f58cba86bb0b4c1bb88610e560d721bbd1ab25b631521aed33117cd063e0c78a3c86af01c41be4351a16e4a8c7fe415986920012092c279059e0a24129815905bd03d636193b32c925902066c0f5000901a603487570a06049205dc61f0175003e00780cc83b3003c0ec4189801e0622074c00f01d103fe00780fe8177003c05d40c7801e031a1a7c00f0fcd0d3600785e4867b003c2eb4339801e1c9219bc00f0bfd0cbe0078454864f003c45b4325801e2f42191c00f06ed05ae007816a8643003c9044315801e2bba03cc00f00f10c3600789a8860b003c4e34301801e15c217cc00f2b110bde00788d085eb003c46642f1801e318a176c00f16f10b9e0078c9e85cb003c5b042df801e2cd216dc00f16110b5e0078c0a85ab003c6aa42d3801e3682167c00f17390b260078aea856b003c53842ab801e2a7a154c00f15a50a860078ac2852f003c5584295801e2c1a149c00f1b790a460078b82851f003c6694289801e2e5a140c00f1bb909f60078c7a84f3003c5cd4277801e367a134c00f1b7509660078bac84a7003c58e424f801e2fea123c00f177d08c60078b928373003c57e41ad801e14ca09ec13d035a06e4808420f801e14d2029c1a700a6468498b813305c608c4107410182021592122c00f281508d6007846683e32cf41a381f0845f0d2c039422781121eea0fec34112fe26fa0fac16f135a28120f8c00f170606bc59e400f801e172a0f5c2010fe9079e155830c836f056c40e4167a72e02a2007d2c30152003c9868351036e059c29341b7aa7206da007d30d001d06fe710905e836f51d437041a1833215442a681ea807b105c01e4197831e1b0c316870b109e17ac8c0819725b60d3a0cbc18f0d8618b4385884f0bd61f5459e418f845e065c328818f173a0d2c002811b06922c6a0cbc651031e2e745a38b1b036e04e20c7c1f5261a2c6c5a9824f170207c45a3415d86ce12fc16582fb061e24fc7914143a0a2063c7e041418dda1c32096c1bf035a3f8208ed38105b104160fe8a1b03b5013e316804e81930fdc61f40b787be53ea053c233289e016c3ed85f90d0a10b440640a59cf60aec37293268077172c29840358d3624a2007c93b001e125a00fc1a12bd9003e0079257003e003c082928b02ca0504549400f801e1fec064840f157e152c052401f81b617b405b400f820a17b41a887fb003e4b0c49d930f006a0bfc3058611014e0de423083530e060ebc08e86512302003c432886323a61f8469d803b0ef6131457b83c515b100ee56589b714c1007e38781430c5e04b4565962f0076007a0a1caf9159e41542b091290b624c5c29f8ada825b14ecaea8ae2824f51d4093944105920734145893e820b4f342f68105025a24ec54e412d927604b408285ed195a322c9618cc7096a0ffc9ed80a9177a336427986cd07320eec471412d8a5e4b0a082c105025a17b45f8412d820a17b45748343025904169ed8104828302a4008854904b90416082812d86a20012082c5ed025a0414568834317b904b657d834300f504162f6856d0d9a041412186370ff623ec51e41058bda29bc5e481052b39029655380a515cd047e023870e81b3185c31140b78a7618a2042c05305c501ce0288073023e0b8c38d407380e60ad408f82c500a2183c19e91610d221e849fe80ab0e0e51d417681612932540426c8567121a1e2432e92db06ce03641618535047a06f40a1406b829e01aa039c08500a2047c011807302be0b8c0a78c2a80e702dc1bc8085097e4ba416282eb00460ae496d80ab00e60cf4a2a818a816f02140ae837326c24b8a042c2c501560bb41788337062201ce14481e680d706f403b405d86220c3c0254051a7fa047c02882d90a620172028c2c500a24444162805105da0584178823503f1014602883f302be01ac02580b7092a1f8a035c2c5051501461b3826f00a2057c0cb405186ce458430d941307e60b1405582ed05e205840418235016e269c0fe94890a423c8c039403785b2053c04340358dc602ac96191032496182c30886410b9602a4008816125860bfc02884611276034c381402b806200cc0158ee3114a01ac0968037006600d40158fa500623b8c4528a0b1eae4d2c7234037825a00cc01a802b1f4a00c477188a51c5200dc3fd8a13122a162c0428690825b00c4019802b1dc62294ab0806b886a3f42015c031006a01ac78080ab05ca00ac0a0406b825a01ac01a8037044e41ccab0843520ed089e05580f729d60b9416b92b32ac2001419e924b15dd04b601a815d05be0b6c0029361202a036c0c3903480d71c3c113803500d6274404380ad25d204b47f1406b815601ac77c422785ca3be20e5c9570ace01da0e0d2e91be9062e0de811a830b07440cf807682ab190c21f409182aa057c02683f707de0adc9b09441039602ac1b88373222a02420b6c9570e1d05560af802302364d84a20853c82971dbc3fa41018406159a011c10100460acc0a594e90111052e0b6810102960adc15c815502be2e2c10184630fc5))) (q (q (ReplayFast.packedGroup 6 0x51d418582eb01524cf40b5870f068e13e429f8cba8317247449182bd06e62c120c4c05706f906160238870827f156c823413986b6197c2f18139064d04f60f5817482231094abb40cf823604f461a88f480af033c088805710d5033e02b80cf0247008c17440cf86e2033c0e983750b4603aa067c0570222033c5a18116822b411c831890720cd033e02b811106e2074408a815b029e033c8f78111029e1a1c3f991b90359033e06785de822b0dc40e88057024604eca0b8115027e2f6449f413f80ae0dc40e889531111048e079811100ae0acc02693b90cca123c1f2814e8223015c0438110819f033c4c1411186e201dc09e91af0259015e1b880570376044409f8133039d0446091805706e206ec0c280f306ea0444387413f827a01da088d38b0221048e02b806d0e1d015e09f80570396045a02bc057022f00ec3f94057822e0adc15c82b300de008c09f837100ae056c091405784062e2ca8080571dda067c1688012827f00ec3f9800700da0dc41a581890e06255c15b8117027d06260118a3d0a760e2208bc37506e2008c0c4803b022e30d40c5411785664f440d3811683130adc037802303760764099803b031207e44ab41d985720acc69e802306e223d408d41bb86e2076408f8077037623d20ecc375046e1c3a027c5e3009e0c9c27a86cf23bd047e08f80868397001c115416b82d61c3a095c0510a96072c2488012824b152c00940c7818e0b4c2a48050818f0b0c16092b1097101460108291018e4a3442b87d1081e046c12280511625031e1488b4f058654f2028c46d0922180c0094041818e010416f835f001e08d4129872310c6005400782cf06960b1402880050d22097c2d889b50b060a246358230818f0104011811a80830b7c1af800f046a094c12082cf04f2031c09291810c6200544978865130617042df87870f2220644138c510cf207fc1a582c5000a0a2c02d81d9060e0dcc82b81951e3e0bb41a88193025601020ecc00505ea0bdc0508ebf05d62fb40f792d50326099a007c00f00ee14ec148400f83b2143400741d9a5e6003a009c0130fc5070e5f5811a80270b940e1884f0bd607640098b5d0386213c2f587d5166d004e0e1884f0bd621545aa86cb03b22cdc4f082bf05822d5c00984b32459076618c844883872d5408d931f161d04b60968206837702748d841b9821e1524531417986620012076c0ed03ae1dcc8ff808f018211c4a5c4159821e052601f825c824f04dc17189831112147c0088127077e032c49f93a519322f64494811902fd049e1b881270dc2300c02d408b8572199417183e5011504de01180db007e12440bc825c820b024c05f403f81a601240a48105056a29b4530803f14b904160828159026e0c4c06987970c2a154408d822105b1056602480d30e06178c0b281d882930564193804902b20a54186865101a60ad4121840f026e15540dc844706260d643ea8303107621941a0879110320de40dd95c1029106ee06982430c2a0db41528c5104d60664194867882b3132c069854914ca1e5c0e18614809304dc069804902b2448430a81bb0f2e25d20ddd1210c2a0d6cb028863100e0b6c15485bd0371056602481bb0209012609b8159092201220ddc13701a606ec27a81d5868a38320ddca6114de297448d81d50a9e16c403d828714bd012626581590942128c02481210c2a47441c3811a8373153c150415980de1a442588080820b152416440e181b614ec16440818102048430a408181c20974138832b06264bac02382af0a260204082880881c3038409bc53f01b5038606982c101c20974106806f03ba0dfc1a08159052e27fc09b415980de08340ee837f068206e40ac81bb0d920ff44ff8a60837701bc10681dd15960dfc1a089fe837301bc36883b10bb648f454c83ef0df6128c024415985820afc0ac81b90ed60d3a0acc1bb042a0d540ac41bb89e6127c15441598ada038414b82150e0216c41c982a881a70edc06d804f0e4e4c0c12e404f876e036c1558a9d037615fc0ac846d09222a6c32880d3009e12345c74159876e036c0ac82e283770edc06d81bb05c6121c2bf41bb876e036c0acc011171d034e06981650555034e37180d302ca0c941a083bd15162a3c946885710aa213c40c87e1100e17ac0dd815904b906ee26285852aad05663288723100e1b0c246915b0fa6036c2368085083d052617c811a802f0a7c05e866f05ae2eac3168a6f0292063c18f833d002e2ef20a4c54d0d3902f60ac80bd054a185205ec273037609f410e866f017a056431880151112260c11c878f127e4ab430a82dd15d208fc328835f10ca3a8c78f8f6d0292100c9ac427d86e60052139c1590696076210ec15903b30b6c4e08a9c837719bc05e818f02b20de4002836703b102f60dd8341017a00541bc866f164603cc47a40bd83320db40dd801506e60a041a0827d02b218c430a8899113a19448d5892f048221943c88819045a314413986791d7e02f406f821d07c2357479b4281868207a6974895a837707a40cc866f050200544c1819f22ce06ea140c66f002a06644c194e901e6358c0d8427d83322cca0f4c381000905663378159031e07a4152838306c6090432a82a5069246ac2a9886505aa1e44139834d05a61524149415982b20a940f4c27d0ca20d2425581e902e905661c2828102b2) (ReplayFast.packedGroup 6 0x11bc207900329be402455483dd20024d4c7ff405b9fc235bc49f8fd9118a3e1c0af80672009012e07982bb01a2035c01289b8809300e49b38008808700e40049367001a010c10d822900ca01ac01c802b001200b484a8f0729be423c0248c911eb637ec047877323fe524405880f9211501260068043043600e4114909529be423c740806b001208cc07982bb29ee19f406b873106ce156c09b404380d600e4015800d0012010c8ac943305fa3c1c024819b192235bc80d404981ca39f40048233005a0dc400283731bf61dc43b987470eb647fc0248f5b011e2584a4594b9015e2e8c33083fb04ae182439986d4809303cc6b782bb22a6406c0248442808701ac01c802b001a0024119802d0096260c44482bb127e03ec02189f505fa4d9c783908f19223d6c01880ed191e240c845858b2129012e0358043007200ac00689f5001208cc01682b90c7e0bf49b38f070062039402d8dfb0f3e1dcc1e78751009610447d7815f21220f7c1f1908f29be425202dce810332035c648403980560034004802d06e609b413f828300c6016c4fa8039020d018e4fa8fe11e7e3b9c04781bd017d00e60d180bf05fa023c783402b801a27d4016837301ee01ac015826d050a09ec13f8283020e00e403182fd03460414a75901a80c7002c4fa8feb2006086c77b8e3d01be075c05f8777011a4d340888ffe807327d401c8e3d09d613349ae808d0a7a02fa01cc2fd03463a0405f808d099900ae0358009005a00341b9810300c601d49b381070056484c03d402b81be01bc01c82fd0346423c6fd87730eea1d442088faf01220b8c848855d0056107418480b68073002c4fa8feb0436024c01c80911f0e53ac7ec853d042d024e8018a750c7e15f433781e1191e1dd47ff87c50b16402434483e10cca170c179847e80c7040c09f8e7b00c60d9c4fc813680f7537c053407581ee0a34a19406b80120dcc02d406381ee08cc09f80a5012a0d9c292405b91fa3afa004c02d06e200141b982eb058a002403780e901a50166016811a806f0664709836d050a20c2004c37106e60bac35b8008805b01641b8802d040a00dc09f85270046001408191b70e7202ea02cc37106e60bac35b802300132024004403786e200b4293802306e608141b48103278e0bac35b8037007639ba01bc7a905b100b601682d928ea0dc43a7402d80f635bc011837106a600b401b8005053e07f497481bd28ea01ac23694e104160c2c0c98fe109a2087c176862d122500de016800d06e200141b98369010e07141168037140a00feaa98956806f021ca3a803729c21cb40c98eb6805b35bc011837128ea00fc07d802d02f60da40e2933d009f0a2c15d402d86e60dc46b7802d007e00144df947500460d9c4ec81bd245e13a4105818f1342064c93a403fa8ea00fc1b389d900d500fea3a8005029e0c52016c10d012e05dc4d6400d86e200141b99047001a16a486181870326407c7858d6f13b25384a3a8bed021224e485f82e3196e43040ef80ad07be09343ba400d86e63a64823804f1e1603dc097816b06ce01646b781c51ece2fb47f980df03ae1dc43ad805b217a00fca328987001a3ed40608919088e42fc0a4806305b200b42054063812200440da405b81be075c3b8875b08a61354060800d28c901660b58075025e0dcc823901f00b63fcc0e48f6701be024c094814501824d04770874b0e8e042ca0b87b70ee201642658063217a15540f18451217105162238453078e42f2094c373208e4304033c2d90ab2036a02dc373208e0514094901f02d601d41b48367025e013c78581cd24da019c0b787710eb6110c26584d5217a116c85f855b026e016c0938da682df04bc1b9804f1e163a648238249217e430c21887db09ad019e823814521820b643a6855909a2019a0b5c11b025f0dcc0278f0b208e066409f8f67033a04bc80f413f85065122097c373033204240278b171e15013e1b9804f208e07940d5816e809f013c08d41099fe6411c79b819b1ade407a027c373208e05ac85f8199027e018c3b8874702121d6c03a836906ce013a084c1c9033d013e7f9812f0212013a097cff3208e2fb40cc803f025d05ae1b9836906e20014823819301ca066409f80630ee647fc0c5826120d608cc13187710e8e0d9c74c8e9506a603ec15d86850cfe04dc3988f6712c2522ca5c83fb21fd04fe03a836903320dcc82380e506e200140c9813f217e05ac15b85550ab2430c860821103ee3ed47708ff3074e132c28c416b8aaa156486083f30e2901d61b9904706d206641b8800500de05ac785819301ca01d40eb8ee128822fb203ad0471e1603940c987710ee61d1c8ff818b04c2260c444906b046601d449f90bf033f30bc7b3418ba88a02bc80f808f02df35bc7b3416b86e60dc40b5823b01de0a2a0b5c36900de016a081c23300b501ee02b86e129d6149a004c18b00120c9c03d803b03160024193810302d602a40b7824b2b3e149a0b7c18b288251d4a2681b3057a08d41b981ce82070c9c03dc16f140a3bec737400983160024002834701d100260c5800501a6040c03c82552766213c2f58009235605d2004c2552766213c2f58855100e0a7c32891870b6200141a480ab177a00643d6800906a6107c586807b06f255641838da91262043a081c18b000a0d24081416b8dc2081400294412ae2)) (q (ReplayFast.packedGroup 6 0x93c981810e80130d9c1b4800906a600aa016c01706460a940b282468043003c1b3836900120d4c010802b802a005c8c088610e5605940ba82a5053a091a010c555001e0d9c1b4800906a6005401b8149019a0d0401082a51bee05d2010d18110c2441c44b8c0114560962009c36726060d74022400f801e0084020802b005a065c14e8549024a215c42788190bd603d4016805125b646ac00940518ca2003c31680210c96052c0f68084805b00840288021024a0164010820f00590106010811b26060104189834b0021010600781f10a92003c5f58b3a804300840e1800e804307cc020800f167a4b6c59491ab016e2184316872b275a0082020c1f3167a2e0400792db165246ac430872b0d864be4589400f8082003c11a4041818e194496d804080b3003402c8076808f19bc023402d825600b2028c05100590206040802c818f08bc01640c182ce00b205fc219005902f6111802c80e701cc01640bb841a00b205bc121005902c613a802c815f08f4016407d80fa00b2056c2ad005900e601c802c801b003401640a784ca00b2052c3c90059028e109802c8137026c01640a181fa00b204bc7a1005902560b8802c812719bc3c740918cde260a047c66f1111022e54c802c810754f4016407b8cde168a03cc18d005901de9d7802c80eb05f4016406fac3200b2035c6e5005900ce019802c80d319bc9c14067a42a00b2032cebb0059018e138802c80bf19bc2f8405b8ba200b202cc6650059014e331802c809f190c016404d892a00b2025c48f00590126348802c808f0cec107954b1a2651d4afc4023960a4ab4051834b0596008c9278a05035a00ec5b64013808e004c594861509ee0bc2009c54d0a9614ec0f982df115a22bc0098b2500922c849808b2f1616012c98180bc80971b2c9d98855100e215c40c862d150618142db956f2b5613fc280821b065a0a9caad404985be2c9436593b3109e17ac5f1816323020d4c582404783422ca42a68549164d00de023803680470d2c011402b8056063a01cc00d1df100ce006837c805b00b42a68048805b0164027804d00961554019802d0072043c693836725b60d2c0298c4717b60b1c6bd835f04020d2484040398072012a02cc03300960164981847480b3013c025855502b1013e0198b68809b152c024404b809200cc29d8172803f0d9c1a5801f059501260108033809200cc016853b25de2b9a024c02d00664c4c42785eb009246ac29d8c5e80934b6c019802d035e1c7201bc18500123be2019c0370066017a008c01106fd00ce019804900964c0c21b404b80922b9c5f7803706c200b498f884f0bd64b6cb028c5e8093153401bc033006e00e2022c29b0291010e00f837a80730a6c35d4037806e00e45a28b1903aa00b201cc037005a1b2c01692db0e5e21843958af3163100de019810f006e0d2c637836b02c600b4002834917de2ea44bc91c4806f4c0c51e8437005a1b2c0b2849300a61fd432b8bbb00f218ec8b8835306be055caa295c102c6039c3064033806e00e4633802d17ee18ec38786cb00ee02b436e8da50a96351c09a8dc507fa00cc17d8cce807300b406d8bf7256e4c7a01bc199045500ce8e5802d860200cc13c802d260628f416c850b0a1e0cdc0ae802c80671534134402d84ee15241344023801a0024a9982c5009d007e0068009003e0a6c011803b21c20dac00280d300f20c7418d8ab88047007c14d803b00121b3c870401f85d205240088239003e008c18b81008047052400888a7003f00ec054949902c2083c00482cd282604ec05c81cf2b9a4bf44a3400d801a01bc00f8023035a05b2006c06f003e015c01181ad0e1e00343f94023804601bc004801f00ae00cc1598615005a00dc01c8133009a0e7c137813901a500e601980372a7e0acc15c80092bf500de00f803a805b048c00fc0330046002414d81490e0e00dc00f80392562022c10781cf066a1b9200fc037003e008c14d82b702b62ee4026924f07de0fdc30c8155041e00b201cc023053657b201bc01f00660acc15b8009092207dc9e8401f804602a49f1801e8067008c00480ce805b056c080402b818e0b3a008c00906f10036004808306f1002e28680a880130dc4002802d00160d9c015800d001208cc0fb80d30292004406d80e91a12255a006c00b06ce00b41b8800501a6052497980e880170164015837106e6066400581e91895002e1b8802b00160664021400b806e002c0cc8009005623f4016800d06e20dcc9748049029a00e47338e811c523b0406f821b006500e6015819925d200dc01c81ab1f3900e6015819925d200341b88037050a00e4004823306e6076c47e802d008a06ac831404583324ba40a6800b008a00cc10d857a806700cc03484ff09f6217a019c03309fa38ba022c033029a40ec08a821b0b16416ca9283db18b100e606f80e301ba20c483040378332002401588fd046600b4006837106e63d547ad8151043601141b292e903b63ccc0248f7d0072037401b8bf48093056c050404580560dc4021c37325d2256c1b640398066002c4838f810b163dcc1ed84c118b100c60cc8298805700241198039008638f40158199009606f4015c00d008601247f5821b008a3f840158ee701ca00c401c89f5001208cc0168371000a075c3cf87730eea0f3c8ff875100b63cfc04780c12972) (q (ReplayFast.packedGroup 6 0x2c01340078002001c007811d025a001c042800100064b1403940078002000c00a800700170cc403940078002001c2c0820f0006002c033804f05fe202c054850b015a51d427980bb0e7e4e7c051800d00ea01f405285b1002e4a4c00c833d032201340a98faa802f010c00b4015800e16041078003001602a428580011e46074c08984db0c9a567c006803301420172005c00700061604107804f05fe202c054850b015a0004a3a84f301760274004817f023203245fe893f009202bc04a85b10b16092c1778341060e002c42e89c306421b0c31d81408017000400380a928ea027400180bb05fe1604405820f0a16071c004817f023203245fe893f012a0124057858b04960d0402780c10e7e117c2d8805300ca02b42798de50286112c00b40098006031a003c007000251d416c40078002000c2b3808311f2579a000c0071252014400080071be900060018015017e06b40048015000600341cb804900b600041898007017a0da44e7803700c6025c05b80ab03324e94371800b086a01ac9c4801b0d661af4170806d071e007446a80b3008a258a00dc003002a00dc00683970092022c1898007274a0bbc3bf8025005202d403f813b0399005600f80230ace007c011800305c613cc00680490b62155400a93a500120d040038051013607340e88199069616040ad84e1078e0da41b784db041e273c027843500ee34cc03e86171036018400b92930ef2006c01e890b07b20f442c34023803e00549d28003001a001c028809b039a06643878049006a258c2ad83f713fa056c1e395eb099619da00fc015000e1a5200ac0071251002e001800d0c36184c003800b06220c3c49480a700dd002e003892900a231bc9d2809903a20da412840098a4e001e003800901520144a2085970012001c02885810006083c02784f300160bfc40580bf00f202c403e85b1002a0d0400b80198032152c197401992b2152c5f88cc710ce0ff200bc671067227cc4ac8c9d02d2354200ac009000601442c09441016249b4102400b800e002417f80510b02202c00180a9041e142c02780ac801300ec003c0072882017a003c00f25d2089a001c0070aaa0054087800b002a001c02b880b0332000c9b08009005500560058003001e01448cd9519021a00bc04e81bc80175104001c0070032021402b85550006202c02c80a9001613cc285801f0046005400b802d1dae01a2016c007003202142aa800300ae202c02c80a90a16002c279801f0046005400b80110682049c9e88055053e083c20784cb1d9e1eac0df8c4f13860c84a3883d308961ab4199401786ea024c370401586f600541be8341002e00b418387cb0d86491a011c0ab00e20d5c02e80c30562074479180d90c4d007e00c804b0109006602c80070152155400c801f021e0d2c25f8367058a0a2c188850b06f6336c3d5401f800e003c028801f0046047419881bd006203c4370405980ae159c003405780b2001c042870700a20bfc02b81fd02f101660038555021e001c16c82ff00b200fc3908df480b3001c16c82ff09c2016402fc0890399016600382d905fe00fea3a88ce800f00ec02c870f000e00fc02f400780b21c3c3f98059140a01ec00380872bce1e8c023407b80f6281403d800f00be36b4af381bd025a04340c0407b80be003c9d2807b11ea08240de407b83ea017e03d805e80d30664040405980d2016401d807b8112066403d4081a74a01ee00481d080db1acc35b806d036d01a602c805080bf0334007405980b2017c00481992589017e189818900b30c4c0084057801e0b641bb812c808f00ec4ab404588da00345e38b9f002602d404683810b5602043ca879b07a63d8a021c013060a0d241a182e6804f007c007402386ca007e01180590332009c02b801f06f1009e02c866b0332007c02c40238332010c02c4019802600641a9802280330b641a9802700a2011c00c92db00be01a4022405f801e0d4c47a800f1dfa4e04a748deb034a19ca023c35306960082013c3530696008400c855506a6504c13782cd004e004c08780ab160a4ab44388613128e248c02381fb00be051a00cc55506a60d2c00c8013032a043a00cc34b25b60d4c00c88f713390116007809f06f9010e08e812c803f4a0c0964013803e004c063814880270114021801f002618a2021c0c7003f007c174801f0292010c1b385788087033c00f804300f60244047851f05b101ee067801f0aaa03442bc4043803e15e400f8149019e1854069855500860b6428b8515061a034405c8d87053e0dd403d80cb018a03bc5c880eb04b62d0c19f861b0c4a0354236835f1225033e069801f0af2033c44040d3803e57b2068c615003e005415281b914c9007e01b801f008b14ec14d80da803f011400f800f01a21b04574404581a61bc402281a881a30a6c07040cf8292375c09d815b05b103265ec87890091017e064805e819b06640e08226810b05ec0284081844a079a02cc19900a3003c3a1805105b20164055800f0306237a02cc00f036601441bb80a880a3003c01d84f0809b059409e40418546010400781b306de55c40988a3a80830104025c19900110106026804b00b900ae0d881cf001d0086006837a803323d4007401382921b740404009801e00841b383530ca20024009802b003205ca015c31500560c0c147402b856a) (ReplayFast.packedGroup 2 0x13001200040018007008d0006003803b000a00fc00040058006001c08b40038016001c08f8001001a54e4370800f000600e4000800b13b2071c002400f80060082006c003001a0dec00180010016071c0338039000e1ac2002c0070016074c3878011008e001402080fe801700040bd80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32402 : (runProg 6 (evenMask 217) (s32402,get4 s32402 0) p32402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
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
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h27 h46 h47 h63 h64 h78 h80 h86 h90 h91 h96 h106 h109 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s32402 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R (R Z7277 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u27 Z935 27),(R Z4644 u109 109),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u53 Z1881 53),(R Z5180 u86 86),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2729 53),(R (R Z6028 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4009 u78 78) u106 106),Z7588,(R u68 Z169 68)⟩,⟨Z1161,(R Z4778 u78 78),Z1161,Z1161⟩,⟨Z2052,(R Z5524 u109 109),Z2052,Z2052⟩,⟨Z2897,(R (R Z6448 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),Z4198,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1358 27),(R Z4895 u78 78),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2258,Z5673,Z2258,Z2258⟩,⟨(R Z3103 u128 128),(R (R Z6805 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z651 u109 109),Z4517,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1659,(R Z5033 u109 109),Z1659,Z1659⟩,⟨Z2581,(R Z5783 u106 106),Z2581,Z2581⟩,⟨Z3505,(R (R Z7036 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3806,(R Z7358 u46 46),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4678,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1952,Z5233,Z1952,Z1952⟩,⟨(R u117 Z2749 117),Z6146,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4041 u78 78),(R (R Z7666 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1183,(R Z4838 u78 78),Z1183,Z1183⟩,⟨Z2073,(R Z5542 u106 106),Z2073,Z2073⟩,⟨(R (R (R u57 Z2929 57) u59 59) u61 61),Z6581,(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩⟩,⟨⟨Z462,Z4242,Z462,Z462⟩,⟨Z1455,Z4925,Z1455,Z1455⟩,⟨Z2293,(R Z5708 u106 106),Z2293,Z2293⟩,⟨(R u63 (R u47 Z3231 47) 63),Z6861,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u47 Z709 47),(R Z4555 u106 106),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1744,(R (R Z5063 u86 86) u106 106),Z1744,Z1744⟩,⟨Z2649,Z5814,Z2649,Z2649⟩,⟨Z3581,Z7087,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3858,(R (R Z7430 u46 46) u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4733 u78 78) u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1974,(R (R Z5269 u106 106) u109 109),Z1974,Z1974⟩,⟨(R u117 Z2781 117),Z6246,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z303,(R Z4090 u109 109),(R (R Z7726 u64 64) u128 128),Z303⟩,⟨(R u57 Z1253 57),(R Z4856 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2151,(R Z5560 u109 109),Z2151,Z2151⟩,⟨Z2946,(R (R Z6688 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z546,Z4394,Z546,Z546⟩,⟨Z1500,Z4973,Z1500,Z1500⟩,⟨(R u63 (R u47 Z2409 47) 63),(R Z5729 u109 109),(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3359,(R Z6917 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u47 Z725 47),(R Z4577 u106 106),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1803,(R (R Z5128 u86 86) u106 106),Z1803,Z1803⟩,⟨Z2684,Z5839,Z2684,Z2684⟩,⟨Z3641,Z7138,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3882,(R (R (R Z7478 u64 64) u80 80) u128 128),(R u4 Z151 4)⟩,⟨Z1093,(R (R (R Z4758 u78 78) u86 86) u106 106),Z1093,Z1093⟩,⟨(R Z2024 u111 111),(R Z5289 u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2822 53),(R Z6342 u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4149 u86 86) u106 106),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u90 Z1329 90),(R (R Z4876 u78 78) u109 109),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2225,Z5579,Z2225,Z2225⟩,⟨(R (R Z3050 u91 91) u127 127),Z6746,(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u68 Z592 68),Z4470,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u63 (R u27 Z1572 27) 63),Z5010,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z5762 u106 106) u109 109),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3427,(R (R Z6981 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R Z784 u32 32),Z4606,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1837 4),(R (R Z5157 u86 86) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2706,Z5954,Z2706,Z2706⟩,⟨Z3710,(R (R (R Z7201 u64 64) u80 80) u128 128),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3780,(R (R Z7292 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z956,Z4652,Z956,Z956⟩,⟨(R u117 Z1907 117),(R Z5188 u86 86),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6042 u80 80),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4017 u78 78) u109 109),(R (R Z7604 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1166,(R Z4782 u78 78),Z1166,Z1166⟩,⟨Z2059,Z5528,Z2059,Z2059⟩,⟨(R Z2906 u128 128),(R (R Z6489 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4212,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1403 27),(R Z4901 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2268,(R Z5684 u109 109),Z2268,Z2268⟩,⟨Z3158,(R (R Z6828 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z657,(R Z4522 u109 109),Z657,Z657⟩,⟨(R u65 Z1694 65),Z5038,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2598,(R Z5790 u109 109),Z2598,Z2598⟩,⟨Z3534,(R Z7053 u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R (R Z7387 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z4686,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1961,(R Z5250 u109 109),Z1961,Z1961⟩,⟨Z2753,(R (R Z6168 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z242,(R Z4050 u86 86),(R (R Z7677 u64 64) u128 128),Z242⟩,⟨(R Z1203 u32 32),(R Z4842 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2079,(R Z5546 u106 106),Z2079,Z2079⟩,⟨(R u121 Z2933 121),Z6622,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z493,Z4374,Z493,Z493⟩,⟨(R Z1470 u61 61),(R Z4929 u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5714 u106 106),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3327,(R (R Z6877 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z713,(R Z4562 u106 106),Z713,Z713⟩,⟨(R Z1762 u106 106),(R Z5069 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,(R Z5821 u109 109),Z2661,Z2661⟩,⟨Z3589,Z7098,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3862,(R Z7444 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4740 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u47 Z1979 47),(R Z5274 u106 106),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u117 Z2787 117),(R Z6278 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z321,Z4106,(R Z7737 u46 46),Z321⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4861 u78 78) u106 106),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2161 u46 46),(R Z5564 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2951 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4400,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1520,Z4977,Z1520,Z1520⟩,⟨(R u63 (R u47 Z2413 47) 63),Z5735,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3384,(R Z6934 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z748,(R Z4584 u106 106),Z748,Z748⟩,⟨Z1814,(R Z5135 u86 86),Z1814,Z1814⟩,⟨Z2692,Z5845,Z2692,Z2692⟩,⟨Z3651,(R (R Z7151 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3930,(R (R Z7511 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1100,(R (R Z4762 u78 78) u86 86),Z1100,Z1100⟩,⟨(R Z2028 u111 111),Z5295,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2844 117),Z6350,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4158 u86 86) u109 109),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u90 Z1335 90),(R (R Z4880 u78 78) u109 109),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2237 u111 111),(R Z5653 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3074 u59 59) u64 64),(R Z6764 u80 80),(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩,⟨⟨Z609,(R Z4482 u109 109),Z609,Z609⟩,⟨(R u96 Z1587 96),(R Z5017 u106 106),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R Z5766 u106 106) u109 109),(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,⟨Z3446,Z6995,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z845 65),Z4613,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),(R Z5163 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2713,(R Z5970 u80 80),Z2713,Z2713⟩,⟨Z3725,(R Z7223 u46 46),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R (R (R Z7306 u64 64) u80 80) u128 128),(R u1 Z15 1)⟩,⟨(R Z968 u91 91),Z4663,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1928,(R Z5225 u106 106),Z1928,Z1928⟩,⟨(R u117 Z2740 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4024 u78 78),(R (R Z7626 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1173,(R Z4817 u78 78),Z1173,Z1173⟩,⟨Z2064,Z5533,Z2064,Z2064⟩,⟨(R Z2910 u128 128),Z6514,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4220,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R Z4912 u86 86),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2276,Z5691,Z2276,Z2276⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z6842,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z664,Z4532,Z664,Z664⟩,⟨Z1712,Z5044,Z1712,Z1712⟩,⟨Z2610,Z5798,Z2610,Z2610⟩,⟨Z3540,(R Z7071 u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3830,(R Z7399 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),Z4704,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1965,(R Z5258 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2757 53),Z6190,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z250,Z4056,Z7688,Z250⟩,⟨(R u96 Z1216 96),(R Z4847 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2083,(R Z5551 u109 109),Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R Z6638 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z523,(R Z4382 u106 106),Z523,Z523⟩,⟨Z1476,Z4933,Z1476,Z1476⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5719,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3337,Z6895,Z3337,Z3337⟩⟩,⟨⟨Z717,(R Z4567 u106 106),Z717,Z717⟩,⟨Z1782,(R (R Z5105 u86 86) u106 106),Z1782,Z1782⟩,⟨Z2666,(R Z5826 u109 109),Z2666,Z2666⟩,⟨Z3595,(R (R Z7117 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3874,(R Z7454 u80 80),(R u4 Z143 4)⟩,⟨(R Z1070 u86 86),(R Z4744 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1990,Z5279,Z1990,Z1990⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z6302 u80 80),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨Z328,Z4115,Z7748,Z328⟩,⟨(R u90 Z1316 90),(R (R Z4865 u78 78) u106 106),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u47 Z2196 47),Z5569,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2974 121),Z6725,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4408,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z4995,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R u63 (R u47 Z2420 47) 63),Z5744,(R u63 (R u47 Z2420 47) 63),(R u63 (R u47 Z2420 47) 63)⟩,⟨Z3413,(R Z6940 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),Z4593,(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u4 Z1822 4),(R Z5146 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2697,Z5853,Z2697,Z2697⟩,⟨Z3675,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3977 u78 78) u86 86),(R (R Z7538 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1135,(R (R Z4766 u78 78) u86 86),Z1135,Z1135⟩,⟨Z2032,Z5300,Z2032,Z2032⟩,⟨Z2869,Z6402,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z361 68),(R Z4169 u86 86),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u90 Z1339 90),(R Z4885 u78 78),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2241 u111 111),(R Z5663 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3088,(R (R Z6778 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z621,Z4490,Z621,Z621⟩,⟨(R u96 Z1634 96),Z5022,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5772 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3469,Z7010,Z3469,Z3469⟩⟩,⟨⟨Z871,(R Z4625 u109 109),Z871,Z871⟩,⟨(R u68 Z1860 68),(R (R Z5169 u86 86) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2717,Z5994,Z2717,Z2717⟩,⟨Z3732,(R Z7244 u46 46),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R Z7328 u46 46),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4673,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1948 u46 46),Z5229,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2744 117),Z6122,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4037 u78 78),Z7644,(R u65 Z207 65)⟩,⟨Z1179,(R Z4821 u78 78),Z1179,Z1179⟩,⟨Z2068,Z5537,Z2068,Z2068⟩,⟨(R u57 Z2918 57),(R (R Z6532 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4230,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R Z4917 u86 86),Z1447,Z1447⟩,⟨(R Z2289 u106 106),Z5698,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3206 u128 128),Z6849,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z705,Z4543,Z705,Z705⟩,⟨Z1729,Z5051,Z1729,Z1729⟩,⟨(R Z2634 u59 59),Z5808,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3548,(R (R Z7078 u46 46) u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3839,(R (R Z7419 u46 46) u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),Z4721,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1970,Z5264,Z1970,Z1970⟩,⟨(R u53 Z2761 53),(R Z6218 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4086,(R (R Z7711 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨(R u96 Z1228 96),(R Z4852 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2095 57),Z5555,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z541,(R Z4389 u109 109),Z541,Z541⟩,⟨Z1496,(R Z4969 u106 106),Z1496,Z1496⟩,⟨(R u47 Z2403 47),Z5723,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3352,Z6908,Z3352,Z3352⟩⟩,⟨⟨(R u47 Z721 47),(R Z4572 u106 106),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1790,(R Z5109 u86 86),Z1790,Z1790⟩,⟨Z2673,(R Z5832 u109 109),Z2673,Z2673⟩,⟨Z3632,Z7131,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3878,(R (R Z7464 u46 46) u80 80),(R u4 Z147 4)⟩,⟨Z1087,(R Z4749 u78 78),Z1087,Z1087⟩,⟨Z2009,(R Z5285 u109 109),Z2009,Z2009⟩,⟨(R u53 Z2818 53),(R Z6322 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z333,(R Z4134 u86 86),(R (R Z7762 u64 64) u128 128),Z333⟩,⟨(R u90 Z1325 90),(R Z4870 u78 78),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2217,Z5574,Z2217,Z2217⟩,⟨(R u121 (R u90 Z2981 90) 121),Z6734,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4413,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5004 u109 109),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u47 Z2461 47),(R Z5754 u106 106),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3420,Z6964,Z3420,Z3420⟩⟩,⟨⟨Z780,Z4599,Z780,Z780⟩,⟨(R u4 Z1831 4),(R (R Z5151 u86 86) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2701,Z5863,Z2701,Z2701⟩,⟨Z3692,(R (R Z7187 u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3996 u78 78),(R (R Z7577 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1156,(R (R Z4774 u78 78) u106 106),Z1156,Z1156⟩,⟨Z2042,Z5307,Z2042,Z2042⟩,⟨(R Z2883 u64 64),Z6430,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4178 u86 86),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u27 Z1346 27),(R Z4890 u78 78),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2248,(R Z5668 u106 106),Z2248,Z2248⟩,⟨(R Z3099 u128 128),(R Z6787 u80 80),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4506,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5027,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5777 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3475,(R Z7023 u46 46),Z3475,Z3475⟩⟩,⟨⟨(R u90 Z899 90),(R Z4637 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1871,(R Z5175 u86 86),Z1871,Z1871⟩,⟨(R u53 Z2724 53),(R Z6014 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3738,(R (R Z7256 u64 64) u128 128),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R (R Z7282 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z940,Z4649,Z940,Z940⟩,⟨(R u53 Z1885 53),(R Z5181 u86 86),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2731 53),Z6030,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4010 u78 78) u106 106),(R (R Z7596 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1163,(R Z4779 u78 78),Z1163,Z1163⟩,⟨Z2055,Z5525,Z2055,Z2055⟩,⟨Z2898,(R Z6478 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z392 1),Z4206,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u27 Z1363 27) u59 59),(R Z4896 u78 78),(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩,⟨Z2259,Z5677,Z2259,Z2259⟩,⟨(R Z3104 u128 128),Z6809,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z653,Z4518,Z653,Z653⟩,⟨(R u1 Z1663 1),(R Z5034 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z5784 u106 106),Z2582,Z2582⟩,⟨Z3527,(R Z7038 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,(R (R Z7361 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z4681,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,Z5247,Z1954,Z1954⟩,⟨(R u117 Z2750 117),Z6150,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4042 u78 78),Z7667,(R u65 Z218 65)⟩,⟨Z1185,(R (R Z4839 u78 78) u106 106),Z1185,Z1185⟩,⟨Z2076,(R (R Z5543 u106 106) u109 109),Z2076,Z2076⟩,⟨(R u121 Z2930 121),(R (R Z6597 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z464 u26 26),Z4244,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1459,Z4926,Z1459,Z1459⟩,⟨(R Z2294 u106 106),(R (R Z5709 u106 106) u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R Z6862 u64 64) u128 128),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z710,(R Z4556 u106 106),Z710,Z710⟩,⟨Z1750,(R (R Z5065 u86 86) u109 109),Z1750,Z1750⟩,⟨Z2658,(R Z5817 u109 109),Z2658,Z2658⟩,⟨Z3583,(R Z7091 u46 46),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3859,(R (R (R Z7433 u64 64) u80 80) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4734 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1975,(R Z5270 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2782 117),Z6254,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z315,(R Z4092 u109 109),(R (R (R Z7729 u46 46) u64 64) u128 128),Z315⟩,⟨(R u57 Z1254 57),(R Z4857 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2157 u46 46),(R Z5561 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2947 57),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4396,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1508,Z4974,Z1508,Z1508⟩,⟨(R u47 Z2410 47),(R Z5730 u109 109),(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3373,Z6923,Z3373,Z3373⟩⟩,⟨⟨Z742,(R Z4578 u106 106),Z742,Z742⟩,⟨Z1805,(R Z5129 u86 86),Z1805,Z1805⟩,⟨Z2689,Z5841,Z2689,Z2689⟩,⟨Z3642,Z7139,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3883,(R (R (R Z7482 u64 64) u80 80) u128 128),(R u4 Z152 4)⟩,⟨Z1096,(R (R Z4759 u78 78) u86 86),Z1096,Z1096⟩,⟨(R Z2025 u111 111),(R Z5290 u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2833 117),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4150 u86 86) u106 106),Z7797,(R u4 Z341 4)⟩,⟨(R u90 Z1330 90),(R (R Z4877 u78 78) u109 109),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2230,Z5581,Z2230,Z2230⟩,⟨Z3052,(R (R Z6747 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z599,(R Z4473 u106 106),Z599,Z599⟩,⟨(R u63 Z1573 63),(R Z5012 u106 106),(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨(R (R Z2502 u80 80) u111 111),(R (R Z5763 u106 106) u109 109),(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3428,Z6985,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),Z4609,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),(R Z5158 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2707,Z5958,Z2707,Z2707⟩,⟨Z3712,(R (R Z7214 u64 64) u128 128),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3782,(R Z7297 u80 80),(R u1 Z11 1)⟩,⟨(R Z964 u91 91),Z4657,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1909 117),(R Z5190 u86 86),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2737 117),Z6050,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4018 u78 78) u109 109),(R (R Z7611 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1167,(R Z4814 u78 78),Z1167,Z1167⟩,⟨Z2060,Z5529,Z2060,Z2060⟩,⟨(R Z2907 u128 128),(R (R Z6490 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4214 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1404 27),(R Z4904 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2273,(R Z5685 u109 109),Z2273,Z2273⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z6838 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z658,(R Z4524 u109 109),Z658,Z658⟩,⟨(R u65 Z1698 65),Z5039,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,(R Z5792 u109 109),Z2602,Z2602⟩,⟨Z3536,Z7058,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R (R Z7391 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z4688,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1962,Z5252,Z1962,Z1962⟩,⟨(R u53 Z2754 53),(R Z6174 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z244,(R Z4052 u86 86),(R (R Z7681 u64 64) u128 128),Z244⟩,⟨(R Z1207 u32 32),(R Z4844 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2080,(R Z5547 u106 106),Z2080,Z2080⟩,⟨(R u121 Z2934 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z503 27),Z4376,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R Z1471 u61 61),Z4930,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2388,(R Z5715 u106 106),Z2388,Z2388⟩,⟨Z3331,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u47 Z714 47),(R Z4564 u106 106),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R Z1763 u106 106),(R Z5070 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,(R Z5823 u109 109),Z2662,Z2662⟩,⟨Z3591,Z7100,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3866,(R (R Z7449 u46 46) u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4741 u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u47 Z1982 47),(R Z5275 u106 106),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R Z2805 u86 86),(R (R Z6290 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z322,Z4108,(R (R Z7740 u64 64) u128 128),Z322⟩,⟨(R u121 Z1279 121),(R (R Z4862 u78 78) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z5566,Z2189,Z2189⟩,⟨(R u57 Z2952 57),(R Z6716 u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4402,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R Z4992 u106 106),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R u63 (R u47 Z2415 47) 63),Z5736,(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z3385,(R Z6935 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z752 u80 80),(R Z4589 u109 109),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1815,(R Z5139 u86 86),Z1815,Z1815⟩,⟨Z2693,Z5847,Z2693,Z2693⟩,⟨Z3671,Z7152,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3962,(R (R Z7521 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1101,(R (R Z4763 u78 78) u86 86),Z1101,Z1101⟩,⟨(R Z2029 u111 111),Z5296,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2845 117),Z6394,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4162 u86 86),(R (R Z7817 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u90 Z1336 90),(R (R Z4881 u78 78) u109 109),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2238 u111 111),Z5654,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3075 u59 59) u64 64),Z6766,(R (R Z3075 u59 59) u64 64),(R (R Z3075 u59 59) u64 64)⟩⟩,⟨⟨Z615,Z4486,Z615,Z615⟩,⟨Z1593,(R Z5018 u106 106),Z1593,Z1593⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z5768 u106 106),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3451,(R (R Z7000 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z849 65),Z4614,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),(R (R Z5165 u86 86) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2714,Z5974,Z2714,Z2714⟩,⟨Z3726,(R (R Z7226 u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,Z7309,(R u1 Z18 1)⟩,⟨(R Z969 u91 91),Z4665,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,Z5226,Z1937,Z1937⟩,⟨(R u117 Z2741 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4025 u78 78),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1176,(R (R Z4818 u78 78) u109 109),Z1176,Z1176⟩,⟨Z2065,(R Z5534 u109 109),Z2065,Z2065⟩,⟨(R Z2911 u128 128),(R Z6520 u46 46),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4221 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z4913 u86 86) u109 109),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2278,Z5693,Z2278,Z2278⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z6844 u46 46),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z666,Z4538,Z666,Z666⟩,⟨Z1718,Z5045,Z1718,Z1718⟩,⟨Z2611,Z5799,Z2611,Z2611⟩,⟨Z3543,(R Z7072 u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3833,(R Z7400 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),Z4710,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1966,Z5259,Z1966,Z1966⟩,⟨(R u53 Z2758 53),Z6206,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z258,Z4068,Z7695,Z258⟩,⟨(R u96 Z1217 96),(R (R Z4849 u78 78) u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2086 57),Z5552,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2938 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z526,(R Z4384 u106 106),Z526,Z526⟩,⟨Z1479,Z4934,Z1479,Z1479⟩,⟨(R (R Z2398 u78 78) u109 109),Z5720,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3339,(R (R Z6900 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u47 Z718 47),(R Z4568 u106 106),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1787,(R Z5106 u86 86),Z1787,Z1787⟩,⟨Z2667,(R Z5828 u109 109),Z2667,Z2667⟩,⟨Z3596,(R Z7124 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3875,(R Z7455 u80 80),(R u4 Z144 4)⟩,⟨Z1079,(R Z4745 u78 78),Z1079,Z1079⟩,⟨(R u47 Z1995 47),Z5281,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2809 53),(R Z6306 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z329,Z4116,(R (R Z7753 u64 64) u128 128),Z329⟩,⟨(R u90 Z1317 90),(R (R Z4866 u78 78) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2198,Z5570,Z2198,Z2198⟩,⟨(R u121 (R u90 Z2976 90) 121),(R (R Z6730 u64 64) u128 128),(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4409,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1553,Z4999,Z1553,Z1553⟩,⟨(R u63 (R u47 Z2421 47) 63),Z5747,(R u63 (R u47 Z2421 47) 63),(R u63 (R u47 Z2421 47) 63)⟩,⟨Z3415,(R (R Z6942 u46 46) u80 80),Z3415,Z3415⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z4594,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u4 Z1825 4),(R (R Z5148 u86 86) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2698,Z5855,Z2698,Z2698⟩,⟨Z3677,(R (R Z7172 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3982 u78 78),(R (R Z7545 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1151,(R Z4770 u78 78),Z1151,Z1151⟩,⟨Z2033,Z5301,Z2033,Z2033⟩,⟨Z2878,Z6416,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z366 68),(R Z4170 u86 86),(R (R Z7836 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u90 Z1340 90),(R Z4886 u78 78),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2242,(R (R Z5664 u106 106) u109 109),Z2242,Z2242⟩,⟨Z3092,(R Z6781 u80 80),Z3092,Z3092⟩⟩,⟨⟨Z637,Z4497,Z637,Z637⟩,⟨(R u96 Z1637 96),Z5023,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5774 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3470,(R (R Z7015 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨Z877,(R Z4629 u109 109),Z877,Z877⟩,⟨(R u68 Z1862 68),(R (R Z5170 u86 86) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2718,Z6002,Z2718,Z2718⟩,⟨Z3733,(R (R Z7247 u64 64) u128 128),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,(R (R Z7331 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z4674,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1949 u46 46),Z5230,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2745 117),Z6126,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4038 u78 78),(R (R Z7651 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1180,(R Z4822 u78 78),Z1180,Z1180⟩,⟨Z2070,Z5538,Z2070,Z2070⟩,⟨(R u57 Z2926 57),(R Z6554 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4232,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1449,(R Z4918 u86 86),Z1449,Z1449⟩,⟨(R Z2290 u106 106),Z5699,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3207 u128 128),Z6850,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z706,Z4544,Z706,Z706⟩,⟨Z1734,Z5052,Z1734,Z1734⟩,⟨(R Z2635 u59 59),Z5809,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3550,(R Z7080 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3840,(R (R (R Z7422 u64 64) u80 80) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),Z4722,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1971,Z5265,Z1971,Z1971⟩,⟨(R u53 Z2762 53),(R Z6220 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4087,Z7712,(R (R Z280 u78 78) u86 86)⟩,⟨(R Z1231 u86 86),(R Z4853 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u121 Z2123 121),Z5556,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4390 u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1497,Z4970,Z1497,Z1497⟩,⟨(R u63 (R u47 Z2404 47) 63),(R Z5725 u109 109),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3353,Z6910,Z3353,Z3353⟩⟩,⟨⟨Z722,(R Z4573 u106 106),Z722,Z722⟩,⟨Z1796,(R Z5111 u86 86),Z1796,Z1796⟩,⟨Z2677,(R Z5833 u109 109),Z2677,Z2677⟩,⟨Z3635,(R Z7133 u46 46),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3879,(R (R (R Z7467 u64 64) u80 80) u128 128),(R u4 Z148 4)⟩,⟨Z1088,(R (R Z4754 u78 78) u86 86),Z1088,Z1088⟩,⟨Z2010,(R Z5286 u109 109),Z2010,Z2010⟩,⟨(R u53 Z2819 53),(R Z6326 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z334,(R Z4141 u86 86),(R (R (R Z7765 u46 46) u64 64) u128 128),Z334⟩,⟨(R u90 Z1326 90),(R Z4872 u78 78),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2219,Z5575,Z2219,Z2219⟩,⟨(R u121 Z3027 121),Z6738,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4414,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u63 Z1568 63),Z5005,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u47 Z2463 47),(R Z5757 u106 106),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3422,(R (R Z6970 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R Z781 u32 32),Z4600,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u4 Z1833 4),(R (R Z5153 u86 86) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2703,Z5864,Z2703,Z2703⟩,⟨Z3694,(R Z7191 u80 80),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4004 u78 78),Z7578,(R u68 Z166 68)⟩,⟨Z1157,(R Z4775 u78 78),Z1157,Z1157⟩,⟨Z2044,Z5310,Z2044,Z2044⟩,⟨Z2891,Z6442,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z379 68),(R Z4181 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1347 27),(R Z4891 u78 78),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2253,(R Z5669 u106 106),Z2253,Z2253⟩,⟨(R Z3100 u128 128),(R (R Z6789 u46 46) u80 80),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4508,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z5029 u109 109),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5779 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3488,(R (R Z7026 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u90 Z905 90),(R Z4639 u109 109),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u53 Z1874 53),(R Z5176 u86 86),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),Z6022,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3739,(R Z7261 u46 46),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R (R Z7286 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z947,Z4650,Z947,Z947⟩,⟨(R u117 Z1900 117),(R Z5183 u86 86),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2732 53),Z6036,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4012 u78 78) u106 106),Z7600,(R u68 Z171 68)⟩,⟨Z1164,(R Z4780 u78 78),Z1164,Z1164⟩,⟨Z2056,Z5526,Z2056,Z2056⟩,⟨Z2901,(R Z6480 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z395 1),Z4208,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u27 Z1367 27) u59 59),(R Z4898 u78 78),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2264,Z5678,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6814 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z654,Z4520,Z654,Z654⟩,⟨(R u65 Z1689 65),Z5036,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2583,(R Z5786 u106 106),Z2583,Z2583⟩,⟨Z3530,Z7042,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3809,(R (R Z7369 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z4682,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1957,(R Z5248 u106 106),Z1957,Z1957⟩,⟨(R u117 Z2751 117),(R Z6154 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4043 u78 78),(R (R Z7672 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1186,(R Z4840 u78 78),Z1186,Z1186⟩,⟨Z2077,(R Z5544 u106 106),Z2077,Z2077⟩,⟨(R u121 Z2931 121),(R (R Z6600 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z466 u26 26),Z4246,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1461,(R Z4927 u106 106),Z1461,Z1461⟩,⟨(R u47 Z2308 47),(R Z5710 u106 106),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3317,(R (R Z6868 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z711,(R (R Z4557 u106 106) u109 109),Z711,Z711⟩,⟨(R Z1760 u106 106),(R Z5066 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2659,(R Z5819 u109 109),Z2659,Z2659⟩,⟨Z3585,(R (R Z7094 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3860,(R (R Z7440 u46 46) u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4737 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1976,(R Z5271 u106 106),Z1976,Z1976⟩,⟨(R u117 Z2784 117),Z6258,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z316,Z4094,Z7733,Z316⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z4859 u78 78) u106 106),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2159 u46 46),(R Z5562 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2948 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4397,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1509,Z4975,Z1509,Z1509⟩,⟨(R u63 (R u47 Z2411 47) 63),Z5732,(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3375,(R Z6928 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z743,(R Z4579 u106 106),Z743,Z743⟩,⟨Z1808,(R Z5131 u86 86),Z1808,Z1808⟩,⟨Z2690,Z5843,Z2690,Z2690⟩,⟨Z3645,(R Z7141 u46 46),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3884,(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),(R u4 Z153 4)⟩,⟨Z1098,(R (R (R Z4760 u78 78) u86 86) u109 109),Z1098,Z1098⟩,⟨Z2026,Z5293,Z2026,Z2026⟩,⟨(R u117 Z2835 117),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4151 u86 86) u106 106),Z7801,(R u4 Z345 4)⟩,⟨(R u90 Z1331 90),(R (R Z4878 u78 78) u109 109),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2235,Z5582,Z2235,Z2235⟩,⟨Z3072,Z6751,Z3072,Z3072⟩⟩,⟨⟨Z602,(R Z4474 u106 106),Z602,Z602⟩,⟨(R u96 Z1581 96),(R (R Z5013 u106 106) u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R Z5764 u106 106) u109 109),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3430,Z6986,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z840 65),Z4611,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),(R Z5159 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2709,Z5962,Z2709,Z2709⟩,⟨Z3713,Z7217,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3783,(R Z7298 u80 80),(R u1 Z12 1)⟩,⟨Z966,Z4659,Z966,Z966⟩,⟨(R u117 Z1913 117),Z5223,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2738 117),Z6052,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z175,(R (R Z4020 u78 78) u109 109),(R (R Z7617 u64 64) u128 128),Z175⟩,⟨Z1169,(R Z4815 u78 78),Z1169,Z1169⟩,⟨Z2061,Z5530,Z2061,Z2061⟩,⟨Z2908,(R (R Z6492 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z418 65),(R Z4216 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z4907 u86 86),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2274,Z5689,Z2274,Z2274⟩,⟨(R (R Z3180 u61 61) u64 64),Z6839,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z660,Z4526,Z660,Z660⟩,⟨(R u65 Z1700 65),Z5040,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,(R Z5793 u109 109),Z2607,Z2607⟩,⟨Z3538,(R Z7064 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z4701,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1963,Z5255,Z1963,Z1963⟩,⟨(R u53 Z2755 53),Z6184,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z248,Z4053,(R (R (R Z7684 u46 46) u64 64) u128 128),Z248⟩,⟨(R u96 Z1213 96),(R Z4845 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2081,(R Z5548 u106 106),Z2081,Z2081⟩,⟨(R u121 Z2935 121),(R (R Z6628 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z512 27),Z4378,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R Z1472 u61 61),Z4931,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5717 u109 109),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3333,(R (R Z6883 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u47 Z715 47),(R Z4565 u106 106),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R Z1764 u106 106),(R Z5071 u86 86),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2663,(R Z5824 u109 109),Z2663,Z2663⟩,⟨Z3593,(R Z7103 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3868,(R Z7451 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4742 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,(R Z5277 u109 109),Z1984,Z1984⟩,⟨Z2806,(R (R Z6292 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z323,Z4113,Z7746,Z323⟩,⟨(R u121 Z1280 121),(R (R Z4863 u78 78) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2190 47),Z5567,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u57 Z2954 57),Z6718,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4404,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1530 96),Z4993,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u63 (R u47 Z2417 47) 63),Z5739,(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,⟨Z3386,(R Z6936 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z4590 u109 109),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z1816,(R Z5142 u86 86),Z1816,Z1816⟩,⟨Z2694,Z5848,Z2694,Z2694⟩,⟨Z3672,(R (R Z7157 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3966,Z7523,(R u68 Z159 68)⟩,⟨Z1129,(R (R Z4764 u78 78) u86 86),Z1129,Z1129⟩,⟨Z2030,Z5298,Z2030,Z2030⟩,⟨(R u117 Z2848 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4165 u86 86),(R Z7819 u46 46),(R u4 Z352 4)⟩,⟨(R u90 Z1337 90),(R Z4883 u78 78),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2239,Z5659,Z2239,Z2239⟩,⟨(R Z3076 u59 59),Z6769,(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨Z618,Z4488,Z618,Z618⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5019 u106 106),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5770 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3454,(R (R Z7008 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z851 65),Z4616,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),(R (R Z5166 u86 86) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2715,Z5978,Z2715,Z2715⟩,⟨Z3727,(R (R Z7237 u64 64) u128 128),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R (R Z7319 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z970,Z4666,Z970,Z970⟩,⟨(R Z1945 u46 46),(R Z5227 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2742 117),Z6106,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4028 u78 78),(R (R Z7632 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1177,(R Z4819 u78 78),Z1177,Z1177⟩,⟨Z2066,Z5535,Z2066,Z2066⟩,⟨(R u57 Z2916 57),(R (R Z6529 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4222 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1438 96),(R Z4914 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2285,Z5694,Z2285,Z2285⟩,⟨Z3204,Z6846,Z3204,Z3204⟩⟩,⟨⟨Z669,Z4541,Z669,Z669⟩,⟨Z1723,Z5048,Z1723,Z1723⟩,⟨Z2613,Z5800,Z2613,Z2613⟩,⟨Z3545,(R Z7073 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3835,(R (R (R Z7410 u64 64) u80 80) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),Z4712,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1968,(R Z5260 u109 109),Z1968,Z1968⟩,⟨(R u53 Z2759 53),Z6208,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4080,(R (R Z7696 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1218,(R Z4850 u78 78),Z1218,Z1218⟩,⟨(R u57 Z2089 57),Z5553,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2940 121),(R (R Z6652 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z532,Z4386,Z532,Z532⟩,⟨Z1481,Z4935,Z1481,Z1481⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5721,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3341,(R Z6902 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z719,(R Z4569 u106 106),Z719,Z719⟩,⟨Z1788,(R (R Z5107 u86 86) u109 109),Z1788,Z1788⟩,⟨Z2668,(R Z5829 u109 109),Z2668,Z2668⟩,⟨Z3613,(R (R Z7127 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3876,(R (R Z7457 u46 46) u80 80),(R u4 Z145 4)⟩,⟨Z1082,(R Z4747 u78 78),Z1082,Z1082⟩,⟨Z2004,Z5282,Z2004,Z2004⟩,⟨(R u53 Z2810 53),(R Z6310 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z330,(R Z4122 u86 86),Z7757,Z330⟩,⟨(R u90 Z1319 90),(R (R Z4868 u78 78) u109 109),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u47 Z2207 47),Z5572,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2977 121),Z6732,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4410,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u27 Z1564 27),(R Z5002 u106 106),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2454,Z5750,Z2454,Z2454⟩,⟨Z3417,(R (R (R Z6945 u64 64) u80 80) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R Z757 u111 111),Z4596,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u4 Z1827 4),(R (R (R Z5149 u86 86) u106 106) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2699,Z5858,Z2699,Z2699⟩,⟨Z3689,(R Z7173 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3984 u78 78),(R (R Z7551 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1153,(R Z4772 u78 78),Z1153,Z1153⟩,⟨Z2036,Z5303,Z2036,Z2036⟩,⟨(R Z2880 u64 64),Z6422,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4174 u86 86),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u27 Z1342 27),(R Z4887 u78 78),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2243,(R Z5666 u106 106),Z2243,Z2243⟩,⟨Z3094,(R Z6783 u80 80),Z3094,Z3094⟩⟩,⟨⟨Z639,Z4501,Z639,Z639⟩,⟨(R u96 Z1643 96),Z5025,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5775 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3471,(R Z7018 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R Z885 u26 26),(R Z4633 u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1863 68),(R Z5172 u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),Z6006,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3735,Z7248,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3803,(R (R Z7342 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4676,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1950 u46 46),Z5231,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2747 117),Z6130,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4039 u78 78),(R (R Z7659 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1181,(R Z4823 u78 78),Z1181,Z1181⟩,⟨Z2071,Z5539,Z2071,Z2071⟩,⟨(R u57 Z2927 57),(R (R Z6566 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z440,Z4238,Z440,Z440⟩,⟨Z1450,(R Z4919 u86 86),Z1450,Z1450⟩,⟨(R Z2291 u106 106),Z5702,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3208 u128 128),(R Z6852 u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z707,Z4546,Z707,Z707⟩,⟨Z1735,Z5054,Z1735,Z1735⟩,⟨(R Z2639 u59 59),Z5811,(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3574,(R (R (R Z7081 u64 64) u80 80) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3841,(R Z7423 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),Z4723,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1972,Z5266,Z1972,Z1972⟩,⟨(R u53 Z2763 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z281,Z4088,(R (R Z7717 u64 64) u128 128),Z281⟩,⟨Z1235,(R Z4854 u78 78),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5557,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),Z6682,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4392 u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1498,(R Z4971 u109 109),Z1498,Z1498⟩,⟨(R u47 Z2405 47),(R Z5726 u109 109),(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3355,(R Z6913 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u47 Z723 47),(R Z4574 u106 106),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1799,(R Z5112 u86 86),Z1799,Z1799⟩,⟨Z2680,(R Z5835 u109 109),Z2680,Z2680⟩,⟨Z3637,Z7135,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3880,(R (R Z7470 u46 46) u80 80),(R u4 Z149 4)⟩,⟨Z1090,(R (R Z4756 u78 78) u86 86),Z1090,Z1090⟩,⟨Z2013,(R Z5287 u109 109),Z2013,Z2013⟩,⟨(R u63 (R u53 Z2820 53) 63),(R Z6330 u80 80),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4142 u86 86),(R (R Z7768 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u90 Z1327 90),(R Z4873 u78 78),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2223,Z5577,Z2223,Z2223⟩,⟨(R u121 Z3028 121),Z6739,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4416,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u63 Z1569 63),Z5008,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2472,(R Z5759 u106 106),Z2472,Z2472⟩,⟨Z3424,Z6976,Z3424,Z3424⟩⟩,⟨⟨(R Z782 u32 32),Z4604,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u4 Z1834 4),(R (R Z5154 u86 86) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2704,Z5866,Z2704,Z2704⟩,⟨Z3696,(R Z7193 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4006 u78 78),(R Z7584 u46 46),(R u68 Z167 68)⟩,⟨Z1158,(R (R Z4776 u78 78) u109 109),Z1158,Z1158⟩,⟨Z2046,(R Z5522 u106 106),Z2046,Z2046⟩,⟨Z2892,(R (R Z6445 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R Z384 u80 80),(R Z4182 u86 86),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u27 Z1349 27),(R Z4892 u78 78),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2254,(R Z5670 u106 106),Z2254,Z2254⟩,⟨(R Z3101 u128 128),(R Z6791 u80 80),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4513 u106 106),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5030 u109 109),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2560,(R Z5780 u106 106),Z2560,Z2560⟩,⟨Z3489,(R (R Z7030 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R Z913 u86 86),(R Z4641 u109 109),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 Z1877 53),(R Z5178 u86 86),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2726 53),(R (R Z6025 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3741,(R (R Z7264 u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3778,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z950,Z4651,Z950,Z950⟩,⟨(R u117 Z1903 117),(R Z5187 u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),Z6038,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4016 u78 78),(R Z7601 u46 46),(R u68 Z172 68)⟩,⟨Z1165,(R Z4781 u78 78),Z1165,Z1165⟩,⟨Z2058,Z5527,Z2058,Z2058⟩,⟨Z2904,Z6486,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z396 1),Z4210,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1394,(R Z4899 u78 78),Z1394,Z1394⟩,⟨Z2267,(R Z5681 u109 109),Z2267,Z2267⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6817 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z655,(R Z4521 u109 109),Z655,Z655⟩,⟨(R u65 Z1692 65),Z5037,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z5789 u109 109),Z2585,Z2585⟩,⟨Z3531,(R (R Z7052 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z7377,(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z4683,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1959,Z5249,Z1959,Z1959⟩,⟨(R u117 Z2752 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z225,(R Z4044 u78 78),(R Z7674 u46 46),Z225⟩,⟨Z1198,(R (R Z4841 u78 78) u109 109),Z1198,Z1198⟩,⟨Z2078,(R Z5545 u106 106),Z2078,Z2078⟩,⟨(R u121 Z2932 121),Z6606,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4248,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1469 u61 61),Z4928,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u47 Z2310 47),(R Z5713 u106 106),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3323,(R (R Z6873 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z4558 u106 106) u109 109),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1761,(R Z5067 u86 86),Z1761,Z1761⟩,⟨Z2660,(R Z5820 u109 109),Z2660,Z2660⟩,⟨Z3586,Z7096,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3861,(R (R (R Z7443 u64 64) u80 80) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4739 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,(R Z5273 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2785 117),Z6270,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z317,Z4101,Z7735,Z317⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2160,(R Z5563 u109 109),Z2160,Z2160⟩,⟨(R u57 Z2949 57),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4398,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1510,Z4976,Z1510,Z1510⟩,⟨(R u47 Z2412 47),Z5734,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3382,(R (R Z6931 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z745,(R Z4582 u106 106),Z745,Z745⟩,⟨Z1813,(R Z5132 u86 86),Z1813,Z1813⟩,⟨Z2691,Z5844,Z2691,Z2691⟩,⟨Z3647,(R (R Z7144 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3886,(R (R (R Z7488 u64 64) u80 80) u128 128),(R u4 Z154 4)⟩,⟨Z1099,(R (R Z4761 u78 78) u86 86),Z1099,Z1099⟩,⟨(R Z2027 u111 111),Z5294,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2836 117),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4157 u86 86) u109 109),(R (R Z7802 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u90 Z1334 90),(R (R Z4879 u78 78) u109 109),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2236 u111 111),Z5584,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3073 u59 59) u64 64),(R (R Z6763 u64 64) u128 128),(R (R Z3073 u59 59) u64 64),(R (R Z3073 u59 59) u64 64)⟩⟩,⟨⟨Z603,(R Z4481 u109 109),Z603,Z603⟩,⟨(R u96 Z1582 96),(R Z5014 u106 106),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R Z5765 u106 106) u109 109),(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨Z3445,(R (R Z6991 u64 64) u128 128),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z843 65),Z4612,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),(R Z5162 u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2710,Z5966,Z2710,Z2710⟩,⟨Z3719,Z7220,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R (R Z7303 u46 46) u80 80),(R u1 Z14 1)⟩,⟨(R Z967 u91 91),Z4660,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1924,Z5224,Z1924,Z1924⟩,⟨(R u117 Z2739 117),Z6074,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4023 u78 78),(R (R Z7622 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1172,(R (R Z4816 u78 78) u106 106),Z1172,Z1172⟩,⟨Z2062,(R Z5532 u106 106),Z2062,Z2062⟩,⟨(R Z2909 u128 128),Z6508,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4217,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z4910 u86 86),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2275,Z5690,Z2275,Z2275⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6840,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z663,Z4529,Z663,Z663⟩,⟨Z1706,Z5042,Z1706,Z1706⟩,⟨Z2608,(R Z5794 u109 109),Z2608,Z2608⟩,⟨Z3539,(R (R Z7067 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R (R Z7397 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z4702,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1964,Z5256,Z1964,Z1964⟩,⟨(R u53 Z2756 53),Z6188,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z249,Z4055,(R (R Z7687 u64 64) u128 128),Z249⟩,⟨Z1215,(R Z4846 u78 78),Z1215,Z1215⟩,⟨Z2082,(R Z5549 u106 106),Z2082,Z2082⟩,⟨(R u121 Z2936 121),Z6634,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z515,Z4380,Z515,Z515⟩,⟨(R Z1473 u61 61),Z4932,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5718,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3335,(R Z6886 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z716,(R Z4566 u106 106),Z716,Z716⟩,⟨Z1765,(R Z5104 u86 86),Z1765,Z1765⟩,⟨Z2665,(R Z5825 u109 109),Z2665,Z2665⟩,⟨Z3594,(R (R Z7106 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3873,(R (R (R Z7452 u64 64) u80 80) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4743 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z1986 47),Z5278,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2807 53),(R Z6298 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z327,Z4114,(R (R Z7747 u64 64) u128 128),Z327⟩,⟨(R u90 Z1315 90),(R (R Z4864 u78 78) u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u47 Z2194 47),Z5568,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2973 121),Z6719,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4406,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u90 Z1533 90),(R Z4994 u109 109),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u47 Z2418 47) 63),Z5741,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3390,(R Z6937 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z4592 u109 109),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1818,(R Z5145 u86 86),Z1818,Z1818⟩,⟨Z2695,Z5850,Z2695,Z2695⟩,⟨Z3674,(R (R Z7162 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3976 u78 78),(R (R Z7530 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1134,(R (R Z4765 u78 78) u86 86),Z1134,Z1134⟩,⟨Z2031,Z5299,Z2031,Z2031⟩,⟨Z2859,(R (R Z6400 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z353 4),(R Z4166 u86 86),(R (R Z7822 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u90 Z1338 90),(R Z4884 u78 78),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2240 u111 111),Z5660,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3086,(R Z6775 u46 46),Z3086,Z3086⟩⟩,⟨⟨Z619,Z4489,Z619,Z619⟩,⟨(R u96 Z1633 96),(R Z5021 u109 109),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5771 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3456,Z7009,Z3456,Z3456⟩⟩,⟨⟨Z864,(R Z4622 u109 109),Z864,Z864⟩,⟨(R u68 Z1859 68),(R (R Z5168 u86 86) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2716,Z5990,Z2716,Z2716⟩,⟨Z3729,Z7238,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,Z7321,(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z4668,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1946 u46 46),Z5228,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2743 117),(R Z6110 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4029 u78 78),(R (R Z7642 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1178,(R Z4820 u78 78),Z1178,Z1178⟩,⟨Z2067,Z5536,Z2067,Z2067⟩,⟨(R u57 Z2917 57),(R (R Z6530 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4224 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1439 96),(R Z4915 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2287,Z5695,Z2287,Z2287⟩,⟨(R Z3205 u128 128),(R (R Z6847 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z677 u46 46),Z4542,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1726,Z5049,Z1726,Z1726⟩,⟨Z2623,Z5805,Z2623,Z2623⟩,⟨Z3547,(R Z7077 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3837,(R Z7412 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),Z4714,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1969,Z5262,Z1969,Z1969⟩,⟨(R u53 Z2760 53),Z6214,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4085,(R (R Z7704 u64 64) u128 128),(R Z277 u86 86)⟩,⟨(R u96 Z1226 96),(R (R Z4851 u78 78) u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2093 57),Z5554,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2941 121),Z6666,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4388,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1495,Z4968,Z1495,Z1495⟩,⟨(R (R Z2400 u78 78) u106 106),Z5722,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3351,Z6906,Z3351,Z3351⟩⟩,⟨⟨(R u47 Z720 47),(R Z4570 u106 106),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1789,(R Z5108 u86 86),Z1789,Z1789⟩,⟨Z2671,(R Z5830 u109 109),Z2671,Z2671⟩,⟨Z3620,Z7128,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3877,(R (R (R Z7460 u64 64) u80 80) u128 128),(R u4 Z146 4)⟩,⟨Z1084,(R Z4748 u78 78),Z1084,Z1084⟩,⟨Z2007,Z5283,Z2007,Z2007⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z6314 u80 80),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨Z332,(R Z4133 u86 86),(R (R Z7758 u64 64) u128 128),Z332⟩,⟨(R u90 Z1322 90),(R Z4869 u78 78),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2213 u59 59),Z5573,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨(R u121 (R u90 Z2979 90) 121),(R Z6733 u80 80),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4412,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u27 Z1565 27),Z5003,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u47 Z2459 47),(R (R Z5753 u106 106) u109 109),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3418,(R (R Z6958 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R Z779 u32 32),Z4597,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u4 Z1828 4),(R (R Z5150 u86 86) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2700,Z5860,Z2700,Z2700⟩,⟨Z3691,(R Z7184 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3994 u78 78),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1155,(R Z4773 u78 78),Z1155,Z1155⟩,⟨Z2038,Z5305,Z2038,Z2038⟩,⟨(R Z2881 u64 64),Z6424,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4177 u86 86),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u27 Z1343 27),(R Z4889 u78 78),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2245,(R Z5667 u106 106),Z2245,Z2245⟩,⟨Z3098,(R Z6784 u80 80),Z3098,Z3098⟩⟩,⟨⟨(R Z646 u78 78),Z4502,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 (R Z1653 u80 80) 96),Z5026,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5776 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3472,(R (R Z7021 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R Z888 u26 26),(R Z4634 u109 109),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1864 68),(R Z5174 u86 86),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),(R Z6013 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3737,Z7251,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3805,(R (R Z7352 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z4677,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1951,Z5232,Z1951,Z1951⟩,⟨(R u117 Z2748 117),Z6134,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4040 u78 78),Z7662,(R u65 Z213 65)⟩,⟨Z1182,(R Z4824 u78 78),Z1182,Z1182⟩,⟨Z2072,Z5540,Z2072,Z2072⟩,⟨(R u57 Z2928 57),(R (R Z6568 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4241,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1453,Z4923,Z1453,Z1453⟩,⟨(R Z2292 u106 106),Z5705,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3209,(R (R Z6855 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z708,Z4548,Z708,Z708⟩,⟨Z1739,(R Z5059 u86 86),Z1739,Z1739⟩,⟨Z2645,Z5812,Z2645,Z2645⟩,⟨Z3575,Z7084,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3854,(R Z7428 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z4724,Z1023,Z1023⟩,⟨Z1973,(R Z5268 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2780 117),(R Z6234 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z302,(R Z4089 u109 109),(R (R Z7722 u64 64) u128 128),Z302⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4855 u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2138,(R Z5559 u109 109),Z2138,Z2138⟩,⟨(R u121 Z2945 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4393,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1499,Z4972,Z1499,Z1499⟩,⟨(R u63 (R u47 Z2407 47) 63),(R Z5728 u109 109),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3357,(R (R Z6916 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u47 Z724 47),(R Z4576 u106 106),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1802,(R Z5113 u86 86),Z1802,Z1802⟩,⟨Z2683,Z5838,Z2683,Z2683⟩,⟨Z3639,(R (R Z7136 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3881,(R (R (R Z7473 u64 64) u80 80) u128 128),(R u4 Z150 4)⟩,⟨Z1091,(R (R Z4757 u78 78) u86 86),Z1091,Z1091⟩,⟨Z2022,(R Z5288 u109 109),Z2022,Z2022⟩,⟨(R u63 (R u53 Z2821 53) 63),(R (R Z6334 u46 46) u80 80),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4146 u86 86),(R Z7787 u46 46),(R u4 Z339 4)⟩,⟨(R u90 Z1328 90),(R Z4874 u78 78),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2224,Z5578,Z2224,Z2224⟩,⟨(R u121 Z3039 121),(R Z6744 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4469,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z5009,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨Z2491,(R (R Z5761 u106 106) u109 109),Z2491,Z2491⟩,⟨Z3425,(R Z6978 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R Z783 u32 32),Z4605,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1836 4),(R (R Z5155 u86 86) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2705,Z5869,Z2705,Z2705⟩,⟨Z3708,(R (R Z7198 u46 46) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4008 u78 78),(R (R Z7587 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1160,(R Z4777 u78 78),Z1160,Z1160⟩,⟨Z2047,Z5523,Z2047,Z2047⟩,⟨Z2895,(R (R Z6446 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z387,(R Z4184 u86 86),Z387,Z387⟩,⟨(R u27 Z1352 27),(R Z4894 u78 78),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2256,(R Z5672 u109 109),Z2256,Z2256⟩,⟨Z3102,(R (R (R Z6792 u64 64) u80 80) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4514 u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z5032 u109 109),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2576,(R Z5781 u106 106),Z2576,Z2576⟩,⟨Z3491,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z917,(R Z4642 u109 109),Z917,Z917⟩,⟨(R u53 Z1879 53),(R Z5179 u86 86),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),(R (R Z6026 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3756,(R (R Z7271 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32402 ok32402)
