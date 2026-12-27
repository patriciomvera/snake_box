import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s28351 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3473785) (lf 548875) (lf 548875)) (node (lf 105015240155303) (lf 131956831289446) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858316945) (lf 1022420480512458788) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194343) (lf 122060555862038) (lf 16175194343) (lf 16175194343))) (node (node (lf 5167489035) (lf 136348368306220) (lf 5167489035) (lf 5167489035)) (node (lf 3825524759) (lf 8486466139891008454702) (lf 3825524759) (lf 3825524759)) (node (lf 1777753) (lf 7010438364923710062604) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 101166076067876) (lf 16443547829) (lf 16443547829))) (node (node (lf 10256777027746147745798) (lf 125351037140999) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13624713411) (lf 9372062994310682837068) (lf 13624713411) (lf 13624713411)) (node (lf 8302034753247350751392) (lf 999881590177972238) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162371) (lf 990900782289698876) (lf 3162371) (lf 3162371))) (node (node (lf 8412526037914533249156) (lf 117659421818926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124497688531386436) (lf 9372081032898448162936) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136904835915977) (lf 7010510426915794632724) (lf 136904835915977) (lf 136904835915977)) (lf 3440973))) (node (node (node (lf 7158066364012550996100) (lf 139647037456389) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11216124826914660876304) (lf 918833285130780716) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609772716176) (lf 1022420481854636088) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192074449) (lf 101165404979226) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 927820697673220230) (lf 1135002772535476270) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16711622809) (lf 8265060178308352278580) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509721) (lf 7969714092754625363980) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783975) (lf 990893084231794726) (lf 17114783975) (lf 17114783975))) (node (node (lf 5973155865) (lf 1117010364392734806) (lf 5973155865) (lf 5973155865)) (node (lf 1026932878649892996) (lf 1135030259721961556) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598382910851810972958756) (lf 8560081961807954444302) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178773) (lf 999907982081310788) (lf 3178773) (lf 3178773))) (node (node (lf 3288670245) (lf 136351522422836) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323533) (lf 1022398488803180558) (lf 130306155323533) (lf 130306155323533)) (node (lf 893027) (lf 7231970434992514236436) (lf 893027) (lf 893027)) (lf 3473751))) (node (node (node (lf 1630343) (lf 14362001413) (lf 1630343) (lf 1630343)) (node (lf 31339638579237) (lf 139646433132588) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308436063486623812) (lf 124809469542470) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974931) (lf 7010510433512864399392) (lf 974931) (lf 974931))) (node (node (lf 10805715087) (lf 1116991671687872519) (lf 10805715087) (lf 10805715087)) (node (lf 68723570810925) (lf 8412724202890844700724) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553499295948) (lf 7231916387398939181068) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641107641) (lf 7231952435987167510576) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 4093911067) (lf 1144039658604183652) (lf 4093911067) (lf 4093911067)) (node (lf 5973286983) (lf 9150611998930776129622) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563297027211302) (lf 14765113358) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457325) (lf 118761215164496) (lf 3457325) (lf 3457325))) (node (node (lf 1400875) (lf 125358150811726) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758551566) (lf 120956211978260) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1859787) (lf 114359142055956) (lf 1859787) (lf 1859787)) (lf 3375461))) (node (node (node (lf 1646745) (lf 16912539772) (lf 1646745) (lf 1646745)) (node (lf 103916265447573) (lf 1144052852273938476) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 999877191997177868) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 122060555943968) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 1144026463994478597) (lf 14161191059) (lf 14161191059)) (node (lf 12819308721) (lf 9372080995515052818484) (lf 12819308721) (lf 12819308721)) (node (lf 1843297) (lf 8560172032700990390284) (lf 1843297) (lf 1843297)) (node (lf 139104597409980) (lf 7010609525898806263864) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 3422855203) (lf 11677319212) (lf 3422855203) (lf 3422855203)) (node (lf 15638143177) (lf 9372063005305799114848) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642343) (lf 84672327663636) (lf 66528037642343) (lf 66528037642343)) (lf 3211577)) (node (node (lf 90673421184014633310388236) (lf 126458199326806) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8781650092566125297806) (lf 1022435873004388378) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980517101) (lf 990883187553255446) (lf 16980517101) (lf 16980517101)) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 96218744414351) (lf 136355548954736) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085573265) (lf 1022413883576811558) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718439) (lf 6493974574551758274586) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000834017446539126980612) (lf 139646432804871) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515577) (lf 9371909855430677545006) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 6493947545257412608012) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 990899681167441956) (lf 8121147495) (lf 8121147495))) (node (node (lf 117657945956486) (lf 131950321729620) (lf 117657945956486) (lf 117657945956486)) (node (lf 8338874188302428700867) (lf 1144027563506171982) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013430876934635680) (lf 6493974567954688507918) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3514795) (lf 1044956072446328892) (lf 3514795) (lf 3514795))) (node (node (lf 6912598055) (lf 131953073193006) (lf 6912598055) (lf 6912598055)) (node (lf 12249124496039062568972) (lf 1022401787203895308) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789388457) (lf 91269397528596) (lf 132506789388457) (lf 132506789388457)) (lf 3440975))) (node (node (node (lf 565253) (lf 11678048302) (lf 565253) (lf 565253)) (node (lf 132503030849681) (lf 1135006070465789996) (lf 132503030849681) (lf 132503030849681)) (node (lf 5704933443) (lf 1044959920468590648) (lf 5704933443) (lf 5704933443)) (node (lf 132507057856689) (lf 103364428267546) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187857) (lf 1144009971924451374) (lf 1187857) (lf 1187857)) (node (lf 12819341467) (lf 9298086853637220974644) (lf 12819341467) (lf 12819341467)) (node (lf 136904298930329) (lf 6125057699778824273932) (lf 136904298930329) (lf 136904298930329)) (node (lf 2039929) (lf 990895283255083046) (lf 2039929) (lf 2039929))) (node (node (lf 14563877015) (lf 1080987064797626464) (lf 14563877015) (lf 14563877015)) (node (lf 98531217821732469624815622) (lf 1144039658134208596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 8560136005003482988558) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211543) (lf 14765555780) (lf 3211543) (lf 3211543))) (node (node (lf 7046832169) (lf 13690896460) (lf 7046832169) (lf 7046832169)) (node (lf 130306960629901) (lf 1022431474152505358) (lf 130306960629901) (lf 130306960629901)) (node (lf 909387) (lf 103364025614356) (lf 909387) (lf 909387)) (lf 3277145))) (node (node (node (lf 1187975) (lf 15033491552) (lf 1187975) (lf 1187975)) (node (lf 33538930286613) (lf 1135024762163740716) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308434414017740820) (lf 1044959922079203408) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13651122103079349665842) (lf 96767761055776) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879456909) (lf 927853682350473292) (lf 11879456909) (lf 11879456909)) (node (lf 2072765) (lf 9371954894725486215220) (lf 2072765) (lf 2072765)) (node (lf 16913244364) (lf 7231952416195958210572) (lf 16913244364) (lf 16913244364)) (node (lf 1121531563521802424) (lf 103365904662576) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214764557) (lf 1117019160351539302) (lf 2214764557) (lf 2214764557)) (node (lf 5973352521) (lf 9298194958719975735382) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 5903633724897170210836) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457327) (lf 127557308317776) (lf 3457327) (lf 3457327))) (node (node (lf 11745452171) (lf 138552290541646) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967751) (lf 1022405086409916438) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 14899380244) (lf 1941613) (lf 1941613)) (lf 3506533))) (node (node (node (lf 1812062219) (lf 17046757502) (lf 1812062219) (lf 1812062219)) (node (lf 103915996881045) (lf 9297969756748374245422) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 6124985642184786214924) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 127554087092256) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013756563) (lf 113255335444487) (lf 12013756563) (lf 12013756563)) (node (lf 12685090977) (lf 1008918473160163404) (lf 12685090977) (lf 12685090977)) (node (lf 193520556703776) (lf 118756651761676) (lf 193520556703776) (lf 193520556703776)) (node (lf 2089087) (lf 104465953177656) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 14362001452) (lf 11476983971) (lf 11476983971)) (node (lf 647243) (lf 9298240002412830916708) (lf 647243) (lf 647243)) (node (lf 62129454227529) (lf 7010483405318030360596) (lf 62129454227529) (lf 62129454227529)) (lf 3350935)) (node (node (lf 1433647) (lf 139652339056726) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 1022407286104293408) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 990893083158052886) (lf 16980484301) (lf 16980484301)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715651726) (lf 139654620758136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178579089) (lf 936839988602601510) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718383) (lf 990879889286758426) (lf 17114718383) (lf 17114718383))) (node (node (lf 112159649513604) (lf 927837185984806917) (lf 112159649513604) (lf 112159649513604)) (node (lf 8120639513) (lf 9298185929530488422446) (lf 8120639513) (lf 8120639513)) (node (lf 66526963769417) (lf 7969687071156861091852) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523800663) (lf 14765293604) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 138547391594580) (lf 2214797335) (lf 2214797335)) (node (lf 97926090784102505085681668) (lf 9372062995410194464846) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 8560027918612425900046) (lf 1876195) (lf 1876195)) (node (lf 3227913) (lf 999907981678657598) (lf 3227913) (lf 3227913))) (node (node (lf 1035920284480454790) (lf 112162266251316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793849541) (lf 1022418279878557708) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803241) (lf 96766955749396) (lf 136905372803241) (lf 136905372803241)) (lf 3342673))) (node (node (node (lf 1613957) (lf 13691297868) (lf 1613957) (lf 1613957)) (node (lf 1466419) (lf 1080976068271767596) (lf 1466419) (lf 1466419)) (node (lf 680003) (lf 120958896332860) (lf 680003) (lf 680003)) (node (lf 1085498367919587504) (lf 999913476820959258) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5435957263) (lf 1026919677798285317) (lf 5435957263) (lf 5435957263)) (node (lf 12819194011) (lf 1026919677798547508) (lf 12819194011) (lf 12819194011)) (node (lf 1117012018962432152) (lf 999889286625263628) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496543863466033208) (lf 104464745218086) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416458905) (lf 1080989263820882020) (lf 12416458905) (lf 12416458905)) (node (lf 127008023109831) (lf 1144046255204073556) (lf 127008023109831) (lf 127008023109831)) (node (lf 8707908163813707907236) (lf 104463134605326) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490077) (lf 999917877820325958) (lf 3490077) (lf 3490077))) (node (node (lf 12416524455) (lf 126457528238156) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898132620) (lf 1022407285298987028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13355938164704931299370) (lf 7305793440084505690132) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3473755))) (node (node (node (lf 1187973) (lf 15436144742) (lf 1187973) (lf 1187973)) (node (lf 93091568025198314593337380) (lf 1144037459110920236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 15235481688) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 7231970441589584003104) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 1026932871938015237) (lf 14027202705) (lf 14027202705)) (node (lf 8523341871) (lf 9371972909123995729972) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862863) (lf 7010609501709550452748) (lf 140202833862863) (lf 140202833862863)) (node (lf 2072701) (lf 990899681972748336) (lf 2072701) (lf 2072701))) (node (node (lf 1279055281669750804) (lf 1144040758250029158) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 14027399367) (lf 9298276023513268551766) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394278) (lf 82473304375316) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375413) (lf 1818844) (lf 3375413) (lf 3375413))) (node (node (lf 33538393350181) (lf 15301640276) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609439695047) (lf 1044959918186889238) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194605) (lf 84672461881366) (lf 7584194605) (lf 7584194605)) (lf 3457383))) (node (node (node (lf 11476770955) (lf 112159112134700) (lf 11476770955) (lf 11476770955)) (node (lf 9002839869819446395028) (lf 8412634127599762243630) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 7010429357724455305228) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564565) (lf 6789194542823244169252) (lf 7852564565) (lf 7852564565))) (node (node (lf 5704687637) (lf 1144027563506122757) (lf 5704687637) (lf 5704687637)) (node (lf 104466222612656) (lf 9371909871923351961676) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025179345) (lf 14899314700) (lf 123710025179345) (lf 123710025179345)) (node (lf 210015244632126) (lf 122060556140600) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 55528894275619) (lf 16107044908) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758980235) (lf 9372081021903331885156) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642281) (lf 999887088138846228) (lf 66528037642281) (lf 66528037642281)) (lf 3227973)) (node (node (lf 26941189316623) (lf 136354475212896) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418129) (lf 1022431475360464928) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211023) (lf 104463671476246) (lf 7584211023) (lf 7584211023)) (lf 3473779)))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 26941189365801) (lf 963865983540641836) (lf 26941189365801) (lf 26941189365801)) (node (lf 8265082710607389065360) (lf 936845486160740400) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129454063665) (lf 6936768489915630878746) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81605370723237347941498886) (lf 1026916381478387758) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16711622837) (lf 9372026949020989390894) (lf 16711622837) (lf 16711622837)) (node (lf 103972048137830297584074776) (lf 6493974566855176880140) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 974935) (lf 990888686185218086) (lf 974935) (lf 974935))) (node (node (lf 3825410069) (lf 1035945571099918422) (lf 3825410069) (lf 3825410069)) (node (lf 918844288368394372) (lf 1144031961552699476) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 8560036925811680657422) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 122060556189758) (lf 3195149) (lf 3195149))) (node (node (lf 2751782949) (lf 123157382692916) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 1022435872064864268) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150634525732254580904) (lf 990893083023835156) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473749))) (node (node (node (lf 581639) (lf 13825531982) (lf 581639) (lf 581639)) (node (lf 12148170899) (lf 117653516222508) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 15235252284) (lf 48933972369477) (lf 48933972369477)) (node (lf 1085497268139327664) (lf 14765211674) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3288604689) (lf 1080962875541815348) (lf 3288604689) (lf 3288604689)) (node (lf 103366039781530) (lf 1144013269855010868) (lf 103366039781530) (lf 103366039781530)) (node (lf 23220338714) (lf 7674593209172499939340) (lf 23220338714) (lf 23220338714)) (node (lf 136905775456441) (lf 14765309990) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 1117018060839911524) (lf 1269787) (lf 1269787)) (node (lf 8486466157489772093574) (lf 8486511197877514797142) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 108861181181966) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 1044957172629045318) (lf 3195173) (lf 3195173))) (node (node (lf 15637749925) (lf 139651667968076) (lf 15637749925) (lf 15637749925)) (node (lf 44535523106831) (lf 1022420479438716948) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 107762072190996) (lf 1941675) (lf 1941675)) (lf 3408225))) (node (node (node (lf 1253521) (lf 16107233392) (lf 1253521) (lf 1253521)) (node (lf 93091568025198314593222676) (lf 1135033558256893996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104419007622332438) (lf 1859806) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859795) (lf 104464342564896) (lf 1859795) (lf 1859795))) (node (node (lf 3422773267) (lf 1080976069681348684) (lf 3422773267) (lf 3422773267)) (node (lf 17114325167) (lf 9371981916323250487348) (lf 17114325167) (lf 17114325167)) (node (lf 139653010940118) (lf 7969849200743446724620) (lf 139653010940118) (lf 139653010940118)) (node (lf 208915598770236) (lf 118759067680816) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 15100813465) (lf 1135043453861691397) (lf 15100813465) (lf 15100813465)) (node (lf 14564270277) (lf 9298185957018279116896) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243941) (lf 6936669407425293664276) (lf 62129454243941) (lf 62129454243941)) (lf 3522869)) (node (node (lf 59926672416781) (lf 16912449620) (lf 59926672416781) (lf 59926672416781)) (node (lf 131406606491791) (lf 1022418280818081818) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389501005) (lf 87970996813846) (lf 8389501005) (lf 8389501005)) (lf 3391851))) (node (node (node (lf 13624270987) (lf 125353251864620) (lf 13624270987) (lf 13624270987)) (node (lf 3825623079) (lf 1008901980485746734) (lf 3825623079) (lf 3825623079)) (node (lf 9076798002144061571222) (lf 999880490532110348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114405) (lf 6936804524210208047140) (lf 16712114405) (lf 16712114405))) (node (node (lf 83572884127876) (lf 117653516222471) (lf 83572884127876) (lf 83572884127876)) (node (lf 103366442483872) (lf 8855464088253328293964) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709890961569) (lf 999880490666328078) (lf 123709890961569) (lf 123709890961569)) (node (lf 140204243271870) (lf 999903583497863228) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 125906229436579) (lf 98967723868206) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 9372063008604333998182) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 990882087907393556) (lf 136904835916005) (lf 136904835916005)) (lf 3211591)) (node (node (lf 91277957943849737030778894) (lf 131956697071716) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901283135817486237712) (lf 15235022880) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449927727) (lf 999913476552523798) (lf 7449927727) (lf 7449927727)) (lf 3375481))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524477583) (lf 136354877866086) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573321) (lf 1022421580024102948) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114734831) (lf 14765178902) (lf 17114734831) (lf 17114734831))) (node (node (lf 3020038157) (lf 138547391594540) (lf 3020038157) (lf 3020038157)) (node (lf 4228276263) (lf 8855401021365870575662) (lf 4228276263) (lf 4228276263)) (node (lf 53332287348821) (lf 82472767504396) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135043461982748852) (lf 999902482375606308) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 118207768879251) (lf 126452763508820) (lf 118207768879251) (lf 118207768879251)) (node (lf 14161584323) (lf 9372081008709192351820) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714764448) (lf 82472901722126) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227907) (lf 108864268189756) (lf 3227907) (lf 3227907))) (node (node (lf 1026919682161262724) (lf 123156980039726) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12248998395249496195084) (lf 1022395190134030348) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136904835915945) (lf 7231871355800711905300) (lf 136904835915945) (lf 136904835915945)) (lf 3457357))) (node (node (node (lf 106501) (lf 1089580) (lf 106501) (lf 106501)) (node (lf 11879702697) (lf 98961684070444) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 882806688678707256) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 990895282449776666) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7600842263877932630150) (lf 1135002771930857479) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1116994424494424216) (lf 8855355988668131672116) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043081) (lf 990879888347234316) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783959) (lf 101166210285606) (lf 17114783959) (lf 17114783959))) (node (node (lf 10268893333) (lf 1144031962022789206) (lf 10268893333) (lf 10268893333)) (node (lf 1630279) (lf 1144037459110920276) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 96766553096206) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277077) (lf 108864805060676) (lf 3277077) (lf 3277077))) (node (node (lf 3825541157) (lf 138550545711156) (lf 3825541157) (lf 3825541157)) (node (lf 130306960629957) (lf 1022407284896333838) (lf 130306960629957) (lf 130306960629957)) (node (lf 893003) (lf 990895282047123476) (lf 893003) (lf 893003)) (lf 3490135))) (node (node (node (lf 598021) (lf 14362386518) (lf 598021) (lf 598021)) (node (lf 31339638579221) (lf 1035945568885194796) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544182333624451366932) (lf 1044959921408114758) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 811091) (lf 91270202834976) (lf 811091) (lf 811091))) (node (node (lf 11879456911) (lf 1135006071070359604) (lf 11879456911) (lf 11879456911)) (node (lf 8389107765) (lf 8486511179185817124916) (lf 8389107765) (lf 8389107765)) (node (lf 15034196172) (lf 7674638245168773726220) (lf 15034196172) (lf 15034196172)) (node (lf 136904835801273) (lf 990893084902883376) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812111373) (lf 1144039658738401380) (lf 1812111373) (lf 1812111373)) (node (lf 7047028807) (lf 9371972927815693402198) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777095) (lf 1044957168870948878) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522861) (lf 14765654096) (lf 3522861) (lf 3522861))) (node (node (lf 3154485291) (lf 126457662455886) (lf 3154485291) (lf 3154485291)) (node (lf 114912858300615) (lf 124809334915092) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859755) (lf 122060555845652) (lf 1859755) (lf 1859755)) (lf 3391845))) (node (node (node (lf 1646761) (lf 17046683653) (lf 1646761) (lf 1646761)) (node (lf 101716973625493) (lf 7527082325669036064814) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 5682263784414951669772) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389599349) (lf 1044956070567280672) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 1144026464464650316) (lf 10403111059) (lf 10403111059)) (node (lf 12819308705) (lf 927853679062138956) (lf 12819308705) (lf 12819308705)) (node (lf 53332287299617) (lf 107761535320076) (lf 53332287299617) (lf 53332287299617)) (node (lf 139104597278908) (lf 7231970454783723536440) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 11208532131) (lf 12080021548) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 9372081019704308629600) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 6125039689778361270292) (lf 62129454243913) (lf 62129454243913)) (lf 3227961)) (node (node (lf 90673421238059478307651596) (lf 131955757547606) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092566125265038) (lf 124809334964250) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177933) (lf 91269531746326) (lf 16175177933) (lf 16175177933)) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 105015105872015) (lf 138554572243056) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178595473) (lf 1022420480646676518) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911055) (lf 6936696432321592819738) (lf 16040911055) (lf 16040911055))) (node (node (lf 112709673787531) (lf 139647037456428) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825639465) (lf 8412724199592309817390) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769429) (lf 6789095450437302304780) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147479) (lf 114360215797796) (lf 8121147479) (lf 8121147479))) (node (node (lf 117657878806662) (lf 136347495596037) (lf 117657878806662) (lf 117657878806662)) (node (lf 1613893) (lf 9298194954321929224270) (lf 1613893) (lf 1613893)) (node (lf 827491) (lf 7674566188674247294990) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 14765490236) (lf 3383707) (lf 3383707))) (node (node (lf 127005338427555) (lf 136351119769646) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124497688531337228) (lf 1022405085738827788) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136904835899593) (lf 7674638249566820237332) (lf 136904835899593) (lf 136904835899593)) (lf 3457359))) (node (node (node (lf 1155205) (lf 12080021509) (lf 1155205) (lf 1155205)) (node (lf 16174686377) (lf 1144013269854748716) (lf 16174686377) (lf 16174686377)) (node (lf 5704933395) (lf 15235219512) (lf 5704933395) (lf 5704933395)) (node (lf 132507057660081) (lf 7969849208440028119066) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1140973581) (lf 918833288956182580) (lf 1140973581) (lf 1140973581)) (node (lf 12685041819) (lf 9371873829932193398836) (lf 12685041819) (lf 12685041819)) (node (lf 1117015867454570696) (lf 6789140486433576091660) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66527500640313) (lf 103365233573926) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805780629) (lf 1144037459580928096) (lf 10805780629) (lf 10805780629)) (node (lf 127007486189767) (lf 1080990361923141716) (lf 127007486189767) (lf 127007486189767)) (node (lf 134705543946405) (lf 103363622961166) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227927) (lf 127556503011396) (lf 3227927) (lf 3227927))) (node (node (lf 7046897705) (lf 117661435084876) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132676) (lf 15234875406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909355) (lf 7969849205141493235732) (lf 909355) (lf 909355)) (lf 3359067))) (node (node (node (lf 1253511) (lf 15301640197) (lf 1253511) (lf 1253511)) (node (lf 31339638464533) (lf 1026943867054456876) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486509076) (lf 15235416144) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023669) (lf 990893083829141536) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 112155823800325) (lf 14026940557) (lf 14026940557)) (node (lf 16980091061) (lf 8486529193584326639668) (lf 16980091061) (lf 16980091061)) (node (lf 138553499295948) (lf 7674674273965792755724) (lf 138553499295948) (lf 138553499295948)) (node (lf 9187586568371679461560) (lf 990896383437815856) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4093911061) (lf 1135033558861054054) (lf 4093911061) (lf 4093911061)) (node (lf 7047094345) (lf 9371981935014948159574) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 6124994653782087483412) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178801) (lf 122060556402776) (lf 3178801) (lf 3178801))) (node (node (lf 1400995) (lf 139651802185806) (lf 1400995) (lf 1400995)) (node (lf 114912858267791) (lf 1022420479572934678) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194661) (lf 127553281785876) (lf 7584194661) (lf 7584194661)) (lf 3359079))) (node (node (node (lf 5033385995) (lf 95666437472300) (lf 5033385995) (lf 5033385995)) (node (lf 6936804533563976614036) (lf 9371756733043346669614) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976631495) (lf 6493920523659648335884) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566565) (lf 6936723459416915230756) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 1008919575289135182) (lf 14161240211) (lf 14161240211)) (node (lf 12685025441) (lf 1080976068271833164) (lf 12685025441) (lf 12685025441)) (node (lf 123710025212121) (lf 122060555780108) (lf 123710025212121) (lf 123710025212121)) (node (lf 210015244697710) (lf 114361557975096) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12013854883) (lf 15033172012) (lf 12013854883) (lf 12013854883)) (node (lf 614467) (lf 9372026978707803340900) (lf 614467) (lf 614467)) (node (lf 62129454227497) (lf 7674566191972782178324) (lf 62129454227497) (lf 62129454227497)) (lf 3547567)) (node (node (lf 26941189349415) (lf 125359358771296) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434573) (lf 1022413883174158368) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 101165136543766) (lf 1957999) (lf 1957999)) (lf 3359091)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715618958) (lf 139654889193596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132506252353737) (lf 1044959919260631078) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040714415) (lf 87971265249306) (lf 16040714415) (lf 16040714415))) (node (node (lf 112159850864772) (lf 95663149137925) (lf 112159850864772) (lf 112159850864772)) (node (lf 11511308765289616048152) (lf 9371972905825460846638) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769369) (lf 990876589812301836) (lf 66526963769369) (lf 66526963769369)) (node (lf 1040503) (lf 14899511332) (lf 1040503) (lf 1040503))) (node (node (lf 3825410071) (lf 139646903238740) (lf 3825410071) (lf 3825410071)) (node (lf 97926681115941660810297348) (lf 9372081009808703979598) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892579) (lf 90169483231246) (lf 1892579) (lf 1892579)) (node (lf 3260681) (lf 114361960628286) (lf 3260681) (lf 3260681))) (node (node (lf 1035923583082487942) (lf 113261777895476) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 112713566560397) (lf 1022420478901846028) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063176) (lf 6936804515414115024916) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375445))) (node (node (node (lf 122887) (lf 13691314252) (lf 122887) (lf 122887)) (node (lf 434227) (lf 1144026463994478636) (lf 434227) (lf 434227)) (node (lf 14430134467) (lf 124809335242812) (lf 14430134467) (lf 14430134467)) (node (lf 8892402629997261095088) (lf 114359544709146) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214731789) (lf 1026919680013271092) (lf 2214731789) (lf 2214731789)) (node (lf 104466222563498) (lf 1035926877187506228) (lf 104466222563498) (lf 104466222563498)) (node (lf 9150593986187843141784) (lf 90169349013516) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 113643491687329514818043960) (lf 999907980068044838) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14563942553) (lf 1080989262411497479) (lf 14563942553) (lf 14563942553)) (node (lf 7896134315035445444742) (lf 1135043453861691476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003056068993060733092) (lf 7674728318260832927758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178785) (lf 118760544075846) (lf 3178785) (lf 3178785))) (node (node (lf 15637749927) (lf 131955086458956) (lf 15637749927) (lf 15637749927)) (node (lf 8707854107422429315212) (lf 1022413882368851988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958125) (lf 990899680093700116) (lf 1958125) (lf 1958125)) (lf 3490139))) (node (node (node (lf 1253509) (lf 16107044869) (lf 1253509) (lf 1253509)) (node (lf 93091568025198314593337364) (lf 1080989262411497516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419557713788998) (lf 1802339) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023651) (lf 990895282852429856) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252850316) (lf 1026932874152804428) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564847) (lf 8855473082258443518004) (lf 1564847) (lf 1564847)) (node (lf 140202699579599) (lf 990895281510252556) (lf 140202699579599) (lf 140202699579599)) (node (lf 208915598835820) (lf 108863462883376) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1279055281267048460) (lf 1135039056419192944) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 14564270279) (lf 9372062999808240975958) (lf 14564270279) (lf 14564270279)) (node (lf 9076843046387410583718) (lf 5903651739295679725588) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391797) (lf 15571058792) (lf 3391797) (lf 3391797))) (node (node (lf 26941055082509) (lf 15435874388) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439694991) (lf 15234940950) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389501029) (lf 6125039690877872898070) (lf 8389501029) (lf 8389501029)) (lf 3309929))) (node (node (node (lf 13624254603) (lf 8926167084) (lf 13624254603) (lf 13624254603)) (node (lf 9002857884217955877012) (lf 9150503890549486485550) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068439) (lf 7674512144379207122956) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564533) (lf 7674638258362913259556) (lf 7852564533) (lf 7852564533))) (node (node (lf 83418980840614172431630340) (lf 1144027563976278094) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 104466222612640) (lf 8412724216084984234060) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025179297) (lf 127552744914956) (lf 123710025179297) (lf 123710025179297)) (node (lf 1720444884563640382) (lf 14765457464) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 55528894341157) (lf 16643981356) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198019) (lf 9298240003512342544486) (lf 13893198019) (lf 13893198019)) (node (lf 108807751456828358694338600) (lf 87970862596116) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260741)) (node (node (lf 34637904994319) (lf 138553498501216) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192777) (lf 1022435873407041568) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584210991) (lf 990900779739562006) (lf 7584210991) (lf 7584210991)) (lf 3506547)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 62125695688749) (lf 1008901980485435436) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855378520966094717072) (lf 1044959919931719728) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510992464) (lf 7969786158045244817434) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 96216999387275) (lf 1035923580733145134) (lf 96216999387275) (lf 96216999387275)) (node (lf 136901614280873) (lf 9372062977818008420398) (lf 136901614280873) (lf 136901614280873)) (node (lf 103972048137830297449857048) (lf 6936696424625011425292) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17114800375) (lf 96768163708966) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972893717) (lf 1080981567239487574) (lf 5972893717) (lf 5972893717)) (node (lf 8412634141899923931268) (lf 1026943867054456916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 91268994875406) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 14765506622) (lf 3162383) (lf 3162383))) (node (node (lf 3288670247) (lf 125356405981236) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 124809334849548) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 999900282278576148) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490133))) (node (node (node (lf 1171591) (lf 688133) (lf 1171591) (lf 1171591)) (node (lf 1466531) (lf 123151745450028) (lf 1466531) (lf 1466531)) (node (lf 48933972369429) (lf 1044959920871243838) (lf 48933972369429) (lf 48933972369429)) (node (lf 974965) (lf 14899429402) (lf 974965) (lf 974965))) (node (node (lf 5436088337) (lf 1080962874132037639) (lf 5436088337) (lf 5436088337)) (node (lf 104465551409306) (lf 8855401024664405458996) (lf 104465551409306) (lf 104465551409306)) (node (lf 23220273178) (lf 91268860657676) (lf 23220273178) (lf 23220273178)) (node (lf 136905775325369) (lf 14899527718) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403070090) (lf 1117018059967332359) (lf 10403070090) (lf 10403070090)) (node (lf 8486466157489704943750) (lf 8855446079352376918102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 114358739402766) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227941) (lf 14899789894) (lf 3227941) (lf 3227941))) (node (node (lf 12416589993) (lf 13825114190) (lf 12416589993) (lf 12416589993)) (node (lf 43435743043599) (lf 1022425976996937748) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958115) (lf 999907978860085268) (lf 1958115) (lf 1958115)) (lf 3473761))) (node (node (node (lf 1384593) (lf 16644104312) (lf 1384593) (lf 1384593)) (node (lf 101716973740181) (lf 1144040757645852716) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110882003) (lf 15571116136) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 107762877497376) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 1117004865827602437) (lf 10134659219) (lf 10134659219)) (node (lf 12819341497) (lf 9150666023434607001652) (lf 12819341497) (lf 12819341497)) (node (lf 139653010940110) (lf 999903580276637708) (lf 139653010940110) (lf 139653010940110)) (node (lf 1711436585663037500) (lf 1044956071641022512) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 15100813457) (lf 1135043454465704056) (lf 15100813457) (lf 15100813457)) (node (lf 15638012101) (lf 9298194964217533874272) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755045) (lf 7674539170375017906196) (lf 66527500755045) (lf 66527500755045)) (lf 3408183)) (node (node (lf 33538124849165) (lf 17046683732) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297862) (lf 1022420479841370138) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389500973) (lf 6936714444521079078934) (lf 8389500973) (lf 8389500973)) (lf 3457387))) (node (node (node (lf 11476885643) (lf 126452763508780) (lf 11476885643) (lf 11476885643)) (node (lf 3825623063) (lf 1080959575597416494) (lf 3825623063) (lf 3825623063)) (node (lf 9076770979996205891734) (lf 81373255860236) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114357) (lf 7231952429390097743908) (lf 16712114357) (lf 16712114357))) (node (node (lf 810731505810817156) (lf 123154362794068) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1597507) (lf 9371972922318135263308) (lf 1597507) (lf 1597507)) (node (lf 123709890896033) (lf 8559955861018387841038) (lf 123709890896033) (lf 123709890896033)) (node (lf 140204243140798) (lf 104466221613116) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 125906229469349) (lf 112161863598126) (lf 125906229469349) (lf 125906229469349)) (node (lf 42336231399437) (lf 9372081023002843512934) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 90169885884436) (lf 136905372803303) (lf 136905372803303)) (lf 3260743)) (node (node (lf 97318524510375) (lf 136354743648356) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553901350691461164236816) (lf 1022408385884373028) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735119) (lf 114359276273686) (lf 8523735119) (lf 8523735119)) (lf 3408249))))) (node (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 105015240155279) (lf 138553901154406) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178595529) (lf 1044959919126413348) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194319) (lf 14899396630) (lf 16175194319) (lf 16175194319))) (node (node (lf 5167521805) (lf 139646432804869) (lf 5167521805) (lf 5167521805)) (node (lf 4228177943) (lf 9150548926545760272430) (lf 4228177943) (lf 4228177943)) (node (lf 66526426882133) (lf 5903651734897633214476) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 103365099356196) (lf 2023543) (lf 2023543))) (node (node (lf 83573018345606) (lf 126450682986503) (lf 83573018345606) (lf 83573018345606)) (node (lf 13624729795) (lf 963883575726997582) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714698912) (lf 7969687072256372719630) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3416479) (lf 114361826410556) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682362613892) (lf 125356003328046) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 100344827885064449117683724) (lf 1022398488668962828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803301) (lf 7305658332095684329492) (lf 136905372803301) (lf 136905372803301)) (lf 3490125))) (node (node (node (lf 172037) (lf 1105964) (lf 172037) (lf 172037)) (node (lf 11879702673) (lf 963869282075574316) (lf 11879702673) (lf 11879702673)) (node (lf 5839167571) (lf 1022435875017654328) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 999902481704517658) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 927837190414786694) (lf 1144009971319816197) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12819341491) (lf 9371864822732938641460) (lf 12819341491) (lf 12819341491)) (node (lf 136903762043033) (lf 999887087601975308) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577781975) (lf 7010609516003201613862) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780631) (lf 1144031961552699399) (lf 10805780631) (lf 10805780631)) (node (lf 56630687948871) (lf 1080989262411497556) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132933) (lf 8560117990604973473806) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326229) (lf 999913479639531588) (lf 3326229) (lf 3326229))) (node (node (lf 7046766629) (lf 139650057355316) (lf 7046766629) (lf 7046766629)) (node (lf 121509793800333) (lf 1022420479036063758) (lf 121509793800333) (lf 121509793800333)) (node (lf 892971) (lf 999902481301864468) (lf 892971) (lf 892971)) (lf 3178841))) (node (node (node (lf 79791760605869320014184452) (lf 14362402902) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 29140480991253) (lf 1080981565829988396) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308436063486623764) (lf 15235334214) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 811059) (lf 6936768493214165762080) (lf 811059) (lf 811059))) (node (node (lf 14026940559) (lf 1144013269854748677) (lf 14026940559) (lf 14026940559)) (node (lf 8389107757) (lf 8855446060660679245876) (lf 8389107757) (lf 8389107757)) (node (lf 16913268957) (lf 7969786150348663422988) (lf 16913268957) (lf 16913268957)) (node (lf 1121531563521933528) (lf 101166881374256) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 4093861909) (lf 1080990363332509798) (lf 4093861909) (lf 4093861909)) (node (lf 5436416069) (lf 8855473100950141190230) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777063) (lf 14899331086) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359023) (lf 1044957173300133968) (lf 3359023) (lf 3359023))) (node (node (lf 11745452195) (lf 131955220676686) (lf 11745452195) (lf 11745452195)) (node (lf 114912858300559) (lf 1044959918052671508) (lf 114912858300559) (lf 114912858300559)) (node (lf 1663147) (lf 1044956069761974292) (lf 1663147) (lf 1663147)) (lf 3424613))) (node (node (node (lf 7379454317793767374980) (lf 17046741118) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 134702591025317) (lf 8264952088618760306734) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 5903624713299868942348) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131109) (lf 14765260832) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013723795) (lf 113255335444485) (lf 12013723795) (lf 12013723795)) (node (lf 12819243169) (lf 9371873843126332932172) (lf 12819243169) (lf 12819243169)) (node (lf 193520556769360) (lf 999913475881435148) (lf 193520556769360) (lf 193520556769360)) (node (lf 139104060407996) (lf 990895284463042616) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 11476967587) (lf 13690830892) (lf 11476967587) (lf 11476967587)) (node (lf 5302231115) (lf 9298194966416557129828) (lf 5302231115) (lf 5302231115)) (node (lf 66527500754985) (lf 6789122476433113088020) (lf 66527500754985) (lf 66527500754985)) (lf 3277113)) (node (node (lf 90673421238057828838834188) (lf 136353804124246) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092016033906830) (lf 1044959918455324698) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484325) (lf 96767089967126) (lf 16980484325) (lf 16980484325)) (lf 3441009)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 7010555477762724118670) (lf 139654083887216) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579145) (lf 1022424878693253158) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911023) (lf 7674566195271317061658) (lf 16040911023) (lf 16040911023))) (node (node (lf 79174300680324) (lf 810743599364210734) (lf 79174300680324) (lf 79174300680324)) (node (lf 8120639541) (lf 8855446057362144362542) (lf 8120639541) (lf 8120639541)) (node (lf 66526426865737) (lf 6936669403027247153164) (lf 66526426865737) (lf 66526426865737)) (node (lf 991351) (lf 999917875538624548) (lf 991351) (lf 991351))) (node (node (lf 1253401) (lf 136348368306260) (lf 1253401) (lf 1253401)) (node (lf 55531042054213) (lf 9371981930616901648462) (lf 55531042054213) (lf 55531042054213)) (node (lf 843875) (lf 87970459942926) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 14899707964) (lf 3178761) (lf 3178761))) (node (node (lf 783718705347707014) (lf 138550143057966) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121510062301387) (lf 1022407284762116108) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835899561) (lf 7969786154746709934100) (lf 136904835899561) (lf 136904835899561)) (lf 3178833))) (node (node (node (lf 1220741) (lf 12080685108) (lf 1220741) (lf 1220741)) (node (lf 16174686353) (lf 927853678659469356) (lf 16174686353) (lf 16174686353)) (node (lf 712787) (lf 1022421581634715708) (lf 712787) (lf 712787)) (node (lf 132506789224625) (lf 104463939911706) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214731791) (lf 927840484519739397) (lf 2214731791) (lf 2214731791)) (node (lf 12684976283) (lf 963869282075836468) (lf 12684976283) (lf 12684976283)) (node (lf 1008925627905540248) (lf 6936714439023520940044) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164312) (lf 7231979452087373643814) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393365) (lf 1035953267547095140) (lf 12416393365) (lf 12416393365)) (node (lf 127008023060679) (lf 1144040757645852756) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229124) (lf 990896381156114446) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277079) (lf 8560226107782356140102) (lf 3277079) (lf 3277079))) (node (node (lf 11342766245) (lf 123158993305676) (lf 11342766245) (lf 11342766245)) (node (lf 8117504253868195217548) (lf 1022401787740766228) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811083) (lf 999903580813508628) (lf 811083) (lf 811083)) (lf 3391835))) (node (node (node (lf 1384583) (lf 15301927012) (lf 1384583) (lf 1384583)) (node (lf 33538661720085) (lf 1080987063388209196) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 124809469689944) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 101165807632416) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 112159112200268) (lf 11879587985) (lf 11879587985)) (node (lf 16980091061) (lf 8855464075059188760628) (lf 16980091061) (lf 16980091061)) (node (lf 123710025162959) (lf 990893082486964236) (lf 123710025162959) (lf 123710025162959)) (node (lf 1121531562716496056) (lf 104465416306736) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 4093911053) (lf 1144040758115811430) (lf 4093911053) (lf 4093911053)) (node (lf 7047159881) (lf 9298239994716249522262) (lf 7047159881) (lf 7047159881)) (node (lf 135805189808295) (lf 6789077440436839301140) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260721) (lf 14765719640) (lf 3260721) (lf 3260721))) (node (node (lf 1400971) (lf 14362001492) (lf 1400971) (lf 1400971)) (node (lf 131406606508239) (lf 1022425977131155478) (lf 131406606508239) (lf 131406606508239)) (node (lf 8389533805) (lf 6125012669280108625942) (lf 8389533805) (lf 8389533805)) (lf 3408231))) (node (node (node (lf 9597722763) (lf 98964972404780) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 918829987132964910) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631447) (lf 6789068428839538032652) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566549) (lf 7010510435711887654948) (lf 8389566549) (lf 8389566549))) (node (node (lf 1220629) (lf 1080977169327194190) (lf 1220629) (lf 1220629)) (node (lf 12416589985) (lf 1117004865827668044) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212113) (lf 1044956069225103372) (lf 123710025212113) (lf 123710025212113)) (node (lf 1720444884563640382) (lf 990910677626060856) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 8338730055520019054755) (lf 15301640236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893214411) (lf 9298276031209849946212) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738601) (lf 7969714097152671875092) (lf 66527500738601) (lf 66527500738601)) (lf 3178821)) (node (node (lf 26941189349391) (lf 126458870415456) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192783) (lf 1022418281220735008) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 7010609507207108591638) (lf 7584211047) (lf 7584211047)) (lf 3391859)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 8781505959233624260750) (lf 810743593928343596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353681) (lf 15235072038) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 7010510430214329516058) (lf 1974385) (lf 1974385))) (node (node (lf 9961448974183116652550) (lf 95666437783598) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12416622761) (lf 8855473078959908634670) (lf 12416622761) (lf 12416622761)) (node (lf 103971162662587912732344344) (lf 84671790792716) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798679) (lf 127554355527716) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 1026938369496236039) (lf 5972893719) (lf 5972893719)) (node (lf 125907840311491) (lf 1026938369496236116) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 7674593210272011567118) (lf 1859779) (lf 1859779)) (node (lf 3293449) (lf 990910678028714046) (lf 3293449) (lf 3293449))) (node (node (lf 1035923583015338118) (lf 12080283700) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 1022425976460066828) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052579048063144) (lf 7010591491709087449108) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391829))) (node (node (node (lf 188423) (lf 13825064965) (lf 188423) (lf 188423)) (node (lf 1482931) (lf 113255335444524) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 1044959920737026108) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919390896) (lf 122060555894810) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473613) (lf 1026919677798285319) (lf 3288473613) (lf 3288473613)) (node (lf 104466222563482) (lf 1080962874132299828) (lf 104466222563482) (lf 104466222563482)) (node (lf 1117015867454455960) (lf 6936723446222775697420) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 13872496542763149099064) (lf 7969930279830390702118) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14564139161) (lf 1080989263955099748) (lf 14564139161) (lf 14564139161)) (node (lf 8486430125394151096454) (lf 1144050653250650196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074083391570215076) (lf 999906878945787918) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244321) (lf 122060556255302) (lf 3244321) (lf 3244321))) (node (node (lf 11879653541) (lf 136353133035596) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898083468) (lf 1022418280415428628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941731) (lf 999906879348441108) (lf 1941731) (lf 1941731)) (lf 3318163))) (node (node (node (lf 1384581) (lf 16107217008) (lf 1384581) (lf 1384581)) (node (lf 93091568007182266614972436) (lf 1144039658134208556) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104419557713788950) (lf 1859804) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023635) (lf 999902482107170848) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 1035940073407561804) (lf 1543675923) (lf 1543675923)) (node (lf 2089151) (lf 9150620987438333214772) (lf 2089151) (lf 2089151)) (node (lf 1144037465621446862) (lf 999902480764993548) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1711436585663037500) (lf 990906279042613296) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1318945) (lf 1144046255204073477) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 9372081014206750490710) (lf 15638012103) (lf 15638012103)) (node (lf 9076870067985174806694) (lf 6125012668180596998164) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424565) (lf 15571075176) (lf 3424565) (lf 3424565))) (node (node (lf 33538393350157) (lf 16107044948) (lf 33538393350157) (lf 33538393350157)) (node (lf 131406606491847) (lf 1022405086678351898) (lf 131406606491847) (lf 131406606491847)) (node (lf 7315693645) (lf 6789122477532624715798) (lf 7315693645) (lf 7315693645)) (lf 3342697))) (node (node (node (lf 10403045515) (lf 5637505031) (lf 10403045515) (lf 10403045515)) (node (lf 9002857885867424645268) (lf 9371873826633658515502) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 7969660049559096819724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852433461) (lf 990888686051000356) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190675) (lf 1144027563506122759) (lf 99516071190675) (lf 99516071190675)) (node (lf 104466222547104) (lf 8855446073854818779212) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025113761) (lf 7674512145478718750734) (lf 123710025113761) (lf 123710025113761)) (node (lf 140204310257855) (lf 14899675192) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88253503491431971867082756) (lf 16912449580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893197963) (lf 9372026979807314968678) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487591464) (lf 6936714443421567451156) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3342661)) (node (node (lf 34637770711055) (lf 139653010145376) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192721) (lf 124809335013408) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735143) (lf 999907978994302998) (lf 8523735143) (lf 8523735143)) (lf 3539315)))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 62125695672337) (lf 1135002771930857516) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609906966672) (lf 15235153968) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992432) (lf 96767358402586) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113811198713999) (lf 1080959577006932014) (lf 113811198713999) (lf 113811198713999)) (node (lf 136901614280857) (lf 9372080992216517935150) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709622509769) (lf 7010483400919983849484) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130791) (lf 6936804525309719674918) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825475609) (lf 1080981567373705302) (lf 3825475609) (lf 3825475609)) (node (lf 1026930679425286276) (lf 1035951066443415636) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280644) (lf 7674638246268285353998) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244303) (lf 127556100358206) (lf 3244303) (lf 3244303))) (node (node (lf 3825541159) (lf 126455917625396) (lf 3825541159) (lf 3825541159)) (node (lf 130306960662733) (lf 1044959917515800588) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052578913616040) (lf 101165002326036) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3408215))) (node (node (node (lf 1237127) (lf 1089620) (lf 1237127) (lf 1237127)) (node (lf 1466515) (lf 131948912214060) (lf 1466515) (lf 1466515)) (node (lf 46734814781461) (lf 15235268670) (lf 46734814781461) (lf 46734814781461)) (node (lf 958547) (lf 127553684439066) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 1116991671687872517) (lf 5436219409) (lf 5436219409)) (node (lf 1548349) (lf 9298122882434240004148) (lf 1548349) (lf 1548349)) (node (lf 190221015138330) (lf 6789194529629104635916) (lf 190221015138330) (lf 190221015138330)) (node (lf 136905641238745) (lf 127554489745446) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214813717) (lf 1135032459349426276) (lf 2214813717) (lf 2214813717)) (node (lf 4899528773) (lf 8486529212276024311894) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 999917874062229518) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375405) (lf 127556637229126) (lf 3375405) (lf 3375405))) (node (node (lf 15637815465) (lf 117661569302606) (lf 15637815465) (lf 15637815465)) (node (lf 12322920481182758551622) (lf 1022431474555158548) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958091) (lf 108861583835156) (lf 1958091) (lf 1958091)) (lf 3490145))) (node (node (node (lf 1646737) (lf 16912449541) (lf 1646737) (lf 1646737)) (node (lf 103915996995749) (lf 1144046255204073516) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748167) (lf 7674485122781442850828) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 114359947362336) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 1117004866700378188) (lf 10403094675) (lf 10403094675)) (node (lf 12819341489) (lf 9372026952319524274228) (lf 12819341489) (lf 12819341489)) (node (lf 1144037465621446862) (lf 104463000387596) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 139104664395965) (lf 14765391920) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123156108083344) (lf 1144050653720461432) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564335817) (lf 9298240000213807661152) (lf 14564335817) (lf 14564335817)) (node (lf 57731273498697) (lf 7969687075554907602964) (lf 57731273498697) (lf 57731273498697)) (lf 3424567)) (node (node (lf 90671650296583557193433100) (lf 123159664394326) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8191291231262545068174) (lf 1022425977399590938) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315497005) (lf 90170020102166) (lf 7315497005) (lf 7315497005)) (lf 3506539))) (node (node (node (lf 13624369291) (lf 131950321729580) (lf 13624369291) (lf 13624369291)) (node (lf 4228325415) (lf 1116988373153251374) (lf 4228325415) (lf 4228325415)) (node (lf 9076798002144061472918) (lf 6124994649384040972300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549861) (lf 7969822192339821985828) (lf 16980549861) (lf 16980549861))) (node (node (lf 98966046916740) (lf 125351037140997) (lf 98966046916740) (lf 98966046916740)) (node (lf 4765294659) (lf 9371981929517390020684) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 81373390077966) (lf 123709622460577) (lf 123709622460577)) (node (lf 140203706269886) (lf 8560172059089269456956) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 810740302977712260) (lf 113261375242286) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535388872717) (lf 9298276037806919712880) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404873) (lf 6789149498030877360148) (lf 132506789404873) (lf 132506789404873)) (lf 3342663)) (node (node (lf 105015240155307) (lf 138553766936676) (lf 105015240155307) (lf 105015240155307)) (node (lf 123709085573325) (lf 1022413883442593828) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735087) (lf 990910675344359446) (lf 8523735087) (lf 8523735087)) (lf 3424633))))) (node (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 131403519221903) (lf 139653412798566) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353743) (lf 15235055652) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194287) (lf 6125039693076896153626) (lf 16175194287) (lf 16175194287))) (node (node (lf 5167751181) (lf 139646903238700) (lf 5167751181) (lf 5167751181)) (node (lf 11437512784544570687526) (lf 9298122879135705120814) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 53332287348809) (lf 6125012663782550487052) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523817079) (lf 104464611000356) (lf 8523817079) (lf 8523817079))) (node (node (lf 963853893275631750) (lf 131948912214021) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14161600707) (lf 1008919572671791182) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976446263456) (lf 999883789201260558) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3449251) (lf 118759872987196) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 126455514972206) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386380) (lf 1022399588180606988) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789388489) (lf 990883187419037716) (lf 132506789388489) (lf 132506789388489)) (lf 3408207))) (node (node (node (lf 303109) (lf 11677319173) (lf 303109) (lf 303109)) (node (lf 16174686383) (lf 1008905279020367916) (lf 16174686383) (lf 16174686383)) (node (lf 696403) (lf 120958627897400) (lf 696403) (lf 696403)) (node (lf 132507057856721) (lf 8560136011600552755226) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 927837190347636870) (lf 1144009971790233646) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12819341483) (lf 8265069185507607035956) (lf 12819341483) (lf 12819341483)) (node (lf 136904298930377) (lf 87970325725196) (lf 136904298930377) (lf 136904298930377)) (node (lf 1144050661371723990) (lf 7231970444888118886438) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12416393367) (lf 1026943869403299936) (lf 12416393367) (lf 12416393367)) (node (lf 98530627489893313900199942) (lf 1117018059967332436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132901) (lf 101164599672846) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162391) (lf 118760409858116) (lf 3162391) (lf 3162391))) (node (node (lf 3825606697) (lf 113263388508236) (lf 3825606697) (lf 3825606697)) (node (lf 130305886822541) (lf 936826794463068174) (lf 130305886822541) (lf 130305886822541)) (node (lf 909411) (lf 8560136008302017871892) (lf 909411) (lf 909411)) (lf 3211609))) (node (node (node (lf 1106053) (lf 15033171975) (lf 1106053) (lf 1106053)) (node (lf 33538930286629) (lf 1117010363385823276) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974708232082422267924) (lf 1022435876628267088) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 679987) (lf 7674638256163890004000) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 1144013270325116980) (lf 10805715085) (lf 10805715085)) (node (lf 1548469) (lf 9298167918430513791028) (lf 1548469) (lf 1548469)) (node (lf 138553499295948) (lf 96766418878476) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531563521933496) (lf 999902483180912688) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4093861901) (lf 1080990363466727526) (lf 4093861901) (lf 4093861901)) (node (lf 5973286981) (lf 9150621006130030886998) (lf 5973286981) (lf 5973286981)) (node (lf 135805324288167) (lf 127552879132686) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440943) (lf 14899871824) (lf 3440943) (lf 3440943))) (node (node (lf 1433771) (lf 136353267253326) (lf 1433771) (lf 1433771)) (node (lf 122609573945543) (lf 15234924564) (lf 122609573945543) (lf 122609573945543)) (node (lf 1071986468854513834) (lf 14765162516) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3457381))) (node (node (node (lf 1006739467) (lf 17046683655) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 8855247898978539700270) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 6051198665889813790732) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131093) (lf 14899478560) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161207443) (lf 113258623828046) (lf 14161207443) (lf 14161207443)) (node (lf 12685090993) (lf 963882476215369804) (lf 12685090993) (lf 12685090993)) (node (lf 193520556769312) (lf 114358605185036) (lf 193520556769312) (lf 193520556769312)) (node (lf 1139544861982818492) (lf 103366441533496) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12013838499) (lf 688172) (lf 12013838499) (lf 12013838499)) (node (lf 630859) (lf 9371981942711529554020) (lf 630859) (lf 630859)) (node (lf 66528037642341) (lf 6936696429023057936404) (lf 66528037642341) (lf 66528037642341)) (lf 3309881)) (node (node (lf 90673421238059478307602444) (lf 138552827412566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 15234973722) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 6936804516513626652694) (lf 15906676941) (lf 15906676941)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715651750) (lf 138555109113976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353741) (lf 1022425978204897318) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718415) (lf 7969714100451206758426) (lf 17114718415) (lf 17114718415))) (node (node (lf 918813498284261508) (lf 918829990421299246) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8120639529) (lf 9298167915131978907694) (lf 8120639529) (lf 8120639529)) (node (lf 66526426865689) (lf 7674539165976971395084) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800679) (lf 118758262374436) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910037) (lf 136347495596039) (lf 1677910037) (lf 1677910037)) (node (lf 55531042086981) (lf 9372026966613175435342) (lf 55531042086981) (lf 55531042086981)) (node (lf 811075) (lf 7674584203072756809742) (lf 811075) (lf 811075)) (node (lf 3211529) (lf 127555966140476) (lf 3211529) (lf 3211529))) (node (node (lf 8486285992611741450374) (lf 139649654702126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082829) (lf 1022408384273760268) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803273) (lf 990888684977258516) (lf 136905372803273) (lf 136905372803273)) (lf 3244369))) (node (node (node (lf 1351813) (lf 12080701492) (lf 1351813) (lf 1351813)) (node (lf 1080961229026295952) (lf 1008918473160097836) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5839151171) (lf 1022425979681292348) (lf 5839151171) (lf 5839151171)) (node (lf 1085498367919587536) (lf 990899680496353306) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3288473615) (lf 98964972666932) (lf 3288473615) (lf 3288473615)) (node (lf 12819259547) (lf 1008905279020630068) (lf 12819259547) (lf 12819259547)) (node (lf 1117015867454570648) (lf 7674584201973245181964) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496543863466164280) (lf 990896382766727206) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563877013) (lf 1035953267681312868) (lf 14563877013) (lf 14563877013)) (node (lf 118211393151171) (lf 1117024657037197396) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 8560145012202737745934) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375389) (lf 114362497499206) (lf 3375389) (lf 3375389))) (node (node (lf 11879653543) (lf 125358016593996) (lf 11879653543) (lf 11879653543)) (node (lf 8707800064226900869260) (lf 1022405086275698708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 614443) (lf 104463537258516) (lf 614443) (lf 614443)) (lf 3440987))) (node (node (node (lf 1646727) (lf 15435874309) (lf 1646727) (lf 1646727)) (node (lf 64324987297813) (lf 1135030259721961516) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587207) (lf 1044959922616074328) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007251) (lf 7010609512704666730528) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 963882479369502796) (lf 14027071633) (lf 14027071633)) (node (lf 1564735) (lf 9150611980239078457396) (lf 1564735) (lf 1564735)) (node (lf 140202833862871) (lf 101164465455116) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121530463204868280) (lf 7674728336952530599984) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 4093812749) (lf 1144040757645852679) (lf 4093812749) (lf 4093812749)) (node (lf 13490512069) (lf 9372026971011221946454) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394310) (lf 7010438369321756573716) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 14899937368) (lf 3309873) (lf 3309873))) (node (node (lf 26941055131685) (lf 15033172052) (lf 26941055131685) (lf 26941055131685)) (node (lf 122609573945487) (lf 124809469149206) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584194637) (lf 7010456384819777716246) (lf 7584194637) (lf 7584194637)) (lf 3424615))) (node (node (node (lf 10403029131) (lf 112155286667269) (lf 10403029131) (lf 10403029131)) (node (lf 9002857885867424759956) (lf 8265060175009817395246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 6936642381429482881036) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566517) (lf 91270471270436) (lf 8389566517) (lf 8389566517))) (node (node (lf 3556974613) (lf 1135020364721520718) (lf 3556974613) (lf 3556974613)) (node (lf 855787295642878112) (lf 1144026463994544204) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123710025212065) (lf 14765096972) (lf 123710025212065) (lf 123710025212065)) (node (lf 210015244697662) (lf 118759604551736) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1351717) (lf 15435874348) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 9372063007504822370404) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642313) (lf 990879888884105236) (lf 66528037642313) (lf 66528037642313)) (lf 3195205)) (node (node (lf 34637904994343) (lf 131956428636256) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 1022420480244023328) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523751535) (lf 103364159832086) (lf 8523751535) (lf 8523751535)) (lf 3424627)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 927837185984806956) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966728) (lf 1022420481317765168) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129722695761) (lf 91269800181786) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9961593089371192508422) (lf 1008901983103090734) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12416622745) (lf 9371981913024715604014) (lf 12416622745) (lf 12416622745)) (node (lf 103972048106303450790821912) (lf 6125039685380314759180) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 974951) (lf 7010555472807673069606) (lf 974951) (lf 974951))) (node (node (lf 2214797333) (lf 1026938371845161046) (lf 2214797333) (lf 2214797333)) (node (lf 125907840344261) (lf 1080981565829988436) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859747) (lf 990883187016384526) (lf 1859747) (lf 1859747)) (node (lf 3326217) (lf 118760007204926) (lf 3326217) (lf 3326217))) (node (node (lf 1384489) (lf 117659824472116) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 1022431474018287628) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855486620552901755048) (lf 7231952420594004721684) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424597))) (node (node (node (lf 319495) (lf 13825515598) (lf 319495) (lf 319495)) (node (lf 12148170915) (lf 1144027563506122796) (lf 12148170915) (lf 12148170915)) (node (lf 117661905731730) (lf 12617277500) (lf 117661905731730) (lf 117661905731730)) (node (lf 1085498367650955440) (lf 1044956070164627482) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5435957261) (lf 1035926879268028468) (lf 5435957261) (lf 5435957261)) (node (lf 104466222497946) (lf 1116991671688134708) (lf 104466222497946) (lf 104466222497946)) (node (lf 23220338762) (lf 7010510422517748121612) (lf 23220338762) (lf 23220338762)) (node (lf 136905775456473) (lf 122060555993126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7969822190145161576596) (lf 1117018059967332357) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8486466154191170060422) (lf 1144052852273938516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 107761669537806) (lf 1892455) (lf 1892455)) (node (lf 3277089) (lf 14765572166) (lf 3277089) (lf 3277089))) (node (node (lf 12416524453) (lf 138552156323916) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 846758100450377748) (lf 1695823) (lf 1695823)) (node (lf 1941707) (lf 8560172037099036901396) (lf 1941707) (lf 1941707)) (lf 3375457))) (node (node (node (lf 1646725) (lf 16107044871) (lf 1646725) (lf 1646725)) (node (lf 93091568025196665124454420) (lf 1117019159478976556) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511405016791359471638) (lf 127558584352872) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023603) (lf 103364830920736) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 1080976068271767557) (lf 1812127763) (lf 1812127763)) (node (lf 17114325167) (lf 9298194940028278063156) (lf 17114325167) (lf 17114325167)) (node (lf 123160269340878) (lf 103363488743436) (lf 123160269340878) (lf 123160269340878)) (node (lf 208915598835772) (lf 114361021104176) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 1297089471455625232) (lf 1144046255673950320) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027399365) (lf 8855464099248444571744) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 6789095454835348815892) (lf 1908841) (lf 1908841)) (lf 3473717)) (node (node (lf 59927477755949) (lf 16643981396) (lf 59927477755949) (lf 59927477755949)) (node (lf 122609439662223) (lf 1022407285701640218) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693613) (lf 7010483406417541988374) (lf 7315693613) (lf 7315693613)) (lf 3359083))) (node (node (node (lf 11476787339) (lf 123154362794028) (lf 11476787339) (lf 11476787339)) (node (lf 4228325427) (lf 963865983540953134) (lf 4228325427) (lf 4228325427)) (node (lf 8191327264458147414166) (lf 990873291277369356) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980582645) (lf 96768029491236) (lf 16980582645) (lf 16980582645))) (node (node (lf 810731505810817156) (lf 117656670355540) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 104465954111648) (lf 9298167931624653324364) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709890961617) (lf 7969660050658608447502) (lf 123709890961617) (lf 123709890961617)) (node (lf 140204243271902) (lf 990896384243122236) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 88255274414891845003001860) (lf 17046683692) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 927853687049044106) (lf 9298276032309361573990) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132506789404901) (lf 7231862348601457147924) (lf 132506789404901) (lf 132506789404901)) (lf 3162439)) (node (node (lf 91277957943850287122169894) (lf 126459138850916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 1044959918857977888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449927759) (lf 108861718052886) (lf 7449927759) (lf 7449927759)) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (node (lf 11216124826914795094032) (lf 1144009971319816236) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8855446076609906933904) (lf 846777891659677752) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510795824) (lf 990893083426488346) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 783705509597364358) (lf 1116988374025961518) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16711622825) (lf 918833285667848244) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930391) (lf 7674566187574735667212) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 7010591501604692099110) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972959257) (lf 1117010363385823237) (lf 5972959257) (lf 5972959257)) (node (lf 1026932878448541828) (lf 1080987063388209236) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280612) (lf 990888684574605326) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260687) (lf 990900782826569796) (lf 3260687) (lf 3260687))) (node (node (lf 7046766631) (lf 131953475846196) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301325) (lf 15234859020) (lf 121510062301325) (lf 121510062301325)) (node (lf 909421) (lf 7010609506107596963860) (lf 909421) (lf 909421)) (lf 3424599))) (node (node (node (lf 1368199) (lf 1106004) (lf 1368199) (lf 1368199)) (node (lf 1482805) (lf 136347495596076) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 15235317828) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 90170691190816) (lf 974947) (lf 974947))) (node (node (lf 9731956877) (lf 1116991672560844852) (lf 9731956877) (lf 9731956877)) (node (lf 4094074925) (lf 9371909858729212428340) (lf 4094074925) (lf 4094074925)) (node (lf 139103322218701) (lf 6936768482219049484300) (lf 139103322218701) (lf 139103322218701)) (node (lf 136905641238713) (lf 6936804530807277813808) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2214813709) (lf 1144039658134208517) (lf 2214813709) (lf 2214813709)) (node (lf 5436416071) (lf 8855464093750886432854) (lf 5436416071) (lf 5436416071)) (node (lf 108203214755541699262988326) (lf 118756785979406) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440941) (lf 999917878491414608) (lf 3440941) (lf 3440941))) (node (node (lf 15637881001) (lf 123159127523406) (lf 15637881001) (lf 15637881001)) (node (lf 100949364581849158054887438) (lf 1022435872601735188) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1958059) (lf 999913476418306068) (lf 1958059) (lf 1958059)) (lf 3514795))) (node (node (node (lf 1384601) (lf 16912523388) (lf 1384601) (lf 1384601)) (node (lf 103916265447589) (lf 1144050653250650156) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 7969633027961332547596) (lf 119311441748119) (lf 119311441748119)) (node (lf 1108019663920054450) (lf 118757993938976) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013707411) (lf 1135019265209892940) (lf 12013707411) (lf 12013707411)) (node (lf 12819341473) (lf 9372062981116543303732) (lf 12819341473) (lf 12819341473)) (node (lf 139652943757518) (lf 990899679556829196) (lf 139652943757518) (lf 139652943757518)) (node (lf 139104597410012) (lf 14899609648) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 2617548835) (lf 1144052852743716988) (lf 2617548835) (lf 2617548835)) (node (lf 15638077641) (lf 9372026976508780085344) (lf 15638077641) (lf 15638077641)) (node (lf 57731273498665) (lf 990876590349172756) (lf 57731273498665) (lf 57731273498665)) (lf 3473719)) (node (node (lf 90673421238059478307651620) (lf 125358687682646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781587041621250719886) (lf 1022431474957811738) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177957) (lf 6936723451720333836310) (lf 16175177957) (lf 16175177957)) (lf 3285391))) (node (node (node (lf 1155085) (lf 136347495268357) (lf 1155085) (lf 1155085)) (node (lf 4228325399) (lf 1144009971320127534) (lf 4228325399) (lf 4228325399)) (node (lf 9076798001593970114710) (lf 6936651388628737638412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 990893084097576996) (lf 16980549813) (lf 16980549813))) (node (node (lf 98966248267908) (lf 125353251864660) (lf 98966248267908) (lf 98966248267908)) (node (lf 13356277955) (lf 9372026965513663807564) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764496) (lf 7305586271203111387150) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148553160883421374) (lf 107764756545596) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1026913085091496068) (lf 11677630510) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551661581) (lf 9372081028500401651824) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404841) (lf 6936723450620822208532) (lf 132506789404841) (lf 132506789404841)) (lf 3375437)) (node (node (lf 97318524510351) (lf 139653278580836) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178595533) (lf 1022418281489170468) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449731119) (lf 118757322850326) (lf 7449731119) (lf 7449731119)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p28351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac018840f076942ce1b48f58a163050c5ea4e078c0a18c26b1c605080e0f8a64bce07192e050c6b150af8af61a7484750ad842e07da855cd732153329c0a18e12a14f05cc74250a58c0a101c31a50a38af6428630086309c1710b425c478b8fd21e2a64dcc8d1936050c7054c8d827a0524646509f88ba197a845c02d005e422a84ec4fd02b9426e12887c78f8e1fa43ab50998f8a1ffc39f50978b7e18d284ac4cd0a0d424e0cc8c12a1231814203862e9b63180c37c4d83805a00c46c18db10a7236da847c6010aa11eae3d588170f6e1392846c69f093e1b123e7c607044e18c2296c5110a591e263e787ff0f1114b633c85850a59422e14c8270a1131fa43e347118fee1c44022506ba0d60112843c6d5210b1f143ff880ca0db41bc83686c8a1071e94393c8030e4d42062548064a0ff414c3d8506d826241b23f6c80b0fda1922838d0710e5541f606a8100a0f707a410f50798252041283bc41500c941d63ff875ca0e719cc3f7c7ff0fde19223a9c80b0ea51c6e401871aa0e31fdc39a47a18d2a114c3d0853a8e33201438c506f826641b60668064a067033c03247138bea1a3c819449b8936011438987a8a0d71c443fb878ea0d30b9c318473b8fee1cea4a1c94112860192833c0c500c9419609a8064a0c708b41158064a0c3181c108505f9eb219b482ec5a30da53ffe11e823b1ffd416e35086090df1416681886f88f3f1ffc3cf50578a363a4a82ac0d100c9414e3f487d0a0a30cc42a7504f8f72139a826c2c91f093e061648f80a097202c3dc4fc18a1a3f02824c68f0bea1baa823c0c301413fd63de8ff4a08b01d409d4f859f0a0aca821c5e10dc14106043830f071140fe1ff83dea07b0d6c032503b86d240e621684b69f031b8c37286511f0140de38980448ec71fdc3b147678f6a1d9a81ac5e30c5d40262f79008a0671c2c37550318cae0aca817c5ef0dd540b609882a28fb7181c31a45b18fb616c2815c6030ded40a6303820ea04f1a8c37b48158cda2ada382c70510111eb61f5861e8e17205440c870b0e0a201c3d68fc99f92168c36c502586ce3d627eec3670bb23f72811c1c705a60ada810c1c70b8d40263de8ff50f561bac385863b2011407e40b87aa9feb12ec25c85a91fe9407602e806102b9406e30186fc8f7b205440c870b0e0a201c3d6901a8e131c243de4fbd808a3ef4149501b897612e42d1863d0da54066071810a9fd317bc7f44fd7898e3d42257c5db1fad12ae2558061095d405e351847d85aa1bea23bc47d0caa11da80ac5fd0d260b44376437586ea0dcc010501385460be2808c68f0bea1bb2807c50d0a813be6289860b06621a942aa4cdb99b6053c77c500d836606b4297500b8a26145c0c747d78e161f5c2d847b38e121eca804c8070da5401e80286d31eef201c38587ab102a3dda802c3690bf618ec31e86eb2007107425b500190161eb27ffc37106de00827fec6eb083b10743d64ffb803a04ea7afc3691ebd3fe62ac853c9fef3f3c40d4ff58c821baa7f9c5150a2e00827f8c6910dd53fbe40787838fd21e0a7f6c4bf0bd21b927f5c5d107d60d9404383869fd31a4c3754fe78e1620543764fe58c3a3f8e404880b0fc53f862ca87e08e8b17447e6861d0e8a205c3f04fdf8cd61b4a7eec8190e0a1eb440a870b100e1b4c31e84b69fb717bc3764fd990361bb27ebc6d91fab201c38588150dd53f4e0e382109fa3086c30f4fc39f8620523a3c7471f9f1ffc3e74fcd8386086c0fb47d98fb216c27e0c3250a811e863e887e90f411bce3798fc103ed3f2e2d887b10fd21f6a7e4c4b70c7a1b5a7e3c5bb0b6619f42974fc58f563f0e40b88068e931fa43a44fc18e921fa440e4fbf831a18340c84fbd8eca1c4e3ef87129f770bfc19a4275805e06b40b1818084d709ac32882749f73038406f865e9f6f08d41594fb58cae197423a4fb388b6118c32f4fa58a920d547d24fb182c605fc0be868104dd3ebe0b1817e87a30f4418283329f5b0cec7d68339066e0f1c17f83aa9f5b0d3c1a883aa86770f4419d4fab8c163ea61b685c69f4b00fc7d240f781ba03da7d3c0dd025a03da7d2c191003e0cda235c46f08d6197a7d1c351078e107a7d0c04106aa01927cfce690c3239727cec0dd04c603da046c02b01191ce640287389f3300fc7cc4f9b835a00fc0b18190840308047cb4f99832200240324f97807e06bc0c9477790061dda7cac69b1f213e4e40386da9f23184416b86f88e0f05cc15f87069f1f179433e86e09f1b0a7c15080649f170d7c0324f6781b603f2383c30f0ce2021c28585230f8a1c1c39f87811ece16bc1c44f8980b212b23eec7850b621c243ee441d8e0a206220bc41700ba10727c3c365070d3e1632886e09ecf17747b34f658a1619cc2eb8f649f07109c07884449f0316e41594f7f8bd2130a7bec23504e53dee288852c9ef31cac3fb871c9eef17ec1b486eb0c8212da7bac2bf02e63dce0788d749ee30a641374f6f86b21b127b6c31500413dae33785db05821b527b4c6930ddd3d9e04381e49ecb05cc2914f638f561eb43858705100e20643698f618b3e1baa3c6c71b10061e327aec6ef10321c143d683670bba3d747afc643096d3d762fe81c30dda3d6e2d888190fb3202c3ec4f59884e12da7abc2ff069e19e418e4595902e205219dc3050675164e2c980630b29) (ReplayFast.packedGroup 6 0x443e2f486dea21b01d4050510b89f21b32884c3fd06da0f6a883c69b0ded4416112822300c9440e16b91018c221bf287fc79b0f9143f626186dea1f7176436950f985923e3a87bc6630bb2439c87acfc50da543ce06280a4a1e317a437050ef8c1e409a876c48b09c943ae067815ca1d31c2427250e7885a43961b384b6a1c7183c26886f6a1c306d40c250df8cee1b1a86ec1bd0b2d436e1b484b6a1b3110486bc7970f5d43560718104a0fb199c24586ac9f9b11dc23a843502093ec633c85969f5b0c3c28e4f9d836a05f274bc1bd0b35323634d88178c1e1bda405c0c3014920160e185b087bb16f41ee48039dea1aac7a747ff85fe0cda3fec1c30fef0d9c2d847018e021c0a3fac4850d591f4633987d080f300ec03c47a18a1a1e823a2c21b0e891fce0178fb08fe301047d643c58a1a0f122a0c6550a811fa60a58c8c8fcf00d483e47df8d3e3a5a3e5c5f31f991f0e0968f9c8a7f143429f451d8a16147229dc50d0a7505de013817682eb009c0ba431180520c42189c029062502260118088820300d408040f3804a03ca04ac033012902660198098812f00cc04b432980720ca2193c039064d14f6286853c8f2b202c3ca47bf90161f0a38ac8170e291dee40b87ca8ee71f7c3b9474d8fbe1d3238fc7df0e3d1dc63ef877a80071fdc001476b8fee1dc2395c7f70e551d663b587588e871dac3a147a38f7e1e8a3cdc7bf0f351e163df87848e631efc39845b18fd216c23eac7e90fcd1f163ff87fc8eab1ffc3aa47978ffe1e5a3bac7ff0f891da63b487748fa71da43ea47918ed21e423bec7690ef91ed63da87d28e9f1ed43a7476f900a1dba380c8030e0119263fa86488fd71fcc32447178fe2192238ac7eb0c91011638b80448e1f1c54022470d8e1e0112381c70d0089000e38180029ff317b42868ff88a3f142c28f45218a161482291c50b0a451c1e2ee8706860b01041825079807a41e2823c03b208d423e289908e9b770ffc6dd4e6f8bc639ba85ac5e321693efe01f8fbea1a70324046500d8a2240327ddc0411f75406601e9018a1a317ec7f8433b80820cea1e8c04107a13ebe0d68fae9f4f00b47d34fa583663e9207bc02d01ed433e037808c831b00fc0c6418f807e063a0c8c03f0321065601f8194866f010419b433580820cd2199c04106650ce60208338832700fc0c9417f805e05fa048c02b012105b628b816c8613145418440fd805a03f207cc02d01f1028e01d80a2814f00ec05345558a2615527b3c02d1ecd041e01e8106821700f40854109807a0422052c03b0149027e01d809e814300ec050408f8056023a049c02b012503ee01680fa820b00f408240ff805a03fa297c5110a5d14ce28885328aa7144c2a945518a2615422a7c5130a9d05f6017817c830b00bc0c24181805e06020c1c02f03050c6e018831a863300c418c431f80620c7a18ec03106390c8601883208a63144429845358a2214d21e1c03b078514b62ef852ca01700fc8054f5780623d5a866c6630da5432e0ea81d119651c06380800280f3027c03b80790b8d202640588090da9432635690c78ff6431640588090da5430e19b8515060e197a860c5c3039a072c32f90bf886610d401050bb9cae3c142718f069e033c0429c8ea8878b17d429e43c3818a0f1485d430587860c1419a50bd8c9a194c36250bb80f20282845c6790b0a1b12840c5d702e6077a828c69f0c0a144c2bd9050a097010423b4d319a6207c47584fe79c3a04fc66346cf8d3e11e432786c88d9b1b3432586ce9f3314247c9c4a721013ab609e814919253a7e09481270d913a5e252847a9b7718141b683e09a0f129423b4cf99b7e33e41dc8dba99bf0c3c66f4c619a0e33e40a18c609c5f0034007813a99bf36cc717814319bd39be30283ff0c69208e302840b0c69011e02b805500a2014c02387cf0af6208a736c29904d532a634785f5095d21ee2ca87c09047089c30381c705a63e641074047808e217a36dc50d0bf21a5c36d475da096202236dc1890a791506327845f0d91011e023867b046a422a023c04700aa00240c690af005e00ac018852d0eba39ac2a086db0582223446388b705a2062473681db196d1b6e016802f10d6221c436887b05a20624736824d1b011506023805500120634015802f0062150443286930db6223445988b70bfa070c168850b03123ab47368cb70a36074c29e874703ed1b6e023805500120634016802b005e1b6c44c892d05a206247368ea5196e36040e9824b1d2e0b9c74f46db8bb605cc119866f008e0154004818d005e208c36d825104fa39ba36dc7590ed6204c36d4541805e21ac443886d10f221ec2fe82d10d2619bc2e981890a8239b2411c02f1d0d1d76023805500120634857802f00560b3c16a88650d261d7441182c1111a22dc2fe81c303123e4c65481d50de53e4e0e185fd03a21bca3aec0310a5a0b5443282cf0eba226445988791ed617f46c1c6931fce201a3aec0550012011c0c690af05aa219434982cf1b06226c2fe875c9b071a4c16785f50eb91f4628587c10ea2147c128855705121b1a3aecfe70cd6174c7c945418daa08cc285880f101a1fa43ff87d10eba150429e82870646155c28d824b1b0542e633585d30da942be28990ae9cd71a6c6d84ddb9cf2376c1408e6a8e831fa43a050b79d0a36a41258ee6a16b)) (q (ReplayFast.packedGroup 6 0x1b62961c2351efa09b409680f8a5831efc3f15255a4aa206a95fc5670a3e4aec35752bd8ace147295dc7bf0ff54ae63ea861ca56f173436952b59fc21baa959c5cd22a14ac67f0861aa55f19b4369509d819e4272922c6bd0d6e197a081c01b002a040c92252ad81ce039432f52ab80da02fc04652a98036464a953c43f01aa03ca1dac5b30b7a0eba1d6c3b50b6e0eb2952c3a9072a171a951c23b03960ae2950c12b01f14a7e09381b105453ea618e83190bce3ea21ccc52507320c6a94ec5b90b8a0ec294dc6270c42171a937c35b0bc649ba94cc5df0b314a5e340853487c710fc17e831087bb0f741f152958c121bfa949c4e31e9d4a4602f84b2a51f0344210528d80b212ca945c39f08414a26065841ea50f0d5419c52858b6616f41d852838ed21c92940c133096549fe30c8f54a4fb038c83c527ba47203e425a867b1f713f962e68fe4a4f30a54177438f871e0e842e352778346009c01a8113206d49d60098064a4e700640475271a0a61c5a937c525063549b6074865ea4d7059c0c05269835a0632933c5290b39499606e80f8a4c71b0c151526180de023a92fc07b0275497635186f88133019c04c525b80da02fc0504fe59fca1b4a92cc1b702fd495e088924901ae1c743958100a07b00c481e52558f8a1aba55bc6710ce6199455b52538d16122422952518b3e1bb2927c6b10e2a1fe2926d0850a39492e05780ad1c8d492603480969a1302ec0588d089aef009401480271aed31261a48c48a48f491c56f86751669491e33386691571491685f8478a2c319bc8b047ff869e1ffa921c7c5103549060af8174a47f0064046523d806200ac1d7523b858a176c36c5239825e03fa91bc133095a01740ae5235847a0ae2919cfc30dad48c624180f1084a1112917c0c7012548b60928108a4570304052522980de04ea913c0bf012548962fe86eca4471d5412952218cfe0b2c11a86e1243f16e415c521d81e2094a90dc2332369486616c81c71f22195c15d52178cc61b5a90ac2c5242719b488b5211856a0adc32b85bf0df1479e2ea91e6a41f071c15d520d860e10da905c3670711481e81b92068e5f407c397520981d610dc00c813aa40f1ea424b52058cee1b12901c5bf057545c62409170a3bb1a1c8ee51fb8cea47ea379c5fd0de547ee8fd8ab4a403182c35283310a9d47fe1b0859ca3fb05cc339851ea3f719c456651f984661fba378c5fd0de147de33686d6a3eb19e429a519f85aa0b248ce919f0dc147ce33b86c8a3e31a243f751ef819a05728f6c67f059a1b828f5c17304a1294e2e985db14a547a621384b8a3cf0c3c29151e5846a43047db51e38556197a8f0c41d0975477e33191dd8da63f0c3774fd5884e3f528edc49f238d466e37d86fd0cae466a8ecc3fd23af0db48c2c60b230947562f386811ef545b633c916ca3a716b425b51d18d361bea8c8c6112321473e2ed86d2a39b0b5416386fd0b7e3eda8e5c5290b2d2a562fe8a94a3931a748de51af85a646ba8e3c69f237945463379150a38b1a6c8de4455890a11528e1c485088147062ed82c503bd46fe2ec9118a37b19ec14c86c8a37716fc8c151b99fee1b6a8dbc69322e546d628686970fdd46ce11a82b4900b17fc40251b18aae15428d7c1c7230546b6161866f0dad46ae085901901ca0ad28d4c715100d3dc633d8f70962f10b42138b168eb304a408446498eb219228d3c36d09ad46960d88192a347016c02f815ca343155c297519f8b6616e482c519d8c96194437c919b8b7e0aca8ccc13102ba016c1514f3588a23cd28cbc0590841465611a826ea3270494082519185ae1bfa8a5c425229543ee33690fb1f8a40928c7c6130b8d463611a865e84871e5c3e287ef088a090c358518b869606ac1fcd06b07f13f563438fd4a18b431440c4fdf8ba63f7a8c4c071011945ce2139172a30f04c4032516d8d3a45b28c2c33107b5460e1638fb6a303197c1818318a2ff1a8430486f6a2fb0b4c891517b885a1a447eac6631ec73d8c25b85a30b523f5436951798cea1fba8b9c66d20be3d8c25b881922e545de14c86c6a2eb165425b91738b521baa8b8c5570d8945be2ab83230a9d45b62bc915ea2d71ecc25c515f8a9e154c2d9860d201a457c0c651698aae120435651679f861b528b2c60d0a9d458e0b3817ca2c303c416184490daa1e6c408515f82c614ba8aec2ff066543a68748810a2b71994216848521b1443e25f910ea2b31824350835306c2153a8abc7ef0f5e12da8a9c66b22a507262e990068137072404d8210a2ab06cc0c651538ba643d28a8c2c30da9453e33690faa29b0c443b48044a297121422951498bca19f436f514780f20f7a8a2c77b0ff10c5e2f383171ef5450e3f68818a2830a24136513f8f661faa889c5e52225436618790d8a27b01d404f513b8cee437c1b086c8a2731c143fd513781c644d60938104a26710242835131803a0cd2897c15b1f1944b60df8596a25719942ad86aea09f120c82f904ea253084410981c50321449e229879f0f5d449609680faa247071c15947d182e61f42890c075014d447e7dc80faa23b39a472f86ab1c991d3e387874f043d3eb62ea8faca1b34364812511b90324004812480390063d5288ccfc50da9445e2ed86d4a0bf4004382905ea22b1c9c38151138cfa3dea888c69f00be12943668fb10d91) (ReplayFast.packedGroup 6 0x16e437353c38c220b5c0e3821105d641629e0c235058e3dc29dfc2d523394ef640790890a454186060910c9e7f089c8304f31818e433a69ecd3d1e7e0ee479853bb8caa193c36253b9864a15643d053b7a06e1ea424c430186324e3418083daa6e70ccc9b98336a4db03ac93653b58bce14ba9d9c35300c94dae034936aa7631aec3608fb8a75f0f5c92d53ad89de0b5426c534f81964d3a9d5c24b05254ea627c93a7826612d29d2c23f01e54d9e0999366a74715140c786070b354e862948598a73f00540465263826a498a9cec1911f7e153a9cdc549032141c68388156a7330d6c18e539786aa0cda9cac3a5011d4e4e09a86c327230d84258538f818e02329c6c2ff069e0c629b2c6a309a64d929c5c1bf00c94e262db83e4a70f019c0558096a70b16142ef863090cb21a44328064a707183c37e538186ba13f4259537f81ba3e229bec005001a01929bdcfb901f14de602c805d09694dde3f687cd201d4dd61d2831884cf06fc2cc425b81f6096c133865ea6e7182c2a8537184c244929b7c2611f4d4db603880730b8d4c960d69324a6d70ee404b536983e20252044c06706fa02229b3c02b018e01923bcc33d05fa0c9c188876f0ef14d9630786fea6c7198c36a50ef89a643ba933c303063d081e2ef909083ff07fc10385c68b4b114408041e780be01842a4859a83bb07742d281e688db0d6c933410789de0572073c46d01ce041a7c4c12f01f105de02e8f8882bf06640af8176a6c306fc0db852ea6bf0f5c8864c4d817231327c5c0d11f154d76101818f002e028a9adc029068e40da9acc0690129318e1338d368fd31fa4631814118dd2e4e5c9814d02822e225e8c45117a1495e0569256a1272f842718bde8f57109c3d54c0597622ffc610824d17692ea60568ba897e72ebc08d8bf2959714442898acb159e1584566419f833e424c6025357823e045c5df5355817e01b404f4b9397b604fc5c95353984205345c84c01825e12d25dcc35906392b6e09180db01f12b5656d8ad4976330045dc824717613006124824b18014d46062806d269f0e7c047419f834a067c5fd534da69a052c0a08baca69b2ee409e8bdaa69702cc05d8b96a6930e9418f534798362e4c0a48bb89837052c60d5345801a0124047534384c62f3a9a0c64d0dc14cc699880f8983705345c24c099812306c0cd8c12981306a40cf8c089a8f0d4c6a3533f977e138c5de533d97e204f45ef533b825603fa99cc1012106125299bc0dd01f92b6e2ac8adaa66b02ac81b53338e3602525e7c5110a2e2f3a998c015011d4cbe0888100979b00e401a8bcca657316c62886ab18554c8e28885170372060294fd0d708894a2e61f843f18a13fce288851506391ed63da870e9a8f144c28a8461066d34fe1cb8d3986ae0c6a48ac02d122934de09680fe9a4f0d5c065839b0841344e5cd8149178533f6065928a989b1c449954c41819610625e7c1b7030124ee6208c4d08a22f3a48ac0dd00de3fca487c06100be165a480c369097523061af862d116b034420f47738cfa1b9a2a6c5ef0d0e1bb2085c0350216340a2a5c5b30b720842295c353096109d617f831c821700e469c893b021509963b987a88217042c0308108821709d469f80391a7200dc68d8fa51a8e042c2a680391a72007400d80db066e33f42a5852b0d020c7469b843f121e2404355851b1a4e0994689452b8a9a00dc68d929f1a4e1aac48788c1087e092c69b8d130a560c722a5c0391a7200dc68d854b0c9619ec7ab8679264634dc689843f0a36240213ac0391a7200dc68d8fa51a8e15340948353020e12c406d867b1eae1b0433c8cfd1a6e349c13a8d130496146c45a454d806e346c01c8d3917562454094846906a6041c00e92ad0a9a0cda996d2ad0209245648a80391a7224ee2388d44922b00dc68d80391a7224542a6893aa6571cd40ab493b97564ab408549159a7e00dc68d80391a721ffc69b932b1f363e9468985331a8e146c4808915090a24ea995cfa52656049c366532b820e3e9400d86cd265306c40c8532781b6048c083532582c605f2929c42d24a531fe65a828518fd4c8e0c0827503721542990c23b03960aca8aac55522aa153a98fc53503723dea98ec12f01ed4af633292bca6371a6c9775319819e034417a4ec799aa3a0c0e98ec6a62f030489e53158c5618942e3531385aa406a988c63705da1b32987cf8d00ca1644366530d8d261bb28c2c36d07fe4612985c6010af618ba984c60325dd4c1e2f091eca60b1fe43584f638d2210b47b151bfa37e439a8b3d1670dd518e683186378c7216cc31b53038bc6103c31753018cee410a3d5c7ab21b54bfe35186faa0f30cc490092f508fe155483c81b325fb006c0c652fb824e042297cc77b100d4bde16a91d0a5eb0cc43528474a5e7159c35652f180de0ada7d5c5131f554bbe16a86f8a5db201c2ca9048a5d70b3c8c1443b8eaa1f143f7825308761ac2974c6af0f8a1f92973c6a50a9d4b961c083e70c5d4b8e2bb86010c5d409e3019026a5c31f5c39e52df89a2323296ed0890f614b6e3c287c89edf0c841ad8f6ea5b306e40c252d784661c5296ad0db0f66204436c52d3859a1b8a968c36707014b3e2f785cf07de186a966c5e923d9450640e881b21121f1428f86af02de4502965c65704d94b262e686d8a58f4ae440e52c5857a))) (q (q (ReplayFast.packedGroup 6 0x12143fa94a1088152b695583dea8e3201c80f8e1f084e20343cb880f0f0651c490554ab8cda1d1e2128746a953018420d41e380fe078aa53c6792865529618793d2a94703c446354a18aae0c2c7bd549f94aa156452d549d8d3a153aa4dc481088952662f393f6a92f17fc2d854958d5a10e495e5493827a1112a48c03f00821552a47c367070d52360c487caa91717b42b086890a7952268868210a90f00940148448a90b158434486aea907179c2984745830e1d123a3c50d0e8d52062eb851ca5b74b6c905547f8f361faaa3ec50d0bee16c20d6c1ad04d551ee2fb87d6a893007c18a94328feb199c3fa51c38cce5122728c4252385368672881491b4151e630983da8feb1a2c3fa547780c251d602f859c8e5f387c3978152a8e7172c2b3861aa8e3050c22447478d2a1fba0fbc1f70e8e14f28d8c7490faa07dc30e8187236151ae30486a10aa14a5e2428444838b183c0e2443b8cce10ea5b9c36728d507161b68b7282db07140c5816c86334a5c18c852e88ab1a2c22a431986b60c62a37c36d0761516e187945aa3f31a348fc546d810e17740f1546b9f96387aa34cda319a6052472954678bba16c2a32c14f1ca5518e0969264a8c3109c1b484bc8f5b17c43d64b7d83121e8a5b9c3fd07c105e6340817896d32df45b4855b16e5517e2b38b76a8b328140c4898c87270e4c1d385c6a41f0b649074e4b8ce20c3ca2c8e1f884e517a666ce1f1c9604fc66652bf8b964afaa2fc367097951769b6808ea8b7172c2b392bd25834b0430e5459a5ba148aa2bc0c9012551562d985bd075550b6a1682b8a8a719c42e58567084e0c3c1b3851d25ba12f29e2d3c5057151462f9861c9c8b1a742a841798bce3dec0bc852e997f32fc7224ffb80323fea70cc01d01f938267048147193132fe65f813f1c31513e9b690d2a89b01143c883f6a89719e42bc916d0a5e14cc1a782ff0bce0c62a24c68b090a1ac2a23c12f01f5511606590cea88715645bd477b8ef61f82a20c20f041a184c88651478b7e170c2e29146984f309c38a543f8ac22d9aa1ed26d02752c063838b00a877109c25e543981e22b72823d3250a693f1e107904704293a5e33e85e51eda3a5c7ce8fc6a86f08eca0e82baa86b01d410653a38b3614ba98fd31f0b363dea8a2d32527463f1a7b6d43300c60d6c0be852e8f471a242f685610a7a451435744598d32143419293770fd60a143d1845882f305e47b654338a6a4c7c0be54318bc618141b68dbb07b64aac13a83aea0073fc42169002a85f19fc910942da83a4962a15c06f0121496611a942b01ba3df492c826ea85708d4961817f00be06dc07c826e8ebf062414381f70e921d7aa14ce8703b63372965c64b25952bb60e38fb6947f2bb40438a3ea84f085c31b540b8ba619ac28f4307803e0c1ca055425a83a4a8a599c6650cd62cca963c5ef0b9615342b392c6a847178451e54218d361be2a0fc55b0db5507600b801b0275506e2d9864b0df14b8610d81c325c2078a974d2e90c394aee2eb86730ace504c95d91fc995b021c15f8caca5e3024403892f0a833159ca0c4a9f86ce2a7aa0cc2d12826490c2a654178582070c10d8f6b102742043a1c743102541de2099076a82b156436d5413851a1a3435753fb837a4fea9bbc50d26ed40ae2e6902aa4eb00c493a425b825a096a861c04121854da602c926484cb0d0413248c186a22302888c06926d1040e0298102a1b319c486c47f380c244423a2c5f30e8906b60d687f2a8171824a0554118bde4c32819c03d20654dae058936aa74706cc9d145a5822a1692044c0b101114d76061935ca13b04ac84e43e386820f8a953c115254d44ae344912aa7c30d6425853a183724e821ccc35f07314f1e1aa93e0a7370b2c9e3538182664e02236c1b908d9498e0df9262a6eb06cc9cd524186b24dd20ccc19924814af62e592bca5c7177c971409981560262999c1b502fd492e058924a9a1302f46844a538b9a294a1e2c68f07891f9e08787e68f8700b43e1474b815e087c999874aa81f04ac932410b8066042a13ac34f04e950361ac8ff2a52b1a8494a515d869e4572182c35106093eee1a78fba9f5f00bc7d7540b8d424552815d0c526192c8634d902a862f161c18b4b1ba8162c6c51d85db0ba22c8458f867d0592410aa05c5d71475502620e86eca80f0e7c31a540586c212d2832c1bb20c949ce939831a84cb045417e84510626099424b475b8fda1d6c1434c63825a318aa01c319276a0c72a00c0cb01254ffe1ae84b0a7fb0d441e38338a7f7418c2cd53a186b64e82631cc6326f54fe601a81150e214fde33c852ea7eb03141e7910ca7e7127c23b53f18c260f7a93ac40f082a49d418c53efa73e03e29f6c0c9219d4fae061913c8f1b1e341fb53df8b7e17141f248c191820cc49ef53e981960e7c93053e780260c729f2c74d0e6d3e2e0de8f8a80f701f403d85c6a7c7033c21053e18a860f2419a53df8c5a3a5a934c16324d14f76302836d27b7178c2e352d18bb24b42819c12520654f663518db0a7af178c1b68dbb03ff07fc9eac0c300f14f4e1b28380a7a33f8c30f53cf8cee443a9e6d151046646a29e5c64f0caa1b222a0c4770d3e150423a528d86a20cd237bc6110dee194c2e3421380ba4a32106c2130b7e08329e4c4cf09a226f23b9c5e50ee54f1e7db867f278b) (ReplayFast.packedGroup 6 0x15dc2a747c38d1a45cc4f944bd9f863f7a21bc179059e29ba1c8c60527ad0c563009500860f1d5412842778cce4a5a0bcc6670d1a09dc8cf8179057a0b1c1838ac7051a08cc07882530ea213142138b62860f05e413b919f098a0b1c33394f9101a314c21394c282f309dc8cf868d0cce05e4a8b84c5062a53e44038427060e04e415a823123a50c565278ac701e20afc6d14179a64209dc8cf868d0cce46bc11a8fb7056a16e409c831502f20e4450d9259086e05ec3e191950512293425e87fa949b199c3578a4d0aae1a848af4179862a08d415a81391f6e07342e285c30b7246bc9908277233e199c35484c50722538c50d925902f61f0c8ca8289086e05e43508a4d0ff641745ad8a8f16fa2d72526d1c316722cea0bcd18d24da05e221bc5c30d4649b492f4315a35e4c8413b919f27b2416c0ca91ab098a2932183d01f23d105e621b8013062a0c1c0bc83ab06be4c7a526cf1b1c060a1475c4391a35e09dc8cf86670c961a046d88a510cce29345458391149d2a2e21385f30cce174410d84b90f621ecc3ea88110c3a53b42b38b5894a30e445474a4d96ba0e46a7794ec84ef0e445e08ac904660a3413b82c90cce2944a8b80f1057e094c5db8751084e4b5a3e1c0dd281e1f0c07c82ef149701641174a1b846a09cc06e92c287231aa413b8bc1184e0b249908a1b0cfa17943b98391056e0ad42df81cd0cae08f426194b3289255121c8c27717820b24a8b86a9184e286c1c88a4b1516109c5264a8baa7a1532526c1392a19292e5628a4d151a0afc07882d11b3d0e4616493210ee6071c811917d047a130c2f2867d28663db428883910b8e183474b9145286a4e8a50dcc270592545c754932103062d5c5258a6514364aec5454a4b8d1a0b449129511158230c45254ea985924c840c18c27204645f499b82311d522d5a579caa125762bca754c5ef0d1a199c21394d8986303c415f8d9e96af2b145268f7516ad309e16493210bc2410c7c78f850ca2060c0e681c7056a4cdc61382d11df63a1c6d7824d144e50a40e890d31d99309e5328a1b151603c4a894bc1aa5209da537d4df14dd2d8e96b8c271a6e2f02141c297052a418c03284110c6909de213868d0cce531c5b1954b098a54dc1638a5126420b1490a8ef7186220343f7827705063b947548295031946a628591a91fbd552ea6391af2a6d551e146823305864872aa2d5472745531e26295451e36552ca638dc704fe2b6c701554b9faa03c4563554981e2370aaa3d491004155168d782c7098a3c2c78d82d1151e0b1450d5543865e0c22aa0d2250a9a2a329d1c5e729664e8ca24804d004154fe0788daeaa7b0b444c1553b82620572a9cc03100560ecaa9bc66716c62b241468233235a03c41619223a44620329c6c4b508f548961689224a2bf3dec9c6915eaa6b03c43e35509958a54245605533949a292ca84d5090a99549e07887152a4d11662fb8458aa5f203c40690530f8a54baa98c3ff206954bea42827d291544a610681b3225154b696b9304aa03177ca80502b8bde40aaa95c5cd0da6474e40688070fde407c8e954958cce159ca4a552985963edc2dc91ecaa4f1d44129546786ca519aa6dc5fb29b61bb2a92c1b30325548e0c4948aaa43158429d551f8d0e40baa8ece0b083a3fc2a89c2b526424cdca89551b8bde3fc2a6cc6eb1036536440c543187fe50c2a8cc5130b26316a84cc5cb043647f484c9080a9431094a5055179a6e4cec17947c782e647f43e38256aa2b18141ff946f04ea0eaaa13c3e7284d544e0c18d7582e60afc6ba47db844e1f6a359c2890d6554462b385cb0bde207412087d5144e2994a87c21b0c3909062b385cb0d0e199c40e881b2a1242243e2851f04821abaa86c41d0971542e2fe8ffca1af111486b84b6aa13159c28586870cce207440d90890f8a52543f755078bc21b92a82c7972925540e9ea83deaa0315dc31854ff8bfe0d943eb549786d2525aa7ec6f90df6183c26b54fb8bbe3dea928d2510da553e636986d70bb60b0c51354f78bf61baa8b4d20122d24bd2a1dc55b23f94176800870520ba50eaa7ac5cd298153ce40394f1a03e42ca8b7c68b090a10943cf87c508a645bc3fa54ef9f8a47a259cc6672386521459c53a382fa3db49d1535d835e4d72a76ca530da553ae7838f0f0d563b9aa74c087198d539e2f086dea9cb165439e54e3805e00b413954e186621a943059154a9bf446c3774ffd9ffa4092972c5d5061e0d9c30185e1204a1ec484487831f5a155c9725471861e51c2a6ecdc71e9a10fc79454db883a42ca807c189201d53663f794ada002474aa37c3ff295a51baa6bc41d21b553560788dc6a46748cc37654d38c0e4082a68cf071dfe10fc6d454cf86b212d2a66c35508ed532e23c847708660cd2a3dc50d06d251ea9ebd3d71cdd53263089020a98f3bcc69b8dc6a98b39946e3814919dd530e8fc8998a98343d485954bf855a171aa5ec5770c6551be2f183ff28dd52ee4df84d313b92bde1ff836d075d0c861ab8320897b109c80087051c3e12f482e8af6a22b44540804c85829e3212a5cc7b1216551d6a02836128e952de16c9122a5af1a3496b54b58c12153a9e9c35906411f763ee93d2a96700c40178534a963155c90050d9884e436294bc425252d11562128454a95f14342fb83690b6147c628691f0a943)) (q (ReplayFast.packedGroup 6 0x4bbc5814ae380062b8c4dc51698ace17cc10d8fe495c72b8c16a916895c7556c32882d51fbe201c80f8ae302725582571c4b9097610b41b48ae726ca2b8a8b7c2bd056945a6aad85d30cf6198432586091fbe20348b789ab26ca53044d34af38baa021ca8c4a7ba10a453a451c60507b51cee2b681a3281512362b38b2e88ab171c8c483ae883b407c8ba4175a1661074a7b4161891605e206cd0891f5901ae2eb880480072bcc33d845514f605e433f800300d62064800902521662724aba89b680d72bcc33d86870cfe1bac2fe957880072bcc33d867f22d229ec2138af30cf61154343955b0a1619fc11f8661103a206c40c90890faa1e5c3f79001290e47a481284b7216601ac06c85a30b520dac8d792430ace167c597861b0c3a147c24680bd07ee069c0b0878f0e76000c0ba821b1145490e33f8a0aa2d3547c50544bd897a412282ec60126053e46266916895e719ec7ea8a7b94f619fc4ec4a7b8cf61a1caad8fdf100e165437585fd15e51bbe2f785fd14f5167e343951f2486417222ac67b0d0e19fc3308f9120921bac37790150b3e17ecabc845515e746bc4bf445589164abc406879f0f8a41f4358855704fe11548d78af3130155e68d7898c9f2319ec343955b0cfe192c40d88190f8a40043828f91091641f482e85570ab655dc5058a050c0245bc2a789e7066255be85989c89f233f7c4ec467baade3e44aad8fdf100e165433d91af202a262aabbc5d3255d55d65b1840f0bc61a04326860527ba39bc116914704ea513c57b555783b63bfa88cc5550b3115d688c90b28893166431b4381884e0c3c224411b86ce109c2ea830f0a16555c81290d90f621ebc84487830b621e5c7d68389070217d422481a5069602dc08d8574a5b70c3c96d91e6aae715645015571900e16547f4556d8d2245caa49cfcb21653e467c8956f2ada19ec32589c721c627c416a955b0ba619ec4eb92af100e407c4068797084e19849b289e523d2120ca49904e9f2319ecab7956d0c9655c47c8898aaae319ecaad85d32ad6070c4b9556f8cf619fc507556d8cf62842843d0871f5955ae2859497101e3f7aaadc67b0d0227ec340955b13a155a616b8db0a2d3198432791689c3f04e470f55678b9a4aba3aec75d0dad41e630590789c3f387c7e2914eaacb18a42e35563804a00a4225555baab63f54340955f13fd558616382b4aabf0b54163919caabb184437c50c98d1217342b090c8a9171734a4592f90da55026a048e0aaab719fc34089fca4ab263410d8974965f1a1c92a951e94eb17c42f98a7496572c94597855b16552db62b0855916d955662ca94f88f6b161431b45758f6a15d2120c2412a3d555e81292dd23cd555630783daaaa70d4c19b50f58bb2190431d90f521c94e2e1af938aaaa30d9c801554f8d0e1baa94fd0b301e2109c94f554d846619d43f6554b8e0a1b62aa3c60b0c9615447d59545835e05a40fd818ca18f199c2e690c70fe93fc63fa92431fe1550608481050d3e4ab2a9ec6770dbd54de09580f6aa6708f415d55318e4603caa8ccfad061e4b6aa8ac4270881544e048942b039a0ae2a88c01500b203eaa86c2bf21350c1e7b582c102e60c1c406518f838e463aa3dd47b100d5426a0590851fbd530e2f194c2a877175ca1d55018a225462a5dd3c9297551960a49464a86f072ca1b5111815e4442081c04b020547862ef91e0a9f31a4461851e78ce2479a57bc5e315ed3eb63388fac966719c459951fd8bae47f28a0c6652281090e3348242a79b19bc9e654ef8aae156c2a78b7aa9db155c2ad854f16e9426e2eb91fd02e6426a04acf790129537e2ad8b6aa9af0b5c11382f0a98f109c8e986d50b42168c3f787af1eb152d635094b486df103c1d883ad250a0dbc9cc9302a987103c31a54bda5561ffc57b54b387fe0f6aa50c169032952560da82f8a8e719fc88752d38cfe4b4a99cd3391fbd51262f294b2a86b15dc29853398ab64ce23eec3650fb950b62f883ed0c35504e1f390eca74742cc58751ed8bca47b299cd13920f94bce2e68970a04f133c81347ad8b9e1eb2973c5f107da51ca631c6a518c50c6e17f831aa52f18141ef4fd187da3f42938c3ed0c3d49461f785cf0c3d48962f7861a93bf48044ef51e18c0252f28ecc7fb0ff21c142ca9250a28b045499c511b8cd2504a82ec66525e53e1e88d86ec9edb535c6184ef7a3c230c2772c4cd09fd3aa624484e496c7103c5b14e97810e17747c34c63866211fa629c6052a6130c62fd86ec984f0be45e0c05b00b20a8a5b1c5e30fb52d7628193ff0a092d6e352832d08e92d660a38ca696af103c31b4b3b8a1a49c436d4b39881e141257ac97d29c2261a579c97d2402261a564c4cd23b12b163528478951f199ca504a8d857e1f0e0e1821b28d910de3e286670a161f0a0bcc43702f20b544fa4a8b86da5452528c0ed04d528be33395468f8752543f744378d1a05e43e182d3059229442dc85e10bca17a45458a2f2a1610da545c67f046a50b2528c7c305923e3c5458ac502f20b4c1678a5110362a3c5464ac58f860b24a12904323da192c326899901e227ac146818312d60afc6ba817318c639e2547c6670c8e1914a614a2f95ea2bcc5174a8daa1203c4146817905a60b3c3338a5110361d5412982bf2a652a2e8f687c294df18349734a518d1a5502526c6010d4a) (ReplayFast.packedGroup 6 0xac0178d7b1966052471f506b80a60144016802f00ae231c4a18f751225417615f88c2a07f1314264840f24790c061ad8300a073155c9da50358d0e199c0b0841d26093fe60b086b09f83488c36a4fb18b1e16440324f919cca052409f8dc724ca38e27afc64b0c9e054277bc41b09ee539a6a2c5b32711332e33190c899733d1c79d83b91a891cc634f84b48e031814020803b06da40fa23fc5fb2a9d10ae30486a1292110a61a9835d07b505c665c8ccb02a706c40c64151807a010423f40859f621b32040c0f1088220443988153010202140a8880d0f2e203c844866d0bb20c3c84391e722c2112c0d2834d02e210a4215811f0e0139461878db28b5f16bc0f24c0388a238125b0c04127652d7e346869913c92c8e2e285b92a712c3e168898a961b08d4ab04afd81e23722572c39d0b8d2b8e1b4903920fe1472564c81f1ed129ee1b683fd07bd29d680f8f5e94a3109c33a9526929f0524668451d8d2a14721c5c42722f10e0e1c585a30705249628985110b3123d62ec948e8feb173436a47c9836240b23c7c1bf05451cee0dc817e8e2308ec0e582ba84b319bc15f921501e220343aa82588d6b143421693cc8cff05cc601467ba03e165425d84b90b521904376454fa83a060a28ec5f71f81123e33a80f104ad115e07e9337246911062ec915088730da477b427b82c22d842418b5284530db4a59406b8c0640d2001d55f000601ac4ed407f8c024552038c355066901ae00180712ab63f7c33d868d0452115caad85d300fe198440790890a3a0c34a0580270cf620343e287f50faa201c13d80030d5a1abc83e8161091e1cec03584391fca186c05e94f107ee11043c789250e2111061fb84410f1e2b244a7871088830fdc47a906a887301ac114880d0f8a10e2035c67b101a1f14330807f0d5a058411487f5100e407c0358003169e2dd47c893a2887319ec330807f0d5a05843fa80030be610e42208f910a7f46bc5444441a35e2a5a21cd1af14e908a622b955b0ba601fc330880f2112147433d880d0f8a1fd4829806b00061a24114912b0d5a05e421c91a90a7e17ac2f685f7169e2c3c1b684cd07fa11041ed453f8cc2556c33d880d0f8a01fc40790890ba61a2428e86ad087246a4895905304f214f222bd55b00fe203c844880d0f8a414c13d806b000619ec57f8ae315fa1a247fc912b04f210da114c689267101ae114806b00fe000c33d955b0cc2193c3258fdf101e2034403908920a61f1480f8fad0fea2b8c5788afd084e42cc344912b23e22b9499c86ad02f21204266847508830c8c13c853e8453000c038c67f142501ae03585c50bc601fcaad867f0cc2110422b840f0452153c18583ab00e20eba114c0030cfe08a4589454f8ba649347ef445789b611562628f50888301ac2e285bf08aa0ffc2f186810c9a110431a82752a0511562f186810cfe2a2c5b184c48453000c33f955b08ae178c20785bf0c6a17140e094b9081e178c03f80032ab6142c33f86612112525c28e8a9d061608a422a406b800619349ee89cb2ab601aca798fde80d719fc001864d27ba2c4c85987b106d21984aad867b00fe0b1c2a7850b16c62a740358a608a9f284c0b081790ba64abc407880d21121e5c3e2940b20fa1ad40b786410512294422244578bae2982038c5bf0bc601c48699406888319349ee8af71cde01c4869427b94f63eb203fc6612ab619ec001845700fe09ec57190fb13b509ee2ad8afd165a174ca38914e835b17141d5407faab6115c2e9867b0ab6159c2ab80030a16192c13d807f14022cc45af9577101e2034403879f203e42cc8a58b0f29da48041919253169d01fe13d955b08ae174c33d855b0aae000c285864b00fe2cb459186010a9e0c8c7ef880f101a1e7c9298b19148248045848369100a46bc53f407f8cf61a34aad84570ba6156c2ab80030cc219443258161084e4abc407880d100e1d043cb87c5203e110422286b121660c2c28d80ed051201fc586908f058e06b203fc5e30c9a18141ff93dd15ee18cc0e0807f042e551c0f08a5a84f7155c728905d0cf6556c2b3800314ba000c33d955b0ace39448d78a990386000c33d955b0ace155c59891af1532115c2e9827b2ad61f245a7514b8c1618345878a9906d2201452e44558c9a1152820d36d0119394622b955b0cf6156c0018b2d22a639448598b0c9ca3556c33d855b0006159caba8b748f93480458747858d16452a22bc67b000619fc59b845702c205e4aad856716fe156c5bd86010aae1e1458990b321b2407c57187b70bc6504c3174785a402314c5aa915b1605115e325867f0cf6556c2b3800316fe155c59b91c30c6e085c530868108ae09d43308227153a159c5bf855b16f618042ab93031606175472887c90f0a0d9c8204e518386159c5bf855b16f618042ab930316060c3c2ea91e71ca21e643c1874124860d9caab8388a4870af4a364e51861e490c58992011ca22d52921c1c30baa142c1b294ff0efe41028e1d55b000619fc33d856716fe103c58185d5080e2c4c1f38b370a16470ca52877f235e2a740e194fea387000c33f8a6088af156c2b38b7f16f61804a77427b83d2109433d868b090a556c330864b1fbe46a440687970f3e1f1413b87f5238603b42ab8289058e09ac9348553064609ec22b5175a2724d8a571c67f15c6192c0018b030c12)))) (q (q (q (ReplayFast.packedGroup 6 0x144428a8ff3063e01841bc84bf17be126c01c8bcd15b62eea24dc5110a26011424d87910fa60fec1fb8617181e15cc5bb8b332981303e5b685758cda15d25efcbbd24ca2f7a605c14915b1301656c8c3f18aa34fc6028149267d2e965d28c3e980b2b6461f8c551a7e3fcc0309265027e424a5fecb8d26862e425e1cbe3027a2f0a5fdcbe3028230ca3e3c6730f8d2f4601c8037181d2ea608f811d18492b5605d8ba895a7313c5e88c429597144c5658ad50402159c5694bed81ae45125f4c379063d2f6e2778c5895ab144c56a8aca8e97019c3a54bd7aad6246254bc4f5152d2f3e28885130c5a43725e5c5110a2a4d225e4d32b14122ec662d943918952e962888274974716ec28885b50a26164ca93863495b32b6462c4b75819e2d9e099815c95b330fc5fc8ff300ba01840838c549533031c0ae4a97825643aa535c0dd1fe6296e03080f8943f194c32c8951807a010423d48c583e61d2a454c0cb073e024a33fc0c102b9157624a81610931080e0d7820320150816102913c88d301b486942018ab615645044123807600fc10a40db953230ac06d827d0a26145c0918b74830318747f187f48247036c1678a990402316c2dd85c30a22144c091820f044e11a42c940db81b6060416e8c3c88d3194c28885130c9a4ecc363428b8a26145c0d781908303060414582d303010a2e10085bb0b86083c0918c3a84032a6432985b50c9a155c3e786c729bd060633f80db03020b1c53541818cfe287c0c08a9d0a222a4c33591cf101e42242dd85b523fa155c318958283030b2406d41238a26145c0d9819081b719fc52d88a9185a2a6432d864d02462f2c06d8adb04dd036e06d89a48247036c54c8c210cb6144428985170c9a00d41408113181606440ca820b04023e6c0cb81b3174a305c1368c35015e231456894b30aba1d3a06dca991842144c28b823f0516036c6058191032a082c1008f9b00be06cc5d28c17180a30d409180f717b5048e28880690e9615644ff40db95323084146823f0a22145c1408bcb01b6041402f812303022ec206dc23f1532308432985110a2e193406d8bb12646060461a80630a7230bc23486cb142122a64a8867f0cb622a48be8a9d058629aa52dc5130cfe2a5c32d917c915316d49a0467f8a26145c0f48195182a22a428885130a2e06245b3867f17920aa416382df15b2060c52d817317fa2fa45eb81f1027e2e8c9558b8c9793144c0f48a990b86196c2da864d0dc20be415c8b7b262e2f2460b81f117492f262898bfa915307a454c86530b86196c2da85130c9a2f3c45481890cfe0b7417286e105722dec5f6828117925604364927d17962fee1628a5a97db30845f6814b26a624545da4bc98a26196c2e182b915321934140828d15b2465456d891517962f240a68b86979f144c28b8b748cff144c2888b670b86145c8c18ad914b6060c33f4b75832a305254cd33918b655dc99c85bb0a2216d42899407153241a431894df16ea0a640c48bcf28162fea54cca9920d3196c834957a9533501c2da9577267216ec318957f1531501eabb8615280e55fcac15407a87e0a64a59864d0b6a41a437095750b86196caad946d2b0a0b0460b5069a672316cabb957d05b60b9c99c90692b063054a038c3cab0b086ca3655838a22144c54b8a990ab22a4aac0cb7903122a6aabec5bb0b8655f2abfc5bb0b86196c8be957d85a60b9c107557b8b86556aa6fd43f0a22144c50494df16e93126624834d0696311a624cc49189d34fe28885151a7d55aeab58c5aa77b174c33593bd1fbd55de2898517265155ae60a8539188925462e1865b0a22145c326956a915325440c488a8aaeb14442899442aad7496415c556184c234da603cc5b187e146c60350878ce2421aa05cb6b28162b7299cd56105a64ce2ab0c5bb2672170c2898517037e0644107865b2a070b9c159540783de307299cd33905324c8ca03933905324c8c2898517037e06442888c15180e0624a818a92a80f14442898b6715b2501c52d528b837e194c28885130c9a44b4836928aaabf0ba4159550394d605cc50f53398a2614442c981bf2672540c2dd85c30cb616d431a955b85c20acaaabc0c92a8f4df4046488b910e222c7d850b1a16254e60a4813f1759549e0de8924aa0716ec2da82e70c6941a62dd85b520d14a2e2dd85b50c69421e2e99086978f4a2c5e35175a2ea1abaa77c1b3031d42c68588baea9db194c32686c88443069c05c822088d3144c28a8469066d30365fd851b1819539e596855b1669510ea218b70a9c7086c54e54b38a22144ca5954b98be617b454b54b395a2156456c54a5980e30740e98b9ea93f301c615824b178d523e288851328e3017402d8596a87f144ca1f546d8a22144ca4f543fa87e159c2ac8b78a87f1444289943f16dd50e630c8c1ca827144428b9332a81705cc52e540782e6301a9d9c6c906c243729d1c3610b2d4e269bc936d86ba107a9b1d439166142660e19098a6730d7c492530595be03c459a5205893e4812957cae101e22cda921c5b90b7e18c28f2c00329c6479291ecb31166a159c5945235899e1bea911c68702e9470e1ae90770969419e1ae9066a3533a4c76f81d319e145e62e69006a2a705e44f8514f9cca3d342718f42a29703c40b98d7a9d173b5c74581d319cd44ae3608fb2a1f73e44677507f805a) (ReplayFast.packedGroup 6 0x95a477cf6b210a3d9245bc02d005e2ed2246c031127a14b44a9443baa961f8a183c13f027a31ea129c48d11de198c5ef8253087646bc18388ae887723bc2468fd51721094e5ef8b91091a23bc331868700a600c402a8bfd101a1f148d782a3087623fc459828d0582094c358443ba35e2ff4403859517221234477802f006222dc29985310ca216e42ef85e7179610ec45582d31c3e0aea21dcbfd101a1f145c8848d11de198c343891f091a2f7c160805500a646bc1518bfd101a2e4447786630d0e00c4129c755051a08cc21d8253087e308a5e5d51f121122de5fe880d0f8a1234477866317221a1c2ab86af051a2ff44778b91235e201c2ca8bcb116e15dca8f88b897fb12345ef85db219a23ba5e5c48d17be176c4778663218a2f2a5efc873091a23bc8d7886d17bb46b4517c80d0eaa28ba5ecc5cd22cd23be246890d236e2e42246cbdf091a2f7443885e9038e0b4c826448d891a256c5ee88df17222f6440d88ee97b312348d788c304661234488895b235e230c3e28bd9057a1d543338b9724392f66246891112b62f7446f91af11862e443438667005e00c48be8651172e446c358855702c214cc5b18bd891df00ac018951f08fe254c57b88ee891b0b245ee848d16ee234c2f481c705a63e12246cb9117fe0b245fe848d18123fb48d788aa9813014c0178057096a05848d78c091d1d1236332802d005e22bc983826b12120a242464bfd85922ffc016802f1aea03c45fe4c0982e622bc5c880530056015c25a81610b3e22e41138ce903a63b625ffc8dd259a22fc0b982c9259a22fc15f890d005a00bc7b94bdd97be2ffc6058bdd110246bc38388be97bb2ffc1878053005a00bc018805517ba46bc16482a310da0a346cb8e7b049a3b8a5eed1af17fe0c3c5bb8b9100a600ac018805500ae0a8c60482d30592448c32890430b3a22e45ee85ef28b633840ea8efc981300bc018828d1811302e5ef8bff16ee014c02a8939235e0a8c4598879051a00b4015808701e231b2604c1731cf53016015802f006239ec66481d31d812ffe48691af115e2ff65bb88ff059221cc8be92bb0ca2410c4844be9805a00c45f4830f01e236ca5f4c02d005621e45f2c08701e231da5f0c30f02e63a225efc911235e2e5c02a80530546230c01680f11b392f76459856711712f6649e856712a52f462f7955084a30a341198250979f00ac0188cf31e560df47a44bcd82e654225e5d04917212efe320902e925b15844964bbb8cc609341259174860f08cc1468306976b0b347364bb38a1641ca5d6c17319592eae21692d4973b35b465081431c1d2e465c88f9517392ea633694f4974b2ddc02a82c920d52e86016802b005e31dc0e98d78973b221c8d789131722231c078805300a200b40158009005e00c402a8057229631ec4a18087294e179c4714b99861e021c6604b9598de359c09f8d5897232e4490c80550c220b640e38009172a085482d8190972f230c146895a972b001c8224b9192ba244c8d788c7051a08cc02a80530546199c01694a31b362e545c8802d005631b402980511b26041c5cb4b91857a0b245c8895e972f05346b24b95805a528c6cc4b91910e176c7e04b8f8baa05cc7254b8d82c243225c3c30f1ec92e0e383888696ef19f4a244b33807e00ec2e285bd04290c6e1a7831a95b3008c019933495ab48e4001937a923f0a3435847d38d2e2cea365cf2507723c8230bc5c30cb60b8caaf457382560572101c12b020d06960d294130ae602cc0d280ad1706080c5c78b8d00da4d2c24d8b9d0a36185c5ca85390a22144c4fb4573815a15cc5d546178796144c28a928c8ae711a40d2449b86be2f3a1fbc2fd064d069605c8c1c80db30fca068c3f0a2214549cc806c833f144428b8c092666067a036c06d032e0694288851702fe0fda102c0c304090fdeabb819e80db069461f8c5515b2144428a806d07ee4d24096861717310fde0368c3f18aa144428a8bbf063e0e946058b9880db01b461f85110a2a0fdc18f8c3f18aa34fc56c84e3074a05245cb43f795b201b427181a5187e315469f85110a2a4cfc9a4812d17be04fc5cb406d987e144428a8be9187e315469f8ad900da315461f8d3f1892069424d8ba507ee15cc56c811f05121f4c48f86cb173e01143c8813f15aa2eeca318bdc95ab34fc56a812d24ca2f9a56ac3b7177a2eb41fd83b90c322e845d98a6b8186443248fcbcb187d1f4e62a8c3f0a2214546059349173d0fde2b98ad9023e0a2461f8d3f0a2214547f9831f00c20e949a586cb008a1e441fb8b97027e05245ef46cb804a009c0118bfd170915ceabb8bd080db02a456a934b00da4e5224dc49b0fa62e7224dcc3f179631520d2cc3f18aa144428a81a50ae6126c9a48b9c893730fc62a81a50ae6194c32686cb15b22ea469f8c490a22145418f827506f20e945ca8b99172e2e4401c86ab09c602ec4f884bf123e2b6c5c280251836126a48fcb9500722e64329865908f62e1c228891f276d06962888517032e29ac0d581a502fe2ffa535c1970a26145c614819d0322304a2b9c5730fa72b6461f8149027e2f145358be48ae72b6461f8573029204fc5da8a6b17b115ce6028ad90ca619343658ba9187e315469f8c49181615cc5df8ff300c2185e932813f17c115ce56c80b3004630fc28886ab027e053413a89f11a7e)) (q (ReplayFast.packedGroup 6 0x91e02a80530546091c02a805305460a34773487188c212b2123c24711551d7e7648cc703b639da122c8791259036633991ea8017467c00581d501b1002e0ea824512ba002c5bb894100a2015402b9307259a1674210895711c6159c5e7424583aa22dc06ccba5110d002e0ea8253000a002c1228677279e223428588710bc254f441e889501b6229c471875f0baa222c84888f306ee17fc06c83e70fba07040e1931510e5036698580d89117223412293cf03aa225447185d510e220f402980510aae5464043888a81b307544a68253114e0144002800b0062015c05188f3066a1b2c06c90250d3e1ec449190531133062428e46cb8d9634d206cc4eb204a1b143d8855701b1225612288710bc254f433b869b1cd62c8430184ed09d618d417086c890e3223412293cf16ee0754028800b00aa015c44a8913119a242434d90e310e2239c20d8903066a165c1f58559240a3cb419288f6912b223412293cf03aa094c0288055112a229c4718957110e08bc10d88b2912b223412293cf0cee2ddc129805500ae1a6c87188710b2e1b142408899112a43644474899a1b2232244ac2450d3621c42ff889490e3438c12980090016015c3048870912b109c122869b111a4f3c33b8b7700aa015c2cb86c5240a120486c88d9119e4ee446a4245848a22360ea805500a6014402b8b77233e250a122cb7704a60144016805500ae226444f82450b3a22e444784bf28e62254446822f10d603c45d08d8e9173094c122889d112a159c2e5802d0062514ca8c830f028636da122c25303aa229c3328245111e4b9444a489983aa22644ae88b9048a2374486867125c922e644c8a09121a015402b8b770b3a094c028802f006208bc440821b1166237425f8edb1da2146c73a48b3805600c45cc4899913207548cf8912913307548cf8899260e09144638b8311c522660ea8b77005a00ac018805500ae16744ab856711321d7c6db8ce12946053c1668efc9133075401692cd097e528c6e248798ace156c4a2487383aa18c4301888690e345fc267833322a91d7e0ea88e3061e244a246c3692925091625f90b483ab0754610848d048a226443c875f110222cc164867700621b8477f85e910e20c3c43948b391be12340ea875f110219dc44c8245184221e443e85cb116622e42fe802d005600c415e824d0dc231ec6dc85e90a3621c4615837d2561237e016802b005e35ec65988df029e3a1246fc2c909191d7e44c8245184222cc45c848d10f205cc3af48b99172086c43648b3848a1234610805104a60154117802b005e237c4368e77198e076c45948df80a209141298055045e1234016802f1cee364412688b385923b2243cc05104a601541178b77005a00ac017893110f222cc10d8e771b22331c46f824b1d923b1417481491c910756610848d16ee091444c825300a60144015802f00aa1aa4151822f0592075449888791166086c1468ebf1ce2076c65e41d5848a226433288ff03aa086ca0c886c83ab015402986a9054600ac01788b910fa05cc1468e7903aa32aa47fc051048a094c02a822f1132405440d87c500a61aa415182d10d0e4b1c45c887d051a2ffa46fc02d0056076c1268c6a891b237c246824504a601440178055045e39da46fcc15048a254c46f8898891b305412289531132123446fc21b110522be0a18e1c891b3054016802b091a3644663888303b63b2461088c304963b144578910891b0144122825300aa08ba122cc15005a00ac46f8245091a308446188ff03a624440788c7a91ff014c028802f20fe3a440838e92891b091446f802b091a23fc0e982c919ad23fe46f82450ebf123401782c91d091236015802f21950916122875f057a1234980930700a6015412382a31155091e016802f048e09246bd48ab805a00bc740824d1b391d7e24693071059123612282bd182a00b4017848d1186000c7be448d982a091446f823f20b9091644c88df0386185460a8c21048a22ac246893d183a1d7c4a548af805a03c41738d908ebf30544ad8687118617f45cb82d104661d7a455cc15048a308446188df005e05cc4558e7705d641fa455c02f1d09091661088df00a600b4017803100ae2ddc1649301208630dc7428da91dfe19841228173115e0c3c21f88ab1e0e3fb425a4245916624e447f824b048a1a1c21f843d249d2ffe332802f180a39c428d86ae91bf237c4408687182a2ffc2858883260e21b4615881910e6109caa648df91be3054980888291bf30541648882913322641298c1511420b2c44c8003005a00bc7be489984a62254129888d04a621ac1298c1511422ddc46f8898985b00bc01894829857094c80a886a985303c413b4c2585821764285817318523d947b5880f0e8230942d84c298eea20347b54c2586f60792611c6630cde22fa60ec5df18393086016802f00060b1c7be4c1d805e00c4a1a4c1b84662eca60bd02f17233f0c95b42539722094c60ad1b710792ff6ab8956691df0c3c4774bb58cf22ff2129cc15110646bc4618253127a20f446fc02d005e452a129cc1504a619e45fe88df110646bc461883d005a00ac5da4c158592408c00380050275303e40e87d52449302e33a85d72a693026001917697ff220c5bb887897fb00bc01885e70a692f7e2f7861c97971784a9e4bb581e2021c63d491f8cea1a4c1198715087a) (ReplayFast.packedGroup 6 0x141b081bd20dd20560d38c4c902706d417841d19df63e3c99081831d0e50a40e88ecd27da0ad415b86510b721b82404cadf260a297c6ba8b6e8fb319d4918457f807601042bf83dd09b221a401d80410afe1e2440488330fb2218487a88128fb3012c02087d890273f7482486eb10a217ac35294909017547c43d92bc901315fc020803b06da1e241d88049001a02323ecc03d009e1f623d6c6770096010401e804f0f591f66a9e86df0f5b192c327938c8f1316cc2db83de8f0f192c327847a8ee70b2c3b946d3823e047435845dd9bea0ee46fc457f89b6010401d8cb91071146e81292dd1f59145662983ff06da181428a851300da4e5c18583df25562bda239c00518a639bc0de83ff0c0a0db46dd83db27ae030c1aa8fa10c9a19643298925094a3a7c23c444b825e3004225869f0959112e097927a84e3000c138444388ca1d621e5c3cb02c227c424189e48797273c4e6848913ad049e0938105021211cc95643bf90160f649ea437f8afe4282050c0051f1901de1e180a50142107c20c80770c0e4f6a193c0052715054e0a982f8812f407425940018e3e1dc404b8001064d0c4e17e833d0625094e01180ab0e05093e1e580a0848b1a2c2f883250ac214ec3c483bc843b001432a86c5279606fc8c341f18cc619bc40a41ed825e2b520f5c1f303e23aba0b8cd1f1a2e07bc69640a387de439c80f87b71d51020e2e881c30436077a02bc083043a077202ac0051ffe4082029c233051a0362028cda90292335a018c347062100be08a8100805b112c31e84428057071c107400b800a019483281bd0d8d00262ef858527ed001e2be862e800b30840b88053105a002c129802d005e20f40f5905b000e002402880051142223c44d85cd0056227c3448dcb17763a52004c02f006214cca0d8530800b001c004805504a6014c0f5905b031e028c002400780a607ac82d8007001200c402a80570b2e166ca1085b3294d028e78e81f51d79014602981eb20b620f40b88007048a014401589490ab224e2015c1eb00a6204c003802a80a323542ac88d2800b07ac002805104a6204c0518d2f00120154129805303d6416c0c7800500a2204c051882d005a00bc68c8d1119f607bc126824b1a4234a41738d2483d70b54029402b80a200ac018805723a250842d985bd076a0ecc276841e82e305c4409883682e3014402b800710260de420d8253005600bc02a8171113a0fac1178e8b10d505c60f585dd038605c41b28053105a001c00581ed07d6254c7b5880f28fa45fc4a241ed877e17740e18051000e094c02a822f0bfe0d9402b881306f2106c416800b005a00bc6c58e731832093c12687d928ce1f8c407861f0daa254a0b8c051000e094c02a822f0bfe015c4098379083620b4016802f0062146c0f6817103d6070c1df8ecf1b1639cc60c824d28ce203c1bf41eb800e002c43e81eb1105146e029882d000e002c1f583e912a621f4494866f0582133c8df891a86ff00bc0288057000e204c1bc841b1ce620b40168d8b049e002c1bf86d510bd0efe003821b10a905c6129802d005600240178c73195e330c12581f102e107b6028800704a6015411785ff06ca015c409837908360014051882d001600b4015802f006234cc62e8d0f19ea34741e0837f03a6093412787871012220a0f5c5cf105a19bc36983eb0b9e17fc1b2805100ae001c40983790836014c00282530146002402a880f100e1e2c3ea861f0c36155c0f683bf174e0c8ca7f94b503d6063c68a41ed87d6173c129800900aa07b40f894ff031a30420eac5c5075d014e0ea882d000e255c40988f31062203c48987d50016257c2e6805300a200b4017805500ae21b4421895d0f5a238c5da89432946109c8b0851b1af51eb60ea82530f5a229a421c1d504a6229c2ab8567128230b447187ad90861eb2436c00b03aa257c3378253114e17cc4368fe49063075400389570016257c959882c90270754003883112ae20b443688131256221c00581d512be173412988a70be63daca0b880f12821f5430f861d07de155c61688e290db075412988a71087086c443481380160754418895f04a6229c416805300a200ac018805500ae210c47183fd06da0ebc44385e70582070c7b588131285210e003883103aa094c028802b00aa08bca748886907b001c42a483185aa183c9b28831284220b4337800710aa210c5af8233085a54aa418c00b10bd091e1f683251e5d011e89c911a800f001c00580470bc616cc018852d105a0754129805300a2002402a8057031a42bc98d88a712be221c4a188e310f22532003c82d048e0af400581d5000e257c4ae8887248e244c2ed8233051a03c47e04007905a4c2432b864b05aa002c0038005005e00c409d82bb0b72171429a903f164620c45f4883c848f091c416800b008e16cc0ea886d10e64c6c4af487383aa0b044394879838617e4612486d8016011c2d981d510da21ce98d888690db015400580470b6600c429681d500a6014402b886d2636250a436c02f214d091e017800b04a6014c003800900aa091c45f888112b60b04611818d054608cc436893902e604146ed486d84a6227c016802f0062177c60e8531121a25242ab869703122cec753843d1afd091e0298055048e0a8c436800b11860b1402a82530012063402980071dce3aac14081051bdd))) (q (q (ReplayFast.packedGroup 6 0x29445db8d37183d19ce9788183195909ee47e86730a1619f4213868104f60584146868d2a5909ee47e867d084e05cc339850b046608fc8cf9305057e095c3e387570ea2155c80f871521661a6434b8b1104f648045bc4681a33e1e04580850b10861d44483467d91fa05cc8cf82c9166a0a34346867d22fa194482186808cfb467c59a868d11fa175c339850b046629fc0e1890b107a210c38b87af0f82525c47f91fd16122c642ab923d0cfa0ffc8738aee921723f48cf8a7f03862cd4285842d163223fc3ab8907857e014a47fc5d72112525c8fe8b090aae4804a7348fda33e25da478c6e30dca194490f40d995de290453f8b31057e2ca454690990e7e155c2ac923d0eaa2cb433b869d0d8e0a2411980d88d031a0459848e59f8e01d410a427180c2465a0dfc1b9037e09c2471cab7159e19d459348e18bea17bc54a48db84be05f2181c35b06060c7246bc0c126bd126608a849911a3420c01745a981761ac435686d32315169e2d485a722ad232e28886790cbd22fe8b58ac8915b0b1c45f48a58a3645c486c489385e222460da826c910b071c169821090ff1a4c56487b3084e12dc2d485ad0dda553440c484f85a61a748be86510d8e0bcc17885830b02238a425c69d0af219e436348419efe1b82378c81f0de20afc533431b8636499c9e984748cfb18142f0862e8a7f178431a44d59ef24e1a13dc67d16960b248448b430a7e2d3c2f0930720864c043008abf0c9605cc8fe8f651632155c187862f211e2bc42078faf18a612ac13d84d51d191ff610d94508a7f422442091fd0ffa2afc2f9853e908319f45a582c92112155c2b38b530cee1a7437090df0bd20a645788abf02e6479c58c47fd8bae142c84491fd157e46bc9668a890ffa2bc233ec2c90faa422433e8b4f0ba217b487c8b430ab247f455f91af2a1e2a2233ed30720864c0455f867d16a650ec5a1483b9e023c2241bc2d51cd520ae16a91bb2635168e3ec86750b45209e34784ae8b471094a3f45218d3e127c84544478d361b221c4c35708350d96064822e862f213c1c4885d10fe14842d1831710c6213c014806d25be3e5434d884b0cf21b143638481094e127c14c91a506720e14420802506ca23944498325031236121b2c6950a1a00a4012866d084a111c3c9871506ca08cc4564365804a0c946de4317862e0d944254821a9e21d421b2c8630b1619e42ab884f0bda00a403692df1f2a0d94410889111ca19b44a0879920a61b6a410cf9510424714420882710561a541928189085a19bc11993769043155c240884110760c9421287a0870b3ee4a2343658d364b7c1c24317909e143418b8365109616144294385893e133ca658e9f2a810d96425869b0cf21b1436384a9053e214c29685df0c0620dc31743178046009c014893f104225542c285df11621f3c18b888511e2229447085db03860d94a7f873d0efe0784a138384917b19e424f869f0d8a1b242c5858d0542232c02088bd11b1232e34f849f1f990c5e33c858516ae0c5c46e84a91271168e41d866d109e17d4347850d084e25043c98797203e165438a880d1eb247a437682310b4604e4167916f0da922f647f913291631614103489f884e44fc859451d85a2147243fc84f12160e244ac866d12821e5c40691cf10fd1486427838910ba009c01493bc871314841c488db0f030b247f643898a420e2449b8023004e227c48543898cfa47b488788bd11b60e2448545218a421e0433b88cb110243e445848cb871243e447e438986ce008c014867512821e643c183890b9221be16486e08f034f3c87c88d08a434f3c29085d50bae21ba290c2c911964c0401180270052482c44f8781120e1dd429048cba79e0b2498088d71196148433890ff1281148601380290ab214824a0c427290d24f6a7286ec8a47174c85c90850a4523d67f788f492730a843664523804e00a43358522800b00148334931800a4a2a496c005238524ae0028fb0925300145b04639800a18e2141c0050505248e0029076923700148194913800a4fea488c0051f152436002930e9213001485f4903800a441247fc005225d23de00290c091e700147cc48e7800a3e4a471c00520d9237e0028ffe91bb00148314375800a0dd246cc0051f410086002802080cb001403248d38bfa22ca467c00305be0b8c46980dd119e04ea28ec1890a39233e17182df119d235639d86cc919f005c46a937f119e1b3246ac23504d9234e7b8826b0cae08dc36388cf8b0a1cea466ccd703a63a121bbc07d06ed232688d88430ff1147628e8ff729f11fb6285867304661fb2463c00506ba4152461c4e12069220e2f98882910347b444040978266025a45fc23523c922e63319168916f17bc7f848b38d225022455c6732a191f1e2eb87c690f7181443d48a7824a0572450c125020d0e063388380913f175496d489d8cc6522a127c0c5049d0fde19e83f691371a8c91a48958866550a447c00323292236001918c84db000c1364273800609ca137c00304dd1a0e00186829117000c8a0488780064962441c5d125c12206166942e90fb01ec09d436f8bc60dba43dc36d28dd21e62f18a8a90e716e48a3486d9fe63ea2435c6a520f121a6339909a90bf000c50d48558cea4872421c66925ad20f633491f88d03199495f43198d020c6241bc41324e920c600192c2905b) (ReplayFast.packedGroup 6 0x63e77f83211e09046e08e881481a7034c157818f0cee1b842dc82b90cae046c4528966855f034c0c788131f1e4a8c0c182af02e61f420c7c0d3055e046c0c78f8f08e625b44fc80d90bde408c4c28a8d0d2624f218fc9010d9d0abe08d80d31026063c23980d920460abc2f7875713290abe55a8a6703a31a4ca854167830a4b6414f86cc823719dc8788813031e07444c840d381a604e4409818f0cee43c406c8ac9117e1ecc21388aa81a719dc37180d326fe43c4a15811b0bca13e4275893e82a717bc3488f868237204c7c7854e820f059c0c140d38bca036408d86770dc61024409810721e2063c37085b50b6611cc37484ef09da3e9ca15941d09be1a7c9369045027219f417082af05a6034c32f815310fe108c470867b0971046e33b86e3081213bc7c78813020e0a7c0c28fa721e250ac09c818f0dc2172423986a9099a3fec06c831f1aee0e0421c86ef0b5617bc8fd885713f2046c4d946efa3d219ee3d9881f261910e64ea85ef11662b9c58a8bad15590e064b6867d05a619ec4a0877f097225941c086ef116628e21c0c30f070236849054409820e19dc37085b90b6e16cc21c890f081217924a0c42d084e28e249fc6eb127232c41268c789273053c0a68d7088130a8414f84030a0e0f841718075056608f409d44038812100c032490f8b6e16cc01d804107c919c6338867515a1240634f847711fa1b14198912c8eaf1a4c7c344398cee43c4a158813020e3e9c0c784390de3336c6d6443981b219dc878942b1026041c7d38139031e11cc17186eb05a610e415f89390f66207ca0886f088731a4c21c8a2d146a542c50b467d8cfa3274727814f1ad119f63ab814b0cf9165e9498f46820f11cc36686770d921a7c34d86e10b6e43c4371810706aa0d7c261859709de0bcc17c820512164fc426f459788e619dc37085b30b6e063c36486570d3e1a74366810706aa0d7c34281391201041e2398f8f0d9a19dc364869d121e1a7c34286570272063c37085b70b661b8c2cb90dd00b60be4083815d1ff613ec9cb890181b245f41ed88e10dda206480091e9116624045824939a3d222ae54f84ba90270a6433b86e10b6a3e3c371847304d622ac137881323921b3439d81b90b2e006c52d48ab8cae08dc39d90de902709ac7c481ed025e006c34f817f0e2e018c27c84ac84d70a64965826b03da46f20c7c6770dc216d4409818f05324b2c13581ed0d911bae66a8da5029239521c0c30f0f621ebc3c187972416053c1c0418f859e19dc87892f10dc617940c78cd72a2e36a40a48e5709de3c320c7c2cf0bca19dc371881321e24bc47c784730dd625040c784f9093e13ac1799393127e3d520c7c67721e23e3c37085b9059e11cc978818f0dd6250415986571ede08c436486c505120bb42ab88ab284624e41878a30915722ac55a8af3154525064b682bf15991bae33b86e121e23e3c0c785e50dc60b3c40992f10b721bac4b682b308ae195c4a086c905da25140ed814d1c7d250627c84eb128225166538943829631ea4a0c1db1d251bae167867721e24bc440985e50dc2063c4a082170b9216e406c82b70bde2f7c09c87e30fc240042ca86eb0c8212e24a0c6770dc60b3c37085b91f1e43c42ab893f20621b1249fd3d309f213ac82b893999c6053472d490d832208523f2c7e517bd242e02e8063045d063e16782f10542242c14f82f50cee1b842dc85b50dc6550499082b30cae08f42f284f909de056c09d86c500ea4df42c0854b031e243249bc2d11311243675d82851c09242e16786770dc216e415b49079d8e432c76f48ff9c3a38cc30c8e3c8bcb19dc87885e490270b3c7c788ff030a0a7c40948ff9f1e0b3c14c82f105e606d40bf801b02ce4a8413748fd8d3e533436241238b7216cc091488385a225e243fc69d292215542a8835501411f4615f8e848bcb130c37141d1846625942f289b110fe1f4440e8749211208fc29d82c91f1e52340e882d314e11f4623989b28bcb21fc40d9075103a422423986770d3a17943e88af901b20b248fe86e10aae16cc86f85510512061c14345e58d3a19dc2f2857922bd1f462e8869d10fe207411f86770fa2036416485ef0dc207442d982d314e2086c0e191b08fa31a7443f881b20ea207484485950cee1f448fe82bd0aae1b8486f85b3051215440c380d9050f1a4c143487f90fe03623e8c5d70fa121fe34984731fb621fc57548439b120a046a8451580c6017c256447385924c02165c003046a0b2c9e2439188e614541c8483d8cea4a7a3e3cdc724723d323abc94f1b3d1d460ad81590ea224ac25384fd0c711d460ad8159121a24ac20993108e5f0624571453b8ab247f2227c68b1f9e1f148f8853b089e1ab238bc17f052a525206cc88101b11c5616484c32a0d1ac62fc900e8d5f199c7fc40d981b2467c4d246818cca1dd43e2851f0d5e05bc144826c81b30b247c780d88cfb35a40a68c708ce70a3434686b084f719f40c640d98e2a1a048cf827b148205cc164867721e22bbc980823f01b2509416986728e2b1a04164827b0cee1b842dc919f047e115ca1281831eea25da340c2c904f619dc37085b921e24c0411f919f14aa2dac57d83671652115c15f80f1010e2edc39788830272408c549467d836206cc363427b91fa467c119827b16de0a34346919f05920afc11f8b2901e2)) (q (ReplayFast.packedGroup 6 0x105a610c38109912c1606992f6822f045c0888d5095e713e45bb4acf95e604fc09e8c6c919738e46e3814319dd1bd637a8d5b160a383237ac6f5160a04fc63946f5959e35aa069c6f526fe034a37ac0d30dea232c57c90ce82cb05942e34c1f84fe380a60ec61902922de2465c8cb09e613aca6248cb89561bd60698c1d00de1bd427584f10d36232c3608c1f162a50f2465c0d30dea13c42758c1d183e01bc34d8b1511961af4a1e48cb81a61bd427884eb183a307c465869b277e1b1a465c06f0d360aa41558ffb02765084075945511962ee260fcc1d2856034a60ec6f509e613ac25490fa983304d425645158a2a08ba608c149198d301611d802096a74fb417b46f58d360b54a7e40d381a62d4c27884eb180a304437a8b1503d9305600988e698232d4c60284eb01a6304460a43ada7c20eb260ac61520b627dc09784b101fe0d648ea8b9498231a6ca1085bb03d930165b68b538c2a12ac0bb8b5326da2ffe307931a97d305a40c64bcf827a052c7144b5389563e540bb85150c2a08bc91b84ab0a2a0e0434d8b5303da13145644bbd821e04646f54bbb854a49125a5c4c516ed07ae59388ff03d604f45a54bb7898a51525dac4c525092eb633694c6974f204c17c46e38dc62e848544ba58286051466b4ba18dc604f452bc1491929294652b8a5097333ac4751827f1bc52e5e6f88de304fa37aa12dc6c71f72096a134c2d7045d034e06984eb172d034e13484ab1732034c2654b9989ae09a4255869b0c2a05dc5af8b9915c6489c43f81ed15912e662799236972f13cc1348b859cca3c2c0a08e38801703240054b6b8032554a5b0c141027a369a134cb6116d604bc5c284ab096213cc275915906c20d64a2b80ff000609a42998a9f1cc638dc09f8cec972b2a7c7a94b8596d604bc30a8b61170a2e54275939116ed18666638cf30c32339a5cacb61095512ce027804b09652dae5b58b6109d612aa5c4c2a305ed2de65bc8d9096d72d845b584aa970b0d742788b8384e212ca5bccdcb0c3237025b7cdd91c9a0a047214b6196c21a6c5b7812f09d65584256913b09952dbe5b0869b16dd2dde7a18edd0c323d4a5b7cc5503d92d865b08b6d89d62dae2798ac896c3130c91b8ac896bf0d742104b538c2a144c28893a317612d3e061800a9697364430c8dca96874cf45de467b8cf639724a7c94f1cc92b266e38e65027a38e2324c69b29f907ae47f8649164d05c60f5817115923b2a59dcd91027a3872593cf9f1c91097612e9162964746249524b1f911a0e120eac5b903a92c56a068b0095cf052c7134ae395c62b9c669813f1c452b9e0a08ae6962300d46f94b05827a05246474b018b6a17041d54ac983ea3a621f5ca7b15920fac4df4033806a00ca4a9c06312a52be602e8059096127de1b0859b12a7017c25845638ac615a44fb494f9d5a357c09f8c76854704d415147e98fd2253c4a98c851aa52bce64581491aad2bc6031929095d742c45c59539170a04f45c44ae7829a324a571ce531946051c7084adf97262fd20f5c1eb02e121fe6a3887e95ab06ac08e8fbc951b2b545468d6e95ab51a40a6814b18ed2a36a328ca294b7296c546433986a60ce2567c143193d2b366f38ee1050a3a72556cb6d28be2d92129c17d24d6094a544ca89155900ce01c8032951b2a346a481131ac92b2653d89ac951302e45444aad951202f405a8c9e804f0094013802318cd2a561ee835315292a7e54f89fb0ac227da551c27f050a3a8254fc5672ae506b62dc81ac952b183c1f083dd06e60cda52bc0b914ad29465288a5694b7045c52d4a51817a2942549c17d003e058c9b94107820e060c129c5170cbd0266129871b013106be01f81af00c902de05b80ab1a752a3608c8117021e3752545c6f909b10d2e1a58f4906863cba1a5c34b067e3cf2544ca89016602ec6614a89993202dc7234a7b87de0fb44d34a679ba237ec681936b1bed296e08e81111a9902fe01d80bf00c9295e9258d091a3906062e686630301295685c866b249929460578d0a9497166c2158064947301041a78064946b159c2ac8a56806700cc67f494b818a252a518c0cb084128b633c8f7a943700a48a64a1788a22462449c295112526c62da85c1075d25ee4bd8ec3034239fa4bdc1a3034e39d24afcea303363b12494c92906c245924aec1a32755256e276839d04e125660d7818c9187109c461495785a225ea4aad153163d22fe21388be8fd3253c0a687e8850f0a340c4828692a705140a38c64929f326c5ca48cd921211ea3afc75f21962332457c8af198d169e2d394d8929b062444e494b86ae10824a4c29905e525162169127207524fe26893828fdb1fb440c493d893e4252193c131019e0c9a480c35b04ea0c7453d8019013d015632d8054917b47a47e29212916746e480a48ab81ba48a2002c03b000905960b2817c914b035c1a48bed02c2126243fc5c10b760f7a294c5291f5d210e09984ac902b0a34504481380be292a3e9c42709711f4607881731af11dfe09e8dc88eaf006c07d46ef89c638ca371c8431b3919f626c84d70c1e508233dce330c9304f46e044099b92102471d45e59c9a3bbc2718eea8b930db430583de89cf1edc273454f899a22f225cc2330d265362239c32322d910e601f81b300c9102609e8e6687030b2406943218c92123a157c2330fa5) (ReplayFast.packedGroup 6 0x173480441fd8b9a4f4496441ef884e45820e2c5ef0bda281a013c027177a18540e28bb106ba0e8467e85110a26145c1c082cd0306316ca528a34838b18541d08027281a19342da8513164e07120f3cd3103de07cc68d402783fa009c0998b5d2809045e6d78cdd028638b2086c8af1b21040636e84c4804f009c0fe8b5d280a04d41e4407986621722013c02716ba4de4049861503fa0e840138b5d28ea4de41d283a9177a1b74166808d002e50ca013c1fd06c22d746008615022e11b401394750a4a1c6ca02813505ee017c2cd812926f21134855810117421514105807882032a24086861502162b9c7f38acf17421bd40d381e707e60404381411783fa2d74a0281350c2a0d8409494750742300426185e7022e1b8a38dc1fd16ba501430a836100be166ca3a937907424e245af8ef90bce0e5c08bc4c50dba0b348234101822e1c6c3938a6702021f9c06b8d6086531dfc71d42fd85fa0cf419446f7834e257a30ccc111b210dd61ba947883fb18540fe835d074233f45ae93a918024de49c48421072e48042629113153e2e5473441fd83fa2e345ae937916222bca0fec6f707421864231845b16ba4de45b381fd098a1b748f14bbd898a0e825cdc7e700021cb25caccf30292372a5aec3a1164f0e0426241fd83fa2c9a5a5c36d2aa90e8662a83a116ba2d2c1b093a696972d741d08b4b28092e360638b6696f33a4c1258dc896bb2ddc1d0835d096a04cc5a5c13505ee04bc1548ac88e67038c91443a18d3e1ccc1d086c305ee12940ae80c703da232c35e91e308b63d421d0c3a107022d2a399c2df05b60e041d084a50d3e11345a586bd1cca3bcc5ae8f431dba07b49968117034e371c7018025006a1f9c3968727206e1ccc1f9815695cf27c454cc179139d08de8d2823694ab174c52a495d823225723fec5d10ff919fe092867e945b1734a16487f90fe28b246dc12b153108a63028228912b06dc46d45238caa07b21b9c3731129020629180809463443c77b44378eea10da141c5e305051dc63338b8c88fb19bc7e043a198aa0e842328f5087431a7c25290eb074207b495594c4874311f434f84a3089a0e821e4c2a905ed0e861db86151c0607b46e384d50fce032c6938a3107421cb479490410ee20f241fb8f3688fb185457384a325121a7c5bc847d0d3e116c5ca86c30d82096ca624b9585aa0bda5bcc4db1ea12dae09f8b9a96c32f048674b5d817202ec76a4b11825e4fba582c0391621163633c858d0d8d2b9e1ae8a95819e107a26accef1b8e350426a8e0294b73bcc70182811d71135626a87e694af3b346f2827f1d8928b62e085bb07c127de13f827d1bc123fe1b086b70961205e7798e0304fe3c6a37bcf4724fe3b7a33dcfdb1fc22f7a2b1d3e502ad14ae2d985b9041d145671a8dc3027a3982214cceb1c6a04fc7304389a3120aea11bd269032a08dc1364339a7da2a32134d2b50c3d084e2e585d112d9034e8c482b68067084c069860f191a00cc09784b1085216dc255852b22124ffc30a917f13ee2be44a988170ca64e0c19c937f09f2517413488ff0c3204fc593433981a6084c6468033025e12c41ac861522fe27dc40b864b0c1e10a42db8f7b17290c5e7328cef027e38e2109c0d3042618545828c2e84272c14069917f067200cc097848109564ffc18b821318562d7425f925b18490c5e5828af9006604bc9988213960a00cc09793ff0c2a034c8bf89f70c3230ac593937f03fb04fc47f41c586c24c7c2c940a587360e2204bc29905f100ce3ac86f7038a00cc30a80d3014a084c1d4839503fa03244a9822e8067029410993ed014a071437b83a90c2a084c069839503fa474416e86a926aa45fc1cf8a95067200cc1d283790192025c28a84e1062e0b8452d822f032e06f45168a570ac62dac33d4515814a071437b83a90c2a084c069839503fa032428a4a579cd22d845738d608def0294a2b821283fb44040fe86f684272c1405280d322fe18540e2821325562a541cf8a56842707145828097014a034c8bf8615042627dc57c8af3a19e07aa0e2c0d3014a2c1404b81c5219e025c56443ad8cee1b82109c39f1845025e10980d305ca1bf42de85b323a24e040528133012e13e41d693e107550eb617582e525e1084e30a821301a645fc4fb938115e6025a109cb7901a6441c2de85b30c2a029464683ad018e04cc0ae84f9094e0eac109808d2a8e00642c68bb884272de409980a5018e05740698615191a0eb488385bd09f2474434d82e30b660eac8bf86a9062e0de419c910326aa084a5bcd22f0149084e01984a709c22de4363834b177a3d1c33c8213063a065c60a4b6b9972513405d80b11a190eb61ae84fd2511084e65c944d016202f469141c58426032c28240a5983a2c14069917f220612ac57c81c5014a027c3078b6b221107161d68c1d160a12ac25f84f701a645fc24081c5067230b21d6cc1d160a53140999381075930760698c1d05aa4e0a60ecb05183a18540698c2fa206254c57c822e985b45fc612ccb918493076069917f160a18542558af913ee30ac6168a57183930b65ae94a90a0930ae0698b05095618548bf89f727022bca51aca3512d930964e489c71996270a5c1cc250df501460288e5694af0d7427b8b82860f42ac1838a571ac1309637e86572405307660e8b26928705344a14c2389ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24e4652814b18f1026e7df809a8b7b16dc2de862e946b0d844214a338cae1b1a514cdf1144f3ba41408eb094473b846f682811d49287659384aa936309fc7794945864a25124afcdff1e2e09fc777495d80da0c2c4d8477f94f61dfa377c6ef1c2524be65384e319cd165e2cb8e668b1316242c3806480d301a446246bf844e4faa35cc6bf0d72197a493c92705860b1451342ef90260bba493ca4f057e2b1a1c7c0cb280246241c748fb9e9a380c2288f3691eb13647a848ef88a22e6a457cf0b112f39940a68cee912b39940a58dc69113303ca0848778cda2ae241ece01050a3ada413c0cb24c11f9e3f3848b09062a123f3ca7d091229da3e8c66d0cd619bc55847cf838e0b4c79f47c7a37a195c7b8430986ae0d4418447b78bb623ba3b3c66323b91d962f7951c8ec324ac362440d8822103403246f58b1e1bd23aec5b70b7a18d22c6c60507fe16347374563a5560244a00807307c1088611080b90ac514fe302853e8e9733946df81431c61112630085d908911ce62dd85b5174618ba387c4270b4d01de06280768def3cec7aa85391d751b8e19f83451e3d18f609794ce8bb30d841ae863683a7178c0e9402d870200b42d7c4c518a916360ff83de835f00ec02083dc805b0e040164081884e435a016c081005a129425182e7045a23740d7803d098a296a040c3810b1a009c24082c721de02022c6c481004e00b416e82c7094612942c68081286e0af4a708a01141a282c4b888e1104d163642c8902810302044ea44418bc618d21c6c23317590c363479143209109761c6863483a70ed431a415fa00a3ddc36b4119883a1eda016c02d0d3e4c2401389d5005a43bc0138481058e02064cf883d138900b615e84810bb200b416381d3061a020408c863707ce18f45748a3b155e110404388f48233020418684a30d3e17640e9825d058e00b4240857b0d864b641c082c7057a132c3e38ef31d22092c5598ca91445020618681d309461a7c2ec825d058e0af4240866d023218dc1f380810332203c40687830f2e3e0c560875d1541046618681d309461a7c2ec825d27a60e0426582c703da12943548027057a12042c8857b0d864b646bb85570f8e3b747798e91034e0464125895d02be1d9421c81930e9a02a483d438383e61d2a186c38113b21a7c0e982c70702132c0f694d51345074e163802d0bb20af424085e31cde428c186838303a618dc3e783e70c7a28ec5578b1b163a2c1c53c8f6b038651ea0e9c5d9005a0c340e9838387022762186c5d90bc6428c73782c70d3e07b425284a3057a12041c1830d0c6e1f3c1f38411164e02042c6829f05b602848d2800502e2225a2c6c6c70cf2136c0cc880f1b8603c45138ac3154e29942ed8926861b0e0c01685d903a712942518b270d8616142c88e6f0bc60e0415e848103a618d45da94552a8e031c1818bbb05ed074e1f384110dc5066690a90b912d9057e7798edd1d721bdc14980370ec21d9c39c819902be074c52a8cef061a4aacaa380cb018e294438743838bb2178c8518e6f058e00b434f81ed07020e0c3e78b270b1a1a3c26d8dc301e22aa453482d129b51636163838109022b5c41e8b0a870717642f182c70d3e07b42528591164e0e0c30382d30fb600147e943838b0a4b642c885e321460e040c983831452296450e80f10312361a1c1c5e3214616440c9858507020e0c2c680f10fa2361c0c48a908b1b0e044d1438395ae1f445b24081a1d247da016c69f0bb207b41c084a3057a12041638877005a132c3f3863707ce500412e93d30102290455c8aef1652176c7b5808702e6203c3c187410b5e0e1a040c383146628ac444896d010204e466f43838cda4854407880d0f061e5c3aa858d15a22a941878087070516365f288fb15f5097633c85df04ba4d842c647e78fce290455c8f6b210a22523f3c5850aae22bc38d87e6805b0e042ec82c710ee178c73790a3005a290455c8b2d1612176c7b5880f211222543e78a7f124f070ca5748958aae16148fe8b28805b17641c082c710ee1a7c251802d0c6e104449380090cf21b1c05080111129249e16382bd090225dc3369215101a1e5c3aa89ff134a23ee0788173088a191c247402d8bb2128c252859110ca12042ec82c7070221dc2c285570bc6104431a8bb7061625dc3369215101e20348448797290200b40788ad090ef1a7c0f68b3715c24abc53088fb09962c0c43b8be528021ed247dcb37090239bc41e8b1291df174c4b648af954a421c568487796062cdc9e98e5116e117660138877115e1762475c427088917661c08027057a12045bf8b3115fe19b42ec86d5101a1e5c2138445058e4d8a43bc02710ee22be45791b713a921561198854915f0e040138a0a90ef0e0401382bd09022dfc598866d058e4d8c56e8a5d1ed620343cb8755005a1114185864704ae05bca0585e723e91f9e519908712d91dfe4d983e913891d7618792d08e3726e447789fe84bb002433c852d04ba460237ac58527ce24aa371c585125618f449388eb11f621dc2eb85748c7b139437187b70c7a18ec20e46e38eba139236ed56b125d151600c8bb928a90e861d08e66804f0b24013452580762d3a236cd411c0638e492b8e6487e70cbc01043a984fe3672013c02705ce0b7422a8465098a205a194c32921550e866e4814919e10b3626294c48417) (ReplayFast.packedGroup 6 0xdfe04c806d061605e416a84db069e0aa4169867f0aa90d3e57b838282f30aa46078b06813302640bc941d069e40748d1837f07b2151c2ae90f9233e167426d84d9240206448cc84dd0d56071c30982148d570334117455d898a05e22a3c55d262d137604c837f05e10f6680e8ffb0706137426d8af70a8e13121bfc34f203a05e47fd82d50562136c1ec84c521f20c7426185e906da0ebc1bf8ae487b30f641c1434f813230b41a7455da08a08f4891434f81320bcc04c8179069e0b4c2ae867f925e01422aec0990aab30b417c434fa83a3fec7178c3b0706178c03d8021047a0f6415985c505ea1afc26e84db07fe2bdc94b84c5069e151e87c831c89bb178c82d93d916b230fa1ecc2d505624f7426d43838e2a131a166c0cf1f45083e16182c512c5064e8d1902d05e105e604c8c0f115e026616484c5059a0aa404c867f05d2205a04cc179059a0ba417591a3203a0aa404c905b0b3623140c98b7714123bcc7a686ab1ea5064e17482a9118a468c80e891b152a134c5b54099859a0ba417591a3203a54dc1548f1b1de623147a681930242042c6e38cef1dba35047a18025016e069c0f98349206e02643a787a9076e0fb426e855c8327246c60f417985520ab41648179189e131a0bcc2cd05d20bac8d1901d0552083c984860320b61a8c9168c3325024fd49e1819302e205e43f388fc841f0b3417591a3203a0aa4156838300764fd406088d70cfe4c5c830807507b230cc31b8b67041e151c2aa88cd09b10e0e30a82cd05d20bac8d182a9283a05f44bd8382859b4cdc16482cc9787469c1ef4a4194822f3c5e18d72882f0e7c20b4c338c6e4a6431a48c5a6f22d9a1bfc3cd152906860b4837e80d330cc62e8c5f00d2069c0d08e7c80d3231403480671921317e7158cd9028636aa62ecd0518be050c67b4c5b8c6e18042cc43eb87d627ba26ec44d09b9313e9ee8c3e989b0f543c34c49819a15ca621c81301fd11b623684d8987f135c9ec84da987b0b9416e87e896b32bdc1b687ff0b192b0e5ac8ac29877180c30284da9867363470d814319891b9626186e492ab497426b41eba29e07ac4aa4c318c6a2f8a617c0c72a7511b622683b7098a11b25b5c3cb11fb2dac78a4815879a0e3a23cc815133d087634f847716e211e402088fd043930b67d3805098571a7c24f91f2984b1a7c33b83ad005a1b22611c2851d45307699b805096b330745ac8e12983b05040a68c94982b3934710813f199d304631b863506aa180419a4c0faa6e2b02566d3e900a1288e5668a229803150446c86cc97c75404a4f8aca979f2f3c0a28e1292874fb4028c0511286329c0a78d7297b3131444a492f902603da377c92f027e1bba5e1c1411ac12ef65648059062d2eee70b8d89028632ea5cecdc71c720514785413d827a2e723abc193032a017c3ab43839dba350467783831e3507d60f38ecd1d3607d469140fd81fa3bc25dbc69f279611ea1bfc37f03192ed62dc909686ff0dfc0ca4ba386820d1c7914acd959a09fc13e8dde95471524a7740fd9c020a0475b405981fe03f402c939e93ef2a8c4fb8de89743370c0a78cea973735346be82851b292e569d081d4972304b43c74b8d92ba478a3a7c1f30e9d2da65b48c9687e706bc1f983dc96e3192c327847896bb334c5ae8e2296d73bb413f8dfc88cf119c84f413d827a31d409f8d5c827b052409e8c9096d32da4634813f1aa92da60a4813d190d2d9625284a300c929e65c98bee914b138c452417993e205e453c410381fe03f491c810296bf38946d2814319a92c8e0648b2296bb050c6d14b4f9b3a38840a18cce82cb4b640dc85e702c907960b985d703c9139e20e84e6966f1a4c0ba4b31843607f2596c5f11fa12ca621691d287f30cfc1fc46738cd219ca58ec5fd095d2b869178b1b15912b465708ad095af2b5c515c2c5058628aa58dc0912a22024a585c05d01192c267048141029a3222583d3371519113e2b0844e960705bc81c4aff8faa1ff257dc28d16a12bce34887ea8c831a6460d463f85a2070c1b4863f0c82190c7ad8c308c7f0da486d8f6d0f6218fc4024aef8bbe18d2574c663256d2b8616182c5144929d62ed8f6b0386203c4038a75292d1fae2fe82d1046646d47ec45a1902219bc8a885a10fd50c8633a82bf06410ec620785e307612b7663f8cd095af2b8415f8a6095a32af415f8a48810303c40404acf8e821f0a563c7b3103e11fa190c50b02e60c82186c50d06192b0e72b8cd7027e38a2560ccef1e16053c6e34aad955a2da2195c60b06561604a4e46ad8cc61ab2559c8e70d892ac6aac8806955f11fc7e192169527019446e837e8fdf19e43624459884a08cc33a84588aab18340c585548ef706dc549444faa461dec3fe4279a90a09e4227450fa5f24542217c50f085e1fba554c42d055d29fe1198a7e954f182c7224aa58cae1b22550c69927992a461b48fcb20752a262fe95508f1b02c43c6924894ff1bb453dc81b103252b41c542298bc636eca5e822894d3181c1139384830315840c04a67a51e4f8c17b4a658cc62e44a8f4a5d8bde1a4c5ec43938c2200aa039c093011a0e3c95283930bc601cc1d54449889218d252cd44f1cdd29565e18bf494a32fd45b58be2949f4d345f74a419b52395c09e8e2894773f9c72449398d760bda375c9390dd5225644a8f0a9273)) (q (ReplayFast.packedGroup 6 0x16d42ce8465184a1f7c1f584c5162916760bc80f709ae4aac43f43eb82f20d8407b86530b7616d43269345244e002c43f8635291e49841f58b42893706e4136417982f253b2220cbfb17e905e60bc82a7853234da0bcc6530c9a1b24096817900ba01240678931217905e607b86530c9a54ec364412d825a05e41538a54825b0e0426280f798b2110424d80f709d6167452840f78ca619343648633025a188c8de80f68c67194c326849b08821964083817915d613b45c68c208937126c2758c548937126c311c5c30cb60ae432686530d920b6c15d449b8882126c037934f0c9a194c36285bb0b6a4fb431a948f219d185e527934d17aa05145d7449b8ca616ec28885130c9a1b1428486c906be126c41394c3225916be5c98a791716051c5ea459d82f2151e329864d26fe518c36444418ca6193427986170d91108617182b2872b013c0248420814f151c1ca8603014e032404985e3289d029e1ca8547014e015400180690c061674220904309962e122cec3950a8e01a405388a91709029e30193ed288a029a1e9c0b107a5166e007804b01f1157616289608aab03245918092872b01a402a8003208613140348b850a8e22ac9558055046a000c2aa93e909b2136c261846b072a4a5a2aac0691129152e92f8fb68a8f01a402a80032086131403488ae8a7f013c02689248a2f180c61943f9a54e4a0c1f143d387720fe20ffc3d30c0a0f3c0ff863489bb0ed41ef446d9e26138c78b43eb8efe0faa1eccadb102d0efe3119564874f27dc78d4383972e09fc611437f8c062bba1b9c223121909762f1825d0b8d0bbe2ef85e324de34e431b41a1845a16fc2dc88dd0b1218bc1ab94fa811716e40d04069858e015602a80690cb6170c04582b9288a16ec2da93ed0a261444867805b00ba166431995130c9a43c428885131872540456582c315590a9e036830b28565114580408b859201a4036830b0b86196c02a808b05aa0aeca159445098a2c02045c06900aa170c32d85b501160aec16f82db05ba0b4c1778b1b09b6131415342ef8a2e14440c185bb0b6a29544548c3081170aa49f68f31022e433a034c05500d20dcc04588f106fe194487882ee86ff544c15c85bf039a4624591938f184d0dce164808a85df48bc0499457184d07ae15f89a281171314034808b00aa2e7446d8b848117022c16a806900aa48640c981eb05de434c1758813002a03ec56442ef80aa022c16a806924321c4482d819505de30bc06388a714b50bbe17b8bc1011a00549b88ac883d7180c2f1838f289e18d20c9d22f0126515c08bcbc105ed022e034808b05d62ef2045c05500d24aac57084db102a15fc0c981170b720e9c2f3878905de1c442a582bb09b208f403c837308e211842c981950042022c02c81eb2a76296a177c055255601a426d82df15923d9c236411780aa01a49558ae109b620542bf819306da463c1d582a70e22136403c82ef203a468c063938f26ce166c0be88a72082006408b940285df016456442a785be0a9c16d8ac91f563d9c3ab8a5a8327178c3028a58822f136c62684d8814f18d42f1942a80d301547988068813322ac44a406980aa01a45b08b5280d3015415493ed184e433a02ac0550cb602642e182b905760b7c5cf8bf9027e2f9a02ac0690132064c02a91a3022e408c8cc80a6822f015499d805505d202640c987112346045c5a782ef038e0aec11e919304fe320c6e881431aa10bbe0c6827d1775015604c819300d2015481187e9056a194432b823d223e4494177432f865e09fc13e8c7d1b9a04fc6e9432f87b20a0465b8e41027e385202ac0690132064c183837f05ce30541978c43060e3d9c18b923912be30540e382bb0ca2195c88f8061070622d41e6805487071bbc6ec827f1cb10156025806114ce256c02a437f8132064c1838d3705ed064e04c819323460b7c17182e5254605f43af896312e60a346678e21028e3b9a0c9c0690132064c561434f961232fa0c9c2d507ae0b4c16782bd05920b6c16e8c15147611e426e9255051a17343b389a4814f1aac17840698326185404c930905aa195c351921124321c4415d85b9039a029c1a7901d23460bac174928102fa151c1e58068869f064c04c921905aa4c2432b82bb0b721a84908860306fe0d3c1738b910c610d3e7b380990e22065460a8b9704fe289a197c9f1051a2662053c0a7077e208c04f4193869e02642aa8193189204ac07d90eb047a2ed415c419389b202641a792a30aaa0e0c15a82b70326195c32e823d039a08b44538b6702ba11ec0258021065e136a1c1c0992546468c811818d203a0b941c1853f09b50e0e172809907062e7229fc60521f214fc82185e1078e192c88c86308aab02641a78ac287b3375c640813f1b9d0f5e346869314210d3e04c83d9069e40748d182eb05d215542a38117169e15740608b6709b602641e783d7176a0aec32b865d08f613622aec7110f9e063413e8b988a8f04ac07d90eb047a151a2aac91b024a2ed4a9981048a8f2ed415d44dd931628444b98b1d141d0d3e16484c5069d0f6616482df05ba0d3c1c1c4db1cde131a1bfc099060d0d3e04c8316820f4d1c5c58bef029e2eba03ec07d0275026608380990cb6170c15982c90b5d05e66898bf4820f0264036830b0ca61964288864d05aa041c0bc84db069e0dfca9b82e317c5) (ReplayFast.packedGroup 6 0x664403901f2166264c4be89c30d261faa1aec9bb12ce25fc2fd85db0c7d0d161a289c513aa267c8598693084e08cc3d985a0868b173480391b7137504f609e8a1284a7178c985413d8136141c266813d03de08164ed89cb21661ecc40891cf12ed04f604d91db127a276c4d289cb29e646b204dc4c9013600dc283813d03c6137c1028a0b0bc6314c737860516c608b42aa8af716b24b8c48042058bde283c4ec89e70cce547c24284272a3a206ca828e5e83c7094c8b989cd22f6275a09eca1309c2141c26f8205142228344f489db1cde2d8c10b897704ee263c90a85db038622f4407880d02721d043cb81e3027908160f783b706f2218c4338345142227a44ed8f411cbe1a2c863905f017615bc2b887fb0da651320f7c6630cda2cd204dc0370992141c26f809b0bc639bc302930b16462d6204dc4c903de141c26f809b1416284c4f380370bde0db4216869113b2268c1198a7b0dda0b444c6918f12ea179c19089fc8137026c10241ef806e132428384df06da0d7418583a3231e026c0f78457162e26244ea899f0bfa0b443498a7e83df07bc2e68a0c83df07bc21689a522c2276a04dc3ad239246f416382990136025c965835b037a472a1aec4c90a0e137c1028457133e27544f1869905860e320f7cb1903de2afa102c36d075a0d748e482c7235e025c04d81bd08e23fec10288ab272e1372238c2350572204c485955703a9115e22b89e908d31a4c8b989cc88af115c3f187e120be1654a8d89da88af173434c84692392115c1ae446988d23d8cab6866f132911a621685cd08d2201c80f84b70b5a2a844d24469a56e4acc43b445785a60b3c1d682c7012e026c10b85570cf652e430e41ff806e18142dc85c503fd11062dc85bf0c5d10864e189c704f226f21b9c2d520b618440e383731fa50f7e26893c91386264c34a86b483d7083c0f5897483ff07fc1ef43fb842a0aea08bca6b022e44321f5c2c7111d0eb616387c686eb10943f6435d858e252213bc2a9142504f6242827701da04f21a7c45714810d161a28a10867328445878338868b276c24289e88673284450789a112e627944e38ab11ed5041e01b82c7161a223411a92a30d4e0ae49718107176a0b8413642018402284a18fd30d202217f44c342a9858a25da13cc663256e20343e285ed0ac209e444e42a784360d3a145d0db21ca269a143c5ed2a41026e15386cc812726944ed8a1301220b0c07882330b9a11f200bc09328ae016c00b4091934a0a345084017a44e0244049820d002e026a12fc979130230a44bf42538d0e1a444f242158ca22a92100c9c913ce263428e8a04834b26e44ed89ff210e284a0cfc1af06e90546119815081175514045406d98563092030c06100d905e65b8831e82a30b44143412d8cda227a083c717030503de1ae8a3081b70ce45c2406d80c624a201bc03718a9017e20384de806f00dc024804b00be03dc27c815c80bf00dc02f80db00920034046806c81ef00dc50f80f70a7e010401f803d0a2631445e9956b142e311206dc0f70a7e010401e86530cb214442898151096624ec49089171232156c62b406d80be00dc07b80691c5e16ba02fc0f7006e14fc020803f007a194c32c851300be054403684f712762f5a036c03700be196432981510096013c07b84b10a0d017e27680f7006e14fc275804f0e72017c5d88041007e504c1a2405f943e03dc29f8041007a1444289891d126a251c1008ad2806f316403680370b6a193402f86e080db00dc262405f81ee01a201bc03709da316201bc253006e16d4326886e806f2f6c02f803700da24542e1865b057101b601b80db27da03dc036830b0b7614442da85130c6a164c5d88107178e03dc28885131655041e07b85130a2216ec2da86350b2630d45fb814b1789036e30b8037806e017e4ae84c8806f03dc2dd85c3006e558406d846901924fbc145806100be1ce41b282dd0429036e07b85bb0a2216d428986350b262f2201bc0f70ca616ec28885b50a26132401b93ed055218d437c859301b62ec41d640378b86196c12f8379020e04b427080f700da0c2c2dd85110b6a144c31a85931762282499581a52aee067c0bc803712663034609417981ee144c28885bb0b6a18d42c98bb102f201b401480450f220fec62543ad8a22144c5008a0b097a27e21a2c06d061614442898c070db900b624f802c84bf0b7415d425389d631620d2c6530cb2144432681b704be094a084c471021105e60d28bf1017a2faa096c06d068a0d1c6234107a6ae2fca07bc0f702f2041c09990eb02f2041c09980f723de04b42dd85b50c6a041c0bc80f70ca6170c32d85110a2619348d193a308421b1a096c10702f203dc01686530c9a0ba451a86c6820f05e409683eb075a0fac096810702f222a49bf844087d704b40bc812f020e0d7407b802d09590eb69bf85ae820f041c329864d07d61b1c14c8632820f31640bc80f70b6a041c01683ad17b1041e07b86530b761674083862315d50fae62c83eb02f21b0c07b806d061617042da867f075e1afc612802d0996151c56f46bf82f20fac097836101ee12b233fc179025e0d8436180f70ca616ec32d85110b6a144c32686330b3612b4005802d0c6a09b40dc93a28c6748e40bc43eb82f203dc32985bb07d6041c575802d0c470aa454543eb82f2351c36180f70cb2))) (q (q (ReplayFast.packedGroup 6 0x1b04230869f0aa629bc13d816b0971121616391b307d611a606e854a87c3061c10b839287871f3c3ed83c309090dde0c985008673131c47a43198ace1a1ca948235059e222c2a642af884e139a13bd0491401083e49188dd0c6908161f687aa83e3098c07c801d0631000605883b9000107be24e84a111b9078e0c984f70126128424e88dd0c7206941eb84f7176a1b442648b631cde530c2f5860103c628444eb89c7161e536a0f1c5570902198c0f186ad06ee4764975926283c7198c4ed898f140e109c15786db134a414c16388010d660be2083c4eb0325024e0d28193020e13ac57c895303e21b4426481e30da2276c50689e9142207bc95b90c7012620342b380030f2e1f144ff85e7151d07c62c991cd22060a8c11783c8820f064c0d2820512a609dc275931309ee1b44264839103e20ce4083820f1e19041e57c84eb262613dc083937f219e0fac09a83e0820f08d415a810705c213741f543398da20af416382e705ba48e419c9437155e3e7477a8b79132507c63498637298611a49c985eb058e07c41bb420589d64c4c10244698c6e4e4c17c420583de13ac36884c9072208121f0c4f727c212c41da8361260509de11391af05a62e220d2c193093e06941f082768847212c50342778066276c01984810cda109c4f4869904ee26940788233088a1e6c2d042778b9a1b4416391af04d609dc4bb898f02de1b543a1808287c3064c24f81a509d61a4c8178e6710321c14964846902821d920d2c1a5032613ac97b84a9094e127c27b859d0aee1b442648a0d13aa19b44f1869309021094211869d03da3db44c489c511a60db4305813907c24d54194459da5ee0b4c0e3890305ea24e417b82bd0d820c7c15d823113aa278c5068971162e19b4909869123a515de49b8a0c8847109434988e10dda2624500881b15e61e5c4cf8445053203b41f543a38aea28da0d2c1a50af6064c27b84a7095218e218fd2090a3906960c984eb164212a4253849f09ee237431c875d0f6a155c35e86c30d6e0bdc17c82cf057a0b4c16382a50f6e1f441d190c30daa108c4518807203e16540d294c30bd64c3486d89ca834b1edc3e886d5100e1654368831f0349067e2ef82070aee42942c38912831710d40c5819e897f52c488d434f8aae27044ef8a9e851717cc59841c18d3e242422b4193827a064c25f93070592410c3289513183a2b0a0c9c13d032622040e082c904bf2b3452041c185924cdc69b80ff20462e9a0c9c507070212fc44082c903820b4c0c9951700a1070687c84bf04be133406c88810702167434385ad0bfa07044ab86ed103240044d484270515070606c85fd0d0e0b2444081c113aa24dc7c341c18bfa547c2e7881d1032400487283670c8616c425d81c102720d3a2d6c9892a3e206480085ad14da298c1208a708b5b40944bf459d961e28244da86930bde3e1c4eb425f897e036444083810d26097c2ce82d1135617f43768819200243947ae89408b3b097c2fe86931512255c3768819085a400c2d689a92a9a264212fc59d1312547c40d879704bd16765878a0914e62a140a98a7c8b270b545c1437785f20bdc15e82cf246500de31086270c5a3fec1bb80370ade0ac417a458d81c6435489a87f28ae30b84a8143c987920be201bc0372535155601b8554877f00dc1df425d806e0972053c037014d059601b81648adf00dca5f4467806e119a2a3c037163d01ce01b80728a7f00dc35c438f806e0e3a291c0372081147601b91e284b700dc12d426b806e09aa289c03728b90e1601b8384824f00dc0934511806e463a03bc03700ed137601b8522889700dc22541ed806e07b225ec037289d12e601b912a896700dcaa04485806e534a03dc03700f511c601b94c888d700dc9ee4457806e2232210c03724d90f7e01b937a875b00dc9d843a3806e49121c6c0371f710dce01b846a864b00dc7d94279806e21f20e4c0370b8d066601b865e827b01ac26484ed073e399c1d08cf1027e053471d8f0d058e4cda08bc295052e248a04dc0370bc6137c04d836d27ba1814737858d25c62c8c13a81d4813700dc2f184df16b218145918e6e80d7026c28384d1099e01ac4e489d913ce42cc3d887af20a61e7c08b8a050d4218249774117864a22643c2898d1f2a283a035c09b099200dc28384cf09a20b54a1b905b0332045c0e4860300d64c24a6185570d0a155409e81f1041e09e45d68345216615d43d885db20a6258436d896e868b08cc4c94279939a274c4bf8aa9132907260e4866d04f242cc3d887b320a6204495b8989140222644f14279884227120e4c9cd13ae275413c89d283330b5482d84cf238a20dc0cc81c921661ecc408820f242a4bcc2ba41c989a227142e683de833327344ea899513a610b42e6850d154104f61639183161a2e5442f411785aa48641b991af022d026e0e48199027a026c28384cd141e0d1456389c8868b55bc4ec41c9813624f48ed8199027a27644d189c9084e19d42fd84b88333026c09e8199068a141c26681c910321c2c82f82c512cd072682481c90d0e11fc8b989ba8393271c50181c925c627ea1a2c09b027a06641a2850686bb40544c44345899a0d1440c870520be275457489d6868b0d142e6951f200e271a1a2ca0908fe27120ccc13d0136132449e91db068a178c2908b632616083c3e8835d084e) (ReplayFast.packedGroup 6 0xf72180d20106c23be40d986a50c16524424f9109094247fc201806507b60f7418085b7013a21ac934864f0a690e4e3ff846086a70cc48b6428b8d322ca2129c2c5051507fe33a874683bf09d40ff418189de041a0b5c7b1103a2efc25b41558c262212077c1a703561872045c46d1cb1015e573838113e6015c1c089f50d2627cc4fa9173139d015e04585cd1056266428782d520b627b498d860f137e3e544c1869b00ae022c36d94151132155c4f589dd0cf21b1c0b586c480af05544f9808b12d60b1402b89f505aa474494a89f113da17b40c0889d042e086c0c383931305015e0aa89f312d60b140458a9913e2015c4c181df13324acc077880f159e26b20efc08b0436070c0aa89f3058a09ac0b7808303be1cf431d859505a23f6a077c08b0436070c162866f2566505c0ef880f13d605bc3ea86790bce46843fe4057811605544f9896b058a46bc4cc866f2566203c406880721121d04129835306f21d540e3808b108e184c1b681c90bce27ac285853b02e647f47b2856b13da015c2ab8569240227743498233123e10bc12b80ef1435094e045815513e646bc4cc92b3101e1e0c4b589ad010e3fac4df86130ac6132c677415587022b9a045c25313ea27bc0aa808a850701a488141558c064c6c0349312811727bc12989f512d60554301884908660b5498d931320b248449ec91ab00aa029c045901d1e62288c1418add010e26b2219cf952ad2089ca6b910300aa029c3508295052e4074875851684a72b9c12989ee86a7057c4df426b858e09aa129c96b070227cc12989eb14d2260c34982d10bfa1bb440c8705242a273a129c96b02aa0e04129880f101a201c84487970eaa16544e7838113e619ac1a9899902e647f40788259091e155c144864707bf526c3664353a35e40544c14253a17227ca0aac2bf058a266498389f282830d4c2758870821b2b6c082823904dd04062848505064a4e4a075cd270c0a3102070c0e11c92043408080eb1d91040612980e11c9204046c888db198e15cc0a393691c3904060808ec90282053c663414181c239240808ec9018e433c0a28e1c82030384724810d01d70ba416f8a5681c3040470e80e11db24dfc30c80eb1dbd04060708ed902aa094c09c8a3b16763e2400a8b0b0895038676f848102aa094c76e80e1198e28ec1ef814d1d9201a49e5810081c33b7476f825301d6387459d814115b63b246f2806911523b5c452844d08a23b4c21980e124190f562a183d5250d10ce56d8de52556348c76f825309c60d24452844d09b2135c34d83b708ae1e341bc8b1a81d73b741299229115603ac6c8814b1d9201a4080c10109710f7e6638e490c3228ec0a6936f1d9101de1e7807687631a7c3648f570a81043612988a715b60cd4063810c866b038c8c942539dba094c76c84eb1dbd094e1298edd0902064a18fc063032e0ccc17d8a1a84a73b7c2778edc8497000c1ef42018a26177c93941f781aa49dc1259530835b177468041138c163be40e4900d17d102fe0ad815900c900de31685088027127c34f8013211a193c4a886cd006e18dc2098415014100de01b849f00261b340dd869f211a193c4a882a10326248c0894037893e004c36682ed093e004c31b84f5017d004e1c0800b0992127c0fb858f002615ec2c8875123b601ac01b9401082a248c05081ad15b6253a0fbc4071dc906b65db81371c320cd2009c00b0a42155c00940c98d2e07da009c833107e146c426400b906e004c064840f00161a7c35b809b0402137c283409b8bc6181425e8e6e8017002c20793cf00d6026c00980c9081e094c063831f09de13341d89455035a01ca1d8c5851f761bd418181250fbd0c7e04d800b017f139c3a8409b8016103c05f88370136141c100c01301920564063858f0b22551a05fc5e3081e094c00584ff0fe221ec207800b09fe20dc26f400b802603242c8858f09521af424f8837081e094c9e780bf26ce002ca618e6f0c0e137c59c8093040102fe41b8013019216442c784a9017e127c207870109be20e40208cb880274f3c18f83b10ea203242c293cf081e0c7c1d88013273207540e98e2f076b0b9417582b68763103c035431f819216141b7849f0d6e1af427c81ed09d61bac18f8328863b103ca6181d30c0e4e6400f94ee80d701ac284417d8d9633e421f8d3c819303243a88b57081e16f40be83b100960134027955681932d5c20785bd02fa0ec428484a9094e0324026955681932d5c207817d0a12129c2de83b10bc60eac06488e7036a4fdc18e801921a50a6e5558575157105f60be840f053505f620785e30c5e2d5c25484a70c7208ac00980110b36555c1da831d00124f040be429b96ae0a6c9e7806a85370bb488541138d9a0bb428440bd88be1174219843508b6128c34f84a50a4a00b424f844d076e0f6c2db85c506da1b8443684c11e863b7479b8f291c062c1437180bd07ee00a43be8577032e011408781131b8e3bcc14d94468aef1294251803b017e2d9467780c11f211536309860d1f7507de2fc818903ed14760c98502827b13bc275813c83bf176c88b874303bd140617982f9059e42b2273c03d209512e628e869b0d3e1362230c3e512960f6a165c2c92a0d09ee3b98887059505ae13d829924c605ac7ca91a5005a118414c926307021314493883a84f70a6493189ed02d7)) (q (ReplayFast.packedGroup 6 0x77c0ea411f871a449205ec11f240d003600680bc817f003405f4327801a22b20f1c00d03c5070600681c0833f00340cf4117801a045a0f7c00d03dd083e006820e8127003404941a5801a06920d0c00d03410c1e0068326854f00345b24271801a2aca134c00d1525091e0068588848b00343b041fd801a10320f3c00d080506be0068750831300344274129801a231a091c00d105903ee006892c81430034495408f801a248a03fc00d12210196006903c809f0034484404d801a240a025c00d11ed012600688f280830034473403f801a237a01ec00d11b900860068020807700340324027801a0282008c4210a95003e8c4929c801b00ec020808f001a0f7441c800d011e10ca006c00f001a1364007805708562144008803d10710046006800f011e0044020803b0f12183c13886e5070201a2008c00f00ae009c2158851007a20e43078010807b0034422807f10b2023c0208246804f003400784d880230044007800d011e09c42634011801a003c03f8859108a023c2bf803307b5003e006808f00960124026804f001e21942158353085d003e0078839107e01fc42c85ef001a2114008955110650046006884500fe2164047956d10c2010401d93cf0b92216c4288561116d003e00686e9076e137a006c07f00960124020803d009a013c0068859001e21940088839004e11dc22e883f21661ecc40f951f0702216a013ce2f001a166c0088839011e010401d8b6d19710046006808f035d003e03f8859001a023c0258049009a013c21584cf070a292c1a9885110b620e42b08128801b00442cd84350096012401f800f001a0134027813b004e10ac091885110520624aa38b68804f023c593857e8023023c03f8041001e0034008803b01f601a41f984e7004e32e447640fb8096003c07c843500960124026804f2a8e014207bc4db08ed023e025804901ee0574047807f01ee0e542f48049009e107c007800d01f60f3409d859b060e148c4a740fb811e01fc07b83950bd203ec3d6800f001a139c42c802703fa1b9a07bc0fb011e112c0f380f709ee139a0f3c0fb011e01fc0248041007a013c27884cd0f0e443c20d40fb811e01fc42c81e7048a03ec27a914907ca4b4c426885b105e4aec41240fb8096003c07c80fb001a003c09d824503ce253c28a934507fa137a122c1e7001e003427d934f09da04ec2cd832883cf012c024800f001a05740f381fd82760c1a0f3c07f0092013c047884510b2012c02680fb10ca015ca8d881b0f2e0a9c9cd882f0fb220fa07dc2a7001e003409d8b83001a003c09d8845054e012c02480fb02ba192403480f9073d03ee215885100fe216404783e70092013c268841b10724f3c1b4824510b5023e07d81fd011e116c22e81e70856134420041e781f607f4047845d08b620a4153803f0076079c134445d90c217340258049009a013c26784cd10ca401c41c445b811e21840fe80fb00960124026804f08b6133c266886522f220e222dc2a7007600fc1068217024609a2047c86103fa012c0268049009e116c43285ef01f6003401d803d22f220e41fe808f106655442cd84c909a909a6025804d0092013c43288450d2207f443085cd07ce09a222dc2a725fe10ac1539383220210020fec07f10b103ee03f83e701f6048c42c88611052094c41240fb8092013c03f841f07ce03ec15e807f0096012401d804d009e21644308865104a17bc12981fd1052085c0aa40fb80fe0124027841f086a097c153807f00960124020800f0076013407d9183235e08bc9ef8a9705e9097e12f8894854f38bc153804b00920574153844b808200f427a84fd09f611dc2254307801a4d3c183439f8fd22e141cf9344854f0b54167807f00960124026804f10b221942f782d310521a4c37688190e0a08bc03f88590092003422d82c7011a0a9c412445b80fe2164417845b2566218222dc04b009a0e04164901288af13cc27c8f5088970f6c4224435809601240ae4433808200ec65c407f8866012c024804d009e219403f803b104a48ec4038595202a1f3c4144433906e10cc989804b009205740534433a6261344267842b085f048c200c851108a20e43978828860f166c18343018c06072203fc04b00920104007800d002200ec026804f0f9e21841c082c9260e43e482180fb011a192c328830100fe166409d82b9187a490a180c2c91c5e0ad2134c5ef04d109dea8d82768233046427242d99e9e300c79d40f78a0601241f283010dbe243c07b412385b2048a180c04b009e13c418043e58092013c5e5953d279e243c20d43db808200f447d41af899a06ba1c2c041007a133c9f941239666048c238435389a206ba180cf5f096109c6020803b1786135a104c233165104a6020803b1e72350c1dc8f44822714fc3c740e98be249c2061c6970d6102f60748c0480db495450540058d4a182c77c9201292206cc1b0800509420c0420180651ac60f6c061875c800b0014631812924025014900800518c604a435e84b2800b48041b08ef903661a9430594910226501403283530d8600b422f865d0c9e0edc22680bd080200140658d4500da3ebc260826d070a1352089c45f0c9e182c08983db23ae16dc10441139a0e193c9008113230a189c104d0fd1fad044e32792011df2182ca3b827106da179c1f281c90412044a05ec64f017a) (ReplayFast.packedGroup 6 0x156c2af83b71d56481c0d6d35d015634aa05ac343004602d40d4870d0e06481c3b787770626156c17e40bb817602b47858f0526a234aa0c1cee7033a06ac75585291e1d05f611c826c82eb149c39d416b852a525413640eb87360d5c06580eb0402349a0b4c7310959054e17f93c707324dd42a48169060a0722032c1bd00c9051627c8b668243155c3a241198aaa0f3420b40498082064c02440d989f6064a04dc9a502e625da039d431030221e2007c40f0016316ca6140078136036409089db023214640a2840f16c6052c0a9815b02b205ac007813d072248ac03980070b7e2ed40ea930306b600f2003c0d9001e04f40ad816b081e052c00390e105ca0bac17682b3101200fc1df8802800f103c06c814b02b605ac007813d16c60e4491580730bc605640038ad70d0618dc0e9831d04ea4e64181801d1ff6464c23b86a703321d2c63089cb16be0ee40d682a51e220a1475940738722178c9c783a51e62462400c83b5182205f44e5400f82b6103c1b7800f271e3cc4039801928aa4e641da863682d7103c27c836f001e4e3c2a2807282a7048408c80d9013605145b1840f0a321a0c4ed84270ce2142c035848102a6078c09e8a61153a4abc1c885d70386111458994970f31054e20785e310f20dbc59c84df064a07bc01f863708920eac02d923f2731052e91c933b00d5051656b812102321464262805510f2051204dc0d90242046428c800b01361314a188ad7028b051499d933700b210a20a2c9db1b86552495785d3053504864bb8121028a0e040a5815329c62dfa0a9c121134a25dc4ed84270a3219c40a9414b934a25dc0b989db030604841c089a512ee175c0a2851913b62dfc54e85f302962deca2192c10a75052e1c0850b0bae2dfc2f981c3091a2c4c0a5873f057e42020a5c381084e052a0a9c0f102e62f347b582590aae2034144879707bd048650689db134a051406c812117022a6ca0b8a5e828b01e40a985d3028a26944ed81750272073c0b58a36839f05cc0c1c2c11ed620343aa81ce82eb276c0a985d3028a269428c867102ea1b544068755030605cc0e7c233091d060e2e983a302eb0af4811416ba8c21ecc408915082a705144d28b13046629840b9851913b619c49578ad71042095a0a2c1451425052e3ba864123fa52c45aa41458a32276c3388427134a25dc7b5880d2436276c7b58bcd0aae20342138a070c8248044f44121884e142c2b388c88233269406c89b90baa276c213830f0e0e458453040ef899a001497a40ed86da144203cc3810592036408180ed023201e42708fed110226a455b89d717a2159c2e5850b0bde547c2cf880b165e20741a3812121121f543fb84950a3e186c5ef80ef0f520fc40e7887526b501e606c80ed07022b9c0818119028a17a44eb83790b96142c2f786872a9e19942b3859f1016207440c8b2f0912124c248830b2112414c3ea900101de147c30d92e717be0f9c1fa8779050e052c1b1836b075e286c95588e911f201e4482414b8b6212dc0e7843110ea286a0a2cae70b9626a41f7836702d61e0c3ea8387259e159c51f411981da43e44e840ed870243e408c89fb02320e040769153020643e410980d90bde0514164838112e6052c0e1898b235e408c4d08139171d052e1b3850b16e61f5c09c87c124422e1c4d0414585923fb41c089b48233040c06c838101da454c87c82c91fda084c2f7814502960464963945b046245f44ab414b85920364081838101da454c87c8fed0426051418c82170296159c34385ef2a3e09047fe881d07962bfc531414581b2040c34382c9070203b48a98fed21f217bc4b68145042e086c0a58ffd14e1052e164838105a6071c8d78f8505e20bd43e4852a828b109c06c86670d0e0b240a2917d0462169a0a2c0d9070203b48a9810305923fb487c8687042626144d782d102a619ec0ba834e82331a1c2b384370fc903b608180d901da43e408c84e102c2199c34385ef084e553c387859f10361914121899a823303b487c80d9020617bc1c089a111c61f4a076c0ed235e03641c08b0f117e04e491040ed81b2040ca8f881b0d0e13840b086670f2e1f14357828907d603b447541038702060c3c08ae703060de416480d90702040c5048145076e275424586670d0e109c38788c3055e046420e823105121e4c3fc9563088a16a407680f104de22ea0a2c9d524462712081c78105920e0482193070c9601540818055041d040e0818f0d1b9205140a5814f1c76399c7988cf08137026c26d418384f60d4c0c0888104d243e4164942503060b2c1c083852086192c32786512a260c6c4d48967010e0e7c63c8cd5196209344d0431b8592410c87c864b06360f6c078839512da36d4187896487b70b24821864b0c9e17841e180d907022684343839f07972854a858a20873f1bac48384f902b2056c176822b08ea23644014385870a2bf44cf4395857e36921c2ca3d156a2c9415f81731d050d4e164888111e24cdca158ac084f70b24a1284c304f60e0402a8f5085970b241a982cb260e410c38a826903021944a898f0d1b92053c678435387020b247c78a0913aa278c4fc915b136509a691c933b0325083e25583cb1e9d001e003860104d2016c10740078c02104c0034329835e18dc284822d045601020efc4cf202d001626683310009026e23583ff0136)))) (q (q (q (ReplayFast.packedGroup 6 0xfc91683351f6a0ad201fc09509f203340de815911b211dc3538035045e06f405f85870c2a03340ac806509f60bac1728089020618a43418199099200fc1d74095806a03340de82e5203608ba044cf3101a501de15a823d2325019e66e814f1b5d01460ac82eb05da01441728b0c80a349944474045894e011201ac03505d60b9457640458b161b3201ac079003a03341118159006a236409182eb22fa408c19a86570cba3cc4a9b847b15a22b040c082d8806b088c17580cd05da0b9400e932122fa408c7ce86510cae3cc4a9b8271006a2b040c08ef510062de44d04035819a05142798ba0803b0bac0124015a55638e418b801d11960304950801505a6027a00ecf1b11960c5c6778147003a00d413083d8806b051c00e8f671c060ba44d840298d3e00b43644025804a00340598e56801b00940068d2b016202ac0578f0519ae3b2478684f51e1615543128118804b041c04480452176009477384e105da038478380a9090600a469580511bde00746d480d5185e0b8c66b8efb00ce07cc04a802e804b007404480a929a2041c7838483008a3c141a480511bde36a406a810f004a00d4144818300ee1c0a054c0891e0e041c78684e100a237bc00e8da901aa043c054844d08a23c0c05a80f3047e01540848ee702261b32084c1070112011485d84e100a237bc00e8da901aa043c05a80f3047e3c3402a80a9089a0b8c33e40b581123c1c0288def01521144781844d008a3c147868349003a36a40878025006a1c8c81b80b51dce07dc0ce81a703563a147558ec91e1e058c2a48aa307aa05d419d81fb039102d60288def006a00746d48025021e022478380451e0a0d24391903701521144781844d020e42ec17680e10352066c0ea40a981123c1c0288def003a36a406a80a900ee1c82054c0511bde00746d4810f01aa0224783810709c2011478283491e1a03cc11f80550d52234424b40778e4e00ba022cf0d003a097c08384e100ee02d40228f0306a2022478380511bde00746d480d5021e00d406782cd08320de4054844d090e457419993fd07a23bfc17d8601063e286c188803b0ed204c43928ee701e606ac11f90b702ca3c3a054c10709c2011478182cd019e02d40448f0700a237bc00e8da901aa043c01a8109015254ec77381a703563b243168f0e808b01dc08384e101123c1c0288def003a36a406a810f006a0d042288f0d016a02a409380cf008a3bfc0a0837907c60fe43b7823f0f4e015435484968283033c80e8418824f007412f40b587ce0224783801d1b52534421f8f0b072e02d40c74077805234ac0448f0700a237bc00e8da9076e049c03b88ef1e0502a601292070d5202a2093c0891e0e0d047818077878e3c32014c0291e1901161ab80768053041c04480291e06011485d800d824e01d498b8ffb001a45f2093ce292556049c66b4077832e060c098803a808b022478380511bde138400e83cf24b601dc66b835706be534402240298052041a093c01d028636a2014c089005242ec00e8da9275e235c0934029a7ea00a2083c01d1e1a041c02b8181173a046e7988ac0820f007444a810700ad04260448f07003a0d241a3834d06823c1477f8f0f1e06097c1838ee700a237bc14081531d5502260448109003a22540c08f0c8213042404441138502074a054c025206e015439193a4811302247854001867e0002044cf0d006306b426280030cee0152014ce29003a36a40898b9c803b00740148f05019e068a014c11b003a01446f781411c5206c405480cd0182031c0708d2b19ae008c0e78f07022a0d240f683b707723c0c8ae8eff00521ca439687190e3e2b64044821926b100a608d81411c5206c4054801d019a03840608d2b018e335c01181cf1e0e0d240f683b700ba0ee47818333003e01446f7805b01ae00bc0149359222207a40c68eaa805300740d880c719ae046c0a08e290152033407080c11a56008c0e78f07069207b41db83b91e06457477f837d00ba0ccc17d8f0d0e3a1dac01880290906015a0f6c0511bde035c924871d0e564fe42d281a903363c0c0eacf0f03a73e9475541cf8236007478584f91439068e0d18f0a83633c2c00e81a384063c320a0cf0b003a0374a9b811b1e1a4eb42a5411b9e1a0074014811b1e0611bc00e812b049603fa08dc05103460c8c3c381b0805313bc785401d803a3c1c7868e5700a237bc01a814128c63b9c0e784e1020e1424457882707363bfc014834727da046c07041cf82824cdc00181b19e1606b642084c4828300745618f0b11523c2c0c990bb00ad00767868e5700a237bc01a812f01fe03e49bf81ed1e1608fc00e80151586118c47f84eb028249049a784ab1e1e0d2c77f86a9075a02cc0148ad51dcd068e786846303d902ee0b5803a816702cc05d8cd680a301447864127974a38a2089c8a91749042627c8f0a80a3042419a80508213014456d8da91c522e745d280c71141039e09380030ca2192c07381b1226a0424089801b2739060e77381a303063a12028cadb14821ccc02840b59f1e132a022c11508a23bfc7878343004600d405a8ec9039e0c4c132876d0ed21ddc17e83f70a6e14e42b283b71d5606b402241cf806a3c3c77f8451022a02d476484810686008c0e787770f4a125ca75856d0e0602cc1768e56839f02d4764834300460bf41fb85370a72) (ReplayFast.packedGroup 6 0xa5c14a803a8043013c010804b000606b447a404f8042012c02780e3046a104c08b851d111e09b400680bf02b206e492192650571013e02f84d88097008411a82d5262602544499319052e045c01d840509ad00860648021082a102c208930709b63f5a010c23500420ae4025829502d6503c447404b80fa08d401082b921aa038c047803b06a2101407b402180fa08d400185c5039a072c027804b01a2037c0d0803b02fe0c24136827300420b8406e91b2809708d42df85b900fa03e407d804b019e0b8c01d849b2485012e2df823500fa16e4001804b01f203ec35280a100b602ea050c5bf071e08d42dc80fb056202840fe924305f2099c08c81f104e5046613187e881f70d7c31840bb846a01f405d40f980fa03e404790eb05e903e603e805b24f2057408b809480fb038c14b83eb025601f417c4075a7ea01d412784768143028414e888f02560122050c29901f2038c05086cc81f3033c02440e3846a038c7b8823501c609bc09a8273036e03ea071c12f01c603ec11a909d02d503d681384b481c7427402440df8376224206dcadb159102f603c8a0f0dd20f5c8b989d6815f17341b485f1145a0fb4074903b07820ef427284e9035202bc1a180bc814f0ebc27d83b2811b02a461d825c80e70ba4012806b80f207aa028c18d1f7e221201ecfa7224a037c15a4019844e08ac01b800d00d601f401e82dd05ce006403980a703de0144097932724ca03e466692fd065d014600c806b001a531200cc22d00d601f458893ed001a1454116918928ae02341b885e3060201ac006807d003200dc05384f103de0eac5dc92e30fe221ec26f403d80fa01ac115800d01b604bc01e812906b20d842de80e300a2515a071c07d001a01ac06d937f15c501f6035822b006e003403980a70a1218ac20794010c4a023c03e811901ea048c115800d006e01cc053806b0a12023c315840f2802189403e82c7023101f600680db129e0b9c09b80e300fa15ba091c27915c50466006803700e6029c0358509081e500499b831680e73d44035c07300d6003401b8119074101ce006803702324fb4204806b80d6003491c819300ae00dc08c8597001a00dc08c8123115233c471d813f1ccd01ae98384c5044e00dc006819303de13dc04989e7131a25d403581c313fa175c0394123801a4dfc0c98123006e2b9a091c00d006e04649bf85970c56189406e827882330604053411389e63d42087c1af020e10542098026821306bc00982a1053e04240479393020d0426150808f0651041e0c9850882070b1c01240c98d464c2205ac69b0fdd01ce4fe850b00e627242ff8a9080e727f44ec8a0f00e6456c4db406b806e283c006806b03de279c345848125c628144a289c9016a04bc081818101920b7406d41038a0a08a426440c9801a01ac0f780c9044e26349718a050bf2279c4ec8425090225d411684df030202d4103812f0aae1e84191887310f6460c4db945717ca268a064c00d00d64b8c50285df03de089c4c689750386085c30182d50c5e3e5c3ac901b0aae4e4c064818113ed02063da8a0f06fe284c34385df214a27245da80ff00d612041b489d90cce109c0408f6d25d6268a07fc15902b60034123863681e7453c284805681b32e8c793833d1e65035638d897681a70a6401b82c705f2025446781af07d608d409582b921d62ed2024c037058e025a01bc837006d01063288a32806f0034116822b009200dc5938040819b19a412840b59162067a059c4dd0a8d02ae0c084c481530604263406180ba018204fc4f701b10256178800d05e501fe1538c0080ef04741104041801a0124116822b006e01dc47a40378082064c01b86cc809308ac116800d00fe012411680270b1e01fc22082e105ce0e0400682b30ca2195c32e825b098a036a03fc2a100ee08ac1c0808f03fa0ce203bc22b045a1a7c153807705ce0b8401382a1048a194403f83510f0e44dc15a407f8d3e08b411582a700ee0a841228651004e163c17082e708820aca03bc00d045608b415386cd0c5a004c1c084c5229e015a033c59700ad01462f183aa800f001c4ff40359f36006a00ec07f02521b32006c00d025600d48f7401b870628a2006c2eb05da0b9400d801d001a28a4aa282b71e62019a00dc2eb05ca006c00ec33500ed006e17282ed05d6007400d8051184637aa028d32112b1006e175802505d60bb4447801d00a20bb404a824d1d024c947ce8ea300360a148c98dea812b0bac17682e512c64c848118f9d1e623a040ed8cce81133e5402a401d80a20bac17682e504fe022400e8249012a0fac99090231f3a3cc44b18ddd03b6320a04ac33520450226028808904920072044c27d04fe0bac17682e507d64c844418959134a484419a8de280a3014401a80cd114d01961d48d5080a30b946d78d5105da0ea201fcb9b007e36041408d4e807f09fc13e8d4a806b0b9417680cd05d600d4028803f03024c844ac8065066a0e9a032cf8102b203fc06981eb16b900fe01a803f035e1aac172803f02b2014407f82eb019a0bb40de86cd028a0224560403f9ea200fc17582e5019a0224028919b09f2056407f803505da01e401288030de22c3c56b403f89f2056417580cd05ca06f446c803f0cba19547e69209056900fe0de80bf019a00d401f857d045d00fe06681bd02b2236427c82eb05ca)) (q (ReplayFast.packedGroup 6 0x1bf2019c04f1411006e00d80832ab900be02682f68037006c0418db08037006c82d889b127e262450089c50e5e278a00dc89b0066006c017851d0326026418b401b805e006a04cc89b00660264083802f801a00ba04cc89b006613d400d889b20b64ff4065893f014a036427a818109c2036c7a68e391c0623ec04c8bec8037226c019801b03261424a2294c48037226c019819320b64c9c4559437115e4dbc00d402f913600cc82d893f01261be437d85bf030250dc0ca9183005e05c44c08961130e04444bc86950ba21ad206ac06d01c1033689b95332269024e16a80828037065400d408381be011c49f86a1012618440e380828127011c49f91210cae1a843518093001a0334a5082ad03ea00942ae8110819b0acc06a94370329024e023893f22421a8c80c86570d421a6c0779183056603348d282e726de2f040fa90cf0222024ca6240ef808e16fc15686fd004a038e0c0802281bf011c350869b0d46195c90782b505762e0ca508181161a035406d831723122f0400d40d5a45a0ba400d404785aa011c350869b0d4601f406a80df20323feca1b80e3265220f478c40e3874e06440318af1066e04aa06fc59301ab195c16a869b01aa01a415a40d580fa0b5434d805500d211a4012811b004503361e4805f9f2e006a023c0470d4625a2023c6a10cae0b540238611038e483c02f893f01075074041819111c9020e02d82232911017e32b80f5008f011c351805f2626037ca5d8997023229d44c0405f8d421a6c351898113c2279422789e2808f0354350869b0d46195c071805f148e290c52286630b9a15844a68a19296e46bc15e8a25008e1b5202fc0d501c61a84351864b24760b1440787410faa03bc02f8b4502162a043e188b901061ff44d58b031679017e07780d52476203c3ea84e10d46042c02f85610ee21ff453b405f8216143406a80ef0d36038c91d880d0eaa203c82982c50bb60b5435086a30cae192c54181c30bf2507c36d85b1167e155c1b1805f02de03340818aba80bf138429785330b6616e42f3830b056626ac02f8069072626f2085c65709c203d634d80f481df035434d80e32476203c8298741058a138435086a30cae192c5a38a0901de2a1407ac283296d03be3e186db010650544d5855702de4ed45a040e38d36037c270811681ab138434d86a302160b5406a813101c619a409280f501de045e02a931281eb1a8435180f50d36042c34285610bda17445be87a325d20f8408b41318d46035435080f50d36042c8d7811701be113c07740df85aa460c1638021176a003c1768094800b037c002412f8cc64adca97902a8257380479a8f4a8227044c0ad8176822705140898b66825300047a8412795b6232a03cc07908a901b603c806c824b01e457d40a980f202a2091c0792af1048603c885c823301e44f3411780f22a1a08ac0791391044603c898c821701e45a8410580f2283a080c07913b103ee03c8a1281f301e450240f780f2282a07ac079169103be03c8b4c81cb01e44d140e380f22af206bc079136d035603c8a48818f01e44ba40bd80f227f205bc079098d02c603c89db134a035450940ab80f202aa056c0790991026603c84e1099e52ec4f18ba913cd01fe000849f0d3e01248ed815902b601cc7e6821d00fe1b341aa81050b0644c2021c07928b1003e163800e805f43cc915850880470af404c88968003000409c80e3099e13343de80231fea082c82487b3102246b491d8fdf008600bc4cf8993002611fc05e402f800608d41b9802e808713344fc89c1002611fc4fd402f92de29344b8402393960da425d87b3102248ec4bb400180f2039426784cd027a11342708e39002a3504701810b01ae008c01784f300023d340218863106a2fb49118498805f01e4226813d01ca380c71c80d7002a35042708e65015a4cbc0889070800338e406b844d09c213d427980c71e863d340588349005e04548a2872d222a00040cb8f3708de02dca6e8159147102de03c814b2542000c1c6402380f204f471c80d7002a042c18b88cb19de13d42798023028e02dc7a18f4d001a00941a4811501c244540d395611de5039603c813d01b6056c0928adb020a2e7407282df0712232a071c079099a27242678a13166e276206fc0ef1df20cc4266818a80bf143402f40d18b5243b2067c3ed1111032677c8121240102ee33a830c80f70f3403d40af82c25452050c81d0ba24ae2047d0b3015d013e047804f00d201e40508a0e809f01e4507804f14223fa440c8705247625ca027c079141e023c4f889732476203c3ea90530e820b1405d898b009e094c3e183e7136a2d2c16a8323252a030c50140bb817646bc4d040bba3221a8c4f2868500f2283c4b9923b0cde0822050c025058a25ca047c08f017a2842047c079141e173405089a10cde4acc161880d011e45fc501921b03be10b44f2408f899e023a050c079141e25cc1628102811f27942688bab138d023619a927d0a39020634e855280fb01e4262405f87d217dc3ee404f8ba2262c59689c68093127c28e4005899a0cc400294e108ee4aa41bb400f801e01240108107009e453c573404f8042003c00c8bb50092041c9838ae7011a165a007c0190bb2012411a8021176a0ae431b930700064dfc13781352726501408081bf01ea078c2648081001d012e0a68e668077) (ReplayFast.packedGroup 6 0x7405e8585062a1ed42ef852d001203e40218e0701d64c9406181f901de32d41dd81d9100900760208c370e824224063801f007e0b4c08881c3008e03ec2fe801d006e176401791fd0bae3d940f285570b6218dc1bd80d70822009c5b382f8808300fc017801f003a00b402b82d3008e03ec08c8691059e04442fe86ed10361e5c3ec8100807f007c072803f01a6010403680a4808303940268041012d0136072803f01a6003406a4041842e00bc023803f0222034c07b8057003e0b3c00e80fb018e204c48585d1095a05a460485570cf6033c34780ef019203e201fc1e9024500be063801f05a604440e1804701f6007424f81190d22129c167802f007e039460480d30d3a01b402186f2807f031c08c8101084a011c07d8691047e08cc33a832115e602f407c916d28961a743bd884a805f007c1698111003a127c08c8101084a011c07d86910d6e1af436180b327820394119867506422bcc05e884b01f1007e00e804701f61a4c00f81190eb20174072823300821adc35e86c306c202cc063804d0952040421280f1064200fc05e81b3109602fc0179524809b007402e80e50082031c1b08557003e0464026804701f6085c01b80f70bde0284a8d405d85321212026cc1910860bda020c01d0202010411f92392a7d010602380fb05a2048c07282330222071c00e801f0eb20464240805d009a018402082bb263a0194078810080c3011c07d86bb004e018408080f9084a02ea02ec233008e03ec08c869301de4344080881b084a11643cf8bb308a603e423980bc809b089404e8154803f011c07d801d0d3e0c9c252802d0946039408080950d82047ca9f82d10222013403982f4803b007434f801f0d9219e405e80a3059e025415e81010d9a155c8e380e5018e08cc605401f803a471c07280a3059e020402380fb05a204440e3805d006e29a408783c3016a02f40b380c70bc64ca406b801f05de040405b8be080bb028c02380fb01ea0b44088801d059e020405781c70d3e03148be857105760ba4106944100ea027402e80f30156532a062c2a1238e1a7c328865d04761b1423d8355225a0134295802b0a9a529a05ac037205102bea1b9328803b02bc14c801c815f028c1678095058e00760728119008e03ec00e8057010203e4347850d0466168c080401d81460b3c02380fb015e1b3410a8095058e039405a82f7020e06f400e82d10222071c15d9019266e04da05ac1af01ee05640ad800d0d9a155c10a80a3059e020407c804701f60b4408881c70576031ca20818708720f1402287cd017a1efc29d40af8146020407c8299053e0a8407280730232041c0f380ef08b20402051c04701f6020407c80af0d9a155c808881d20a61b6c051812301c9028e04080f9016a046402380fb2022206c11980a2816b011c07d808101f217d434791c701ca040411986ed008e03ec347850d0716206a057c04701f6020407c868f0a1a0a640728233016a02bc40d40b5808e03ec040901101f1028e0ff810081031a7405186c50cf202f408086cd05420a7c32893bb239203940c280c500ba0cac06c80b525f62d6c19680e70101036602380fb059e0b44088860d038e05b42a885710576443402840c5818e472407280a30466011c07d86930d3a1b1433c80bd0202031408c84250641031606380a30d9a4eec02380fb240203bc2fd80c5158a036407ac04701f60b3c16880cd038e0442062c0a30d9a009c06382a10d3a1b14328804701f6036416782d1022218340e3917d009a084417480c5015603ca06cd1c901ca1a7405186c50cf202f40b98233008e03ec34981010d9a0a2433080d90dda207440d90890eaa3d9421e825481b31a7405186c50cf202f428591c901ca08cc02380fb0d261b34144866118361d6c40d81871fb642bc07b40b5808e03ec349869d065603bc05a811906ea53e205ac32d08f5028e8e480e5008e03ec2ab857b0af203dc05e869301463f6c40e908923fa031a057c38b0201028e8e480e5046615e405e85810aae011c07d82cf05a2044430680a305120a84013804d1fa6030417a80c7057a21a2051c04701f60b4408891c901ca08cc2bc80bd0aae062408082bd1816031a023c0f520a6026407b8047022217cc05180af01f2010c34b9523282a14f40618105017a155c191869b0cf21b1c8d286f6815f45fc051c0df01ea1f5404c80f7008e04442f982d5016a182406c942109a6041408c80a3017a172c2b3806d0c39028e04c80f7020a03d43ea80470222028c2ab87fd018d028e04c80f700ae028c06b85e7008e51aca5a92690646040429892530cce0c2c3ce8795015d02d616a80df00ae03d4829809901ee011c08885f301f2010c34b9523282a14f408280bd0aae508405a860f090203bc102810081eb03d406f805681eb026407b80f507da03bc3d8860f09c20b5408193650272382c08c410381261bfc98d8b0d00a903d627087bb0f6204042728161020a42cc044cbff01dd011e02382d70035011e0239191235e0222077c115137603bc07a8bfd139503d608a80ef1376559c40682d5009e03642df89c32306143434b8993068a0e2a077c9bb138a045404c91b71395037e16a801a81b726ec34994f710321c1491d896681b3182402740cb8dae1b6431d8f60814b0b74070409981264c22041d0010e0a3f22027c01b12aa))) (q (q (ReplayFast.packedGroup 6 0x258c55780ef0d52015480a897905a6184c01280350056055499292ab235100561558011816e0052007c0090cde19b44ca4009803e1a4c00b80d7003a0024082803b10361f14080801101ca003c0914011851a446c3578557006d003e00b80d7003a00ec40e90530012041401980190042003c00880bc801f007401082c7003e0b442fe81e90202005c06b803b10361f1440e90530e92002408280190d260484007804b018e015c0b086af01f208dc02181c320fa0a241478291018607e42ab83eb0062475431e8eb48023507c07c8039002100ee019801f0d26405408880ed29ee03ba00ec01f0d2600740728233020219d4387401da35e007400f401786f201341698017018e021c01d404d803e04440e88100807702b46774023803200ec026400f801e008a005c00b00450086010802280b3034c0114037806e008a029ca690045006600c802280a31f3c011404f8c2a05e2026d4c30045012e8f0802280930c54011404788d6008a020d051004500fe8528022807b422c011403b8c0a008a01cc601004500ce2f180228037177c01140118c6a008a001c01b05aa037c0018b0d00aa164a001c01b05aa037c04986fb00d201540018010800b00140194021858e008201bc01916ad00c601c83d2805f0004024402393aa008c50691b701ed008e01184e101ee19b442b8853005e03bc30780311412058434682d524ba278c87b904f20be1ee43fd80d080630224017c02f00362822017c3b70046138407b86a902c20b5402785bf2306267c23c86730ff60b0c3a98854801b003417c402380ae03dc33680df141a00bc3498031235e01744c482cf0bfa008c376403181be28344cf82330062262416885fd12e203dc6c19214806303c407b82c305a625c42ed921508fa20341448755012a123c0b989f90cf2212c0148a012956278a017c05701be03dc3368a09005e2f744cf402f941a03dc8d7835d0047206438291cf12e1006e16a801a800b0014082400d812a0b74006802314822b0c018802f00b100c616e800d00462b0c00c9023006d00be16e802e8047008c16e8025001a038c011800d0a3a4dfc00682dd1285008e16e800d12860b5416e800d00621364012802326fe019c9f4804b19e100c600682e105ba0b544558031004a225c9bf80dd00322b6c01d86cf08ee33c401988c1029a447201dc0a90276136c1ce807a8063009444b937f0062019a01bc1b506c900be418885f02fa0b84586401b805e1a6c00d94fc805f474401784650d361be42df8e6b20b6163406683fa805f006c82d8e6b005e00dc01694370d361be430785bf0b66557402e8035032a0bdc01e82bb0ca21974362847b06aa00ea01ec01b1cd6448403e8171022226244bf8ba901dd00be34d86f90c1e16fc82d801b1f6e467490882b308423fec32e813b00de00fc03e8095007a00bc546403f8d8a01c423d403b8d8a11ec8968fbb294d00de01682e9203a468c0428028806b006401b82bd007600cc004803f00821734023843b006e281c0e280090b9a015c17382dd042e187492885570ab226e436689ff005a52643ac8034808f00ec0198009057a00dc01f80410b9a0b9c10b8047101e201c3ea859517be09dc824855713c200b4366404780121734962404194021c4c506403f807600cc00482e71096294c01f82e7007600cc4258009042e0af402095710db1010600482bd12e227e416390b9133e203c0b986930e8212bc2d591c0807f00ec0198037057a0024173884b13fe42e44068755101e1d04335800d042e25dc16389a5013643841198e3f04ae05240ee403b807601e201bc079006e00ee3548068806f01e401b8f9500d100de04c803305ba416c03c82e7006e110c02f4037888e1b3433c81bd28e208ba00ec5ef003900be017815b00e600ec24e8112805f2dd40898073005e0ba4171800323663edc11a832508ce4c5c9ef8cb901dd00be174813323de0b8c017805b018208349908050805f00bc099803700c60a7c25a4037854e0a8a017c13302ba0a649bc401f808e03ea009c6630d0e3d8c7a8917300022732005c00b0d52138430a8837003206bc07081a51cca02e40848ef3034e01dc08e923b02ae203c40387350e6e1e0c2ca87630e9a0a4c10f823f202a02c44dc801f0f690016508800513ca55b44eb400580262844094809f03c603fc4fd85d31fbe401c40380ef0b2a00148248a02803f0f9c2038e9701dd003e00782c7004203fa00ec01f003a044402380fb05a2002406381050d0e1bb440d875520ea00dc072806b02a2014c017403781c2011c07d8009020a1a1c16382350042009431b81d70aae22cc340802f81f20c5405e401f80320076088804701f60b4400480c70386041434380f700da3f6c2e880e1103a206c00688130e821d243ea87c50f96187c0c383e7003a03941638235004a05ac1b2801f05c239640a68cdc803f00940868b6f04da05bc0a681e0803b0a343398481020e015c2f282e10115002602380fb003e0b3c01780570082031c00480f70bde1744169811100da1a4ca0881c301c219ec40e82e1001a155c3a487d50a0203a40c38043154e03ba004c0c7003e0b3c02380fb0d260b4c08885fd03861bb440e80090de6061c8578042801300fc11f806b20a61d24063801f007e0b4c08881c3008e03ec2fe8037008208fc01782cf186e) (ReplayFast.packedGroup 4 0x16e42e280a70159008600491b712cd007e00880090016007400b8007001e0b0c52e401d85320b1c1359425001a115c46a4017801226944ca956d132d00460018011001200744d289771ed620343e28017142202441eb86af13b5005e00b803501c200440048057003a269433782331ed60a2c4f488110e12201c80f880f0faa1e2c43188670d521a7c01680070cf200f436280290436023c2bc858b05b6009c4c780ef013a184c894401d80060b1c00bc0110012005615480248023005c00880090106005440c88071ed2407c1678ff502722c3200bc011235e005c135926927822b6c11a800905320af43748059041604e495182b9039a070426c807d01f9005e00891af0dd20f5c004917312fe259c4eb82d10bb6477a00ac0831032032a008c0170012004400e80ee8023002400b866f235a201c80f8595202a00447b48fe9059e00247b18ff5130204e40e380512046011c00a82ba8023002400b91ad100e165480a8693203e0edc337801f1fea3da460b8139059e1c4457a81c700a2011c008401f8012005c97691ac803b0b0c0af401780d6002400e899b2172201c2ca866b002e26847b1815f2092265c077899d1fd2010200ec01713421a4c00e80530bde00242578962803b25e4004901510321c148fb8994802f002490b88070b2a)) (q (ReplayFast.packedGroup 3 0x4400080050026003c00a812f13a5003e0088001001e001200ac013001626540088001000a00243318ae91ec620344e687c5097d004e0088001000a1a1c8b98008801700240088001000a002c5328011001e008c006400f801203bc91180da801b004400480ad0025002e00482c700290006008800100160a64163826b008a00340bd80be8017007400880010012002c0078017003e1fd440687550042276c213885524360a24211402180120044005800f14b9007e0048a2b0582008200ec0110002153c03f400180220024005801d003e127c000807f005e01ac027815b00e60094046821507620b7c1c482bb024e) (q (ReplayFast.packedGroup 1 0x4400080050026006400580070092281c344850d003600fc07789a513b60024119812c8027002c00480110002001400989db134a28bc57440138012) (ReplayFast.packedGroup 0 0x6004400980070002008c007400180220004002800d000f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28351 : (runProg 6 (evenMask 217) (s28351,get4 s28351 0) p28351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h45 h46 h47 h64 h78 h79 h86 h91 h93 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have good : Claims4 f s28351 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3862,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1160,(R (R Z5047 u15 15) u79 79),Z1160,Z1160⟩,⟨Z2060,Z6362,Z2060,Z2060⟩,⟨(R u117 Z2833 117),(R (R Z7287 u46 46) u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u14 Z237 14),(R Z4178 u86 86),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u27 Z1349 27),Z5280,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2242,Z6755,Z2242,Z2242⟩,⟨(R u121 Z2981 121),(R (R Z7521 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4567 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1692 65),Z5706,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2502,(R Z6914 u47 47),Z2502,Z2502⟩,⟨Z3317,(R Z7750 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z914,(R (R Z4928 u15 15) u79 79),Z914,Z914⟩,⟨(R Z1945 u46 46),Z5872,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2700,Z7098,Z2700,Z2700⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3970,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1208 u32 32),(R Z5076 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2082,Z6494,Z2082,Z2082⟩,⟨Z2891,(R (R Z7352 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R Z329 u79 79),Z4246,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 Z1439 96),Z5356,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2275,Z6788,Z2275,Z2275⟩,⟨(R u121 Z3036 121),(R Z7584 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4612,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1764 u106 106),(R Z5772 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2583,Z6980,Z2583,Z2583⟩,⟨Z3412,(R Z7800 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4949 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1966,Z6030,Z1966,Z1966⟩,⟨(R u53 Z2722 53),Z7129,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4085 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1290,(R (R Z5156 u86 86) u106 106),Z1290,Z1290⟩,⟨(R Z2157 u46 46),(R Z6642 u47 47),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2921 57),Z7414,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4303,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1518,Z5397,Z1518,Z1518⟩,⟨(R (R Z2395 u106 106) u109 109),Z6821,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3094,Z7635,Z3094,Z3094⟩⟩,⟨⟨(R u14 Z655 14),Z4690,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u4 Z1827 4),Z5804,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2639,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2639,Z2639⟩,⟨Z3531,(R (R Z7836 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z1023,(R (R Z5006 u15 15) u79 79),Z1023,Z1023⟩,⟨(R Z2001 u47 47),(R Z6153 u46 46),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2747 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4116 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1326,(R Z5192 u86 86),Z1326,Z1326⟩,⟨Z2220,(R Z6728 u47 47),Z2220,Z2220⟩,⟨Z2946,(R (R Z7483 u46 46) u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z422 65),Z4509,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1637 96),Z5417,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2454,Z6861,Z2454,Z2454⟩,⟨(R (R Z3206 u125 125) u128 128),Z7688,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4904 u15 15) u79 79) u86 86),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1864 68),Z5851,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2671,(R (R Z7067 u64 64) u128 128),Z2671,Z2671⟩,Z3582⟩,⟨⟨Z1099,(R (R Z5024 u15 15) u79 79),Z1099,Z1099⟩,⟨Z2027,Z6274,Z2027,Z2027⟩,⟨(R u117 Z2781 117),(R Z7223 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1167,(R (R Z5051 u15 15) u79 79),Z1167,Z1167⟩,⟨Z2065,Z6402,Z2065,Z2065⟩,⟨(R u117 Z2843 117),Z7295,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z251,(R Z4187 u86 86),Z251,Z251⟩,⟨Z1394,Z5284,Z1394,Z1394⟩,⟨Z2248,Z6767,Z2248,Z2248⟩,⟨(R u57 Z3001 57),(R Z7542 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4574 u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1706,(R Z5716 u106 106),Z1706,Z1706⟩,⟨(R Z2506 u128 128),Z6934,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3337,(R Z7764 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u27 Z935 27),(R (R Z4933 u15 15) u79 79),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1949 u46 46),Z5966,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2705,(R (R Z7106 u64 64) u128 128),Z2705,Z2705⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4056 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1218,(R Z5086 u86 86),Z1218,Z1218⟩,⟨(R u57 Z2091 57),Z6526,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2898,(R (R Z7361 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z334,Z4252,Z334,Z334⟩,⟨(R u93 Z1476 93),Z5371,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2287,Z6793,Z2287,Z2287⟩,⟨Z3052,(R Z7593 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z581 68),Z4658,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1789,(R Z5778 u106 106),Z1789,Z1789⟩,⟨Z2602,Z6999,Z2602,Z2602⟩,⟨Z3424,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1970,Z6078,Z1970,Z1970⟩,⟨(R u53 Z2728 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4096 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1300,(R Z5163 u86 86),Z1300,Z1300⟩,⟨(R Z2161 u46 46),Z6666,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7433 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z372 68),Z4470,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5402,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6831,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3101 u128 128),(R (R Z7651 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u14 Z663 14),Z4698,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u4 Z1836 4),Z5809,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,Z7038,Z2649,Z2649⟩,⟨Z3540,(R (R Z7842 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u117 Z1065 117),(R (R Z5010 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2009,Z6174,Z2009,Z2009⟩,⟨Z2753,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2753,Z2753⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4120 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1331,Z5206,Z1331,Z1331⟩,⟨Z2224,Z6735,Z2224,Z2224⟩,⟨(R u57 Z2950 57),(R (R Z7488 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4515 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1644 96),(R Z5665 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6877 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3211,(R (R Z7704 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4912 u15 15) u79 79) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5858,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2678,Z7073,Z2678,Z2678⟩,Z3613⟩,⟨⟨Z1129,(R (R Z5028 u15 15) u79 79),Z1129,Z1129⟩,⟨Z2032,Z6294,Z2032,Z2032⟩,⟨(R u117 Z2787 117),(R Z7244 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1179,(R (R Z5055 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2072,Z6425,Z2072,Z2072⟩,⟨(R u117 Z2847 117),(R Z7303 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4209,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u27 Z1404 27),Z5301,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2259,Z6774,Z2259,Z2259⟩,⟨(R u57 Z3011 57),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4582 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1734,Z5751,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6957,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3353,(R Z7779 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4940 u15 15) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1955,Z5986,Z1955,Z1955⟩,⟨Z2710,(R (R Z7117 u64 64) u128 128),Z2710,Z2710⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4074 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1235,(R Z5134 u86 86),Z1235,Z1235⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z6553 u46 46),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R Z2907 u128 128),(R Z7385 u47 47),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z4289,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u93 Z1487 93),(R Z5376 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2292 u106 106),(R Z6803 u47 47),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3075 u64 64),(R (R Z7604 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4678,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1808,(R Z5785 u106 106),Z1808,Z1808⟩,⟨Z2609,(R (R Z7008 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3456,(R Z7824 u47 47),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4997 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1974,Z6114,Z1974,Z1974⟩,⟨(R (R u53 Z2736 53) u61 61),Z7145,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4104 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1310,(R Z5177 u86 86),Z1310,Z1310⟩,⟨Z2198,(R (R Z6686 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u121 Z2934 121),Z7445,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4489,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1571 27),Z5407,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2435,Z6839,Z2435,Z2435⟩,⟨Z3158,(R Z7663 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4708,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u68 Z1851 68),Z5814,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2661,(R (R Z7052 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3563,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨Z1087,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1087,Z1087⟩,⟨Z2014,Z6226,Z2014,Z2014⟩,⟨(R u53 Z2757 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4142 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1338,Z5252,Z1338,Z1338⟩,⟨Z2233,Z6739,Z2233,Z2233⟩,⟨(R u57 Z2954 57),Z7501,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z459 14),Z4549,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5679,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2485,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2485,Z2485⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7727 u46 46) u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z873,(R (R (R Z4917 u15 15) u79 79) u86 86),Z873,Z873⟩,⟨(R u117 Z1907 117),Z5862,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2684,(R Z7079 u47 47),Z2684,Z2684⟩,Z3635⟩,⟨⟨Z1135,(R (R Z5039 u15 15) u79 79),Z1135,Z1135⟩,⟨Z2046,Z6326,Z2046,Z2046⟩,⟨(R u53 Z2809 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1183,(R Z5064 u86 86),Z1183,Z1183⟩,⟨Z2078,Z6469,Z2078,Z2078⟩,⟨Z2878,Z7333,Z2878,Z2878⟩⟩,⟨⟨Z304,Z4230,Z304,Z304⟩,⟨(R u96 Z1433 96),Z5309,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2267,Z6781,Z2267,Z2267⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7574 u46 46),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4604,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1760 u106 106),(R Z5760 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2560,Z6969,Z2560,Z2560⟩,⟨Z3373,(R (R Z7791 u46 46) u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4945 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1962,Z6010,Z1962,Z1962⟩,⟨Z2716,(R Z7124 u46 46),Z2716,Z2716⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4080 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1271 121),(R (R Z5148 u86 86) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2138,(R (R Z6566 u64 64) u128 128),Z2138,Z2138⟩,⟨(R Z2911 u128 128),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4298,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5381 u106 106),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6812,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3087,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z599,Z4682,Z599,Z599⟩,⟨Z1816,Z5797,Z1816,Z1816⟩,⟨Z2623,(R (R Z7021 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3489,(R Z7830 u47 47),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5001 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1984,Z6130,Z1984,Z1984⟩,⟨(R u117 Z2741 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4108 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1314,(R Z5185 u86 86),Z1314,Z1314⟩,⟨(R Z2215 u47 47),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2942 121),(R (R Z7460 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4498,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u93 Z1594 93),Z5411,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6851,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z7681 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4721,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1859 68),Z5841,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2667,Z7058,Z2667,Z2667⟩,Z3570⟩,⟨⟨Z1092,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1092,Z1092⟩,⟨Z2023,Z6250,Z2023,Z2023⟩,⟨(R u53 Z2761 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4166 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u27 Z1343 27),(R Z5270 u106 106),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2238,(R Z6745 u47 47),Z2238,Z2238⟩,⟨(R u121 Z2974 121),Z7512,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4555 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5694,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2493,(R Z6898 u47 47),Z2493,Z2493⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7738 u47 47),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z899,(R (R Z4921 u15 15) u79 79),Z899,Z899⟩,⟨Z1924,Z5867,Z1924,Z1924⟩,⟨Z2694,(R Z7091 u46 46),Z2694,Z2694⟩,Z3644⟩,⟨⟨Z1155,(R (R Z5043 u15 15) u79 79),Z1155,Z1155⟩,⟨Z2053,(R (R Z6346 u64 64) u128 128),Z2053,Z2053⟩,⟨(R u53 Z2819 53),(R Z7280 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1161,(R (R Z5048 u15 15) u79 79),Z1161,Z1161⟩,⟨Z2061,Z6366,Z2061,Z2061⟩,⟨(R u117 Z2834 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u14 Z242 14),(R Z4182 u86 86),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u27 Z1352 27),Z5281,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2243,(R (R Z6763 u64 64) u128 128),Z2243,Z2243⟩,⟨(R Z2998 u106 106),(R Z7528 u47 47),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z523,(R Z4570 u106 106),Z523,Z523⟩,⟨(R u65 Z1694 65),Z5707,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2503 u128 128),(R (R Z6916 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3321,(R (R Z7753 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4930 u15 15) u79 79),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1946 u46 46),Z5954,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2701,Z7099,Z2701,Z2701⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4050 u15 15) u79 79) u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 Z1213 96),(R (R Z5078 u86 86) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2083,Z6501,Z2083,Z2083⟩,⟨Z2892,(R Z7358 u46 46),Z2892,Z2892⟩⟩,⟨⟨Z330,Z4247,Z330,Z330⟩,⟨(R Z1444 u91 91),Z5359,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2276,(R Z6789 u46 46),Z2276,Z2276⟩,⟨(R u121 Z3037 121),(R (R Z7587 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4618,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1765,(R Z5773 u106 106),Z1765,Z1765⟩,⟨Z2585,(R (R Z6981 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3417,(R (R Z7802 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4950 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1967,Z6046,Z1967,Z1967⟩,⟨(R u53 Z2724 53),(R Z7133 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4086 u15 15) u79 79),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1291,(R Z5160 u86 86),Z1291,Z1291⟩,⟨(R Z2158 u46 46),Z6646,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2926 57),(R (R Z7422 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4306,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u14 Z1519 14),Z5398,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z6823,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3098,(R Z7639 u46 46),Z3098,Z3098⟩⟩,⟨⟨(R u14 Z657 14),Z4692,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u4 Z1828 4),Z5806,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2645,(R Z7034 u47 47),Z2645,Z2645⟩,⟨Z3534,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z5007 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2004,(R Z6154 u46 46),Z2004,Z2004⟩,⟨(R u117 Z2748 117),(R (R Z7167 u46 46) u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4117 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1328,Z5196,Z1328,Z1328⟩,⟨Z2221,Z6732,Z2221,Z2221⟩,⟨(R u57 Z2947 57),(R Z7484 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4510,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1638 96),(R Z5653 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2472,(R (R Z6862 u64 64) u128 128),Z2472,Z2472⟩,⟨(R (R Z3207 u125 125) u128 128),Z7689,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4905 u15 15) u79 79) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5852,Z1871,Z1871⟩,⟨Z2672,Z7069,Z2672,Z2672⟩,Z3583⟩,⟨⟨Z1100,(R (R Z5025 u15 15) u79 79),Z1100,Z1100⟩,⟨Z2028,(R Z6278 u46 46),Z2028,Z2028⟩,⟨(R u117 Z2782 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1172,(R (R Z5052 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2066,Z6410,Z2066,Z2066⟩,⟨(R u117 Z2844 117),Z7297,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z258,(R Z4188 u86 86),Z258,Z258⟩,⟨(R u27 Z1396 27),Z5292,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2254,Z6768,Z2254,Z2254⟩,⟨(R u57 Z3002 57),(R (R Z7556 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4577 u106 106),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6940,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z956,(R (R Z4934 u15 15) u79 79),Z956,Z956⟩,⟨(R Z1950 u46 46),Z5970,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2706,Z7112,Z2706,Z2706⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4057 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z1226 96),(R Z5087 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2093 57),(R (R Z6530 u64 64) u128 128),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2901,Z7365,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z335 4),Z4266,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u93 Z1479 93),Z5372,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R Z2289 u106 106),Z6795,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3072,(R (R Z7596 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z583 68),Z4670,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1797,(R Z5779 u106 106),Z1797,Z1797⟩,⟨Z2606,(R (R Z7000 u64 64) u128 128),Z2606,Z2606⟩,⟨Z3425,(R (R Z7817 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4993 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1971,(R (R Z6098 u64 64) u128 128),Z1971,Z1971⟩,⟨(R u53 Z2729 53),Z7140,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4097 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1302,(R Z5172 u86 86),Z1302,Z1302⟩,⟨(R Z2162 u46 46),(R (R Z6670 u64 64) u128 128),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2930 121),(R Z7440 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4473 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u93 Z1533 93),Z5403,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6833,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3102,(R Z7656 u46 46),Z3102,Z3102⟩⟩,⟨⟨(R u14 Z664 14),Z4702,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u4 Z1837 4),Z5810,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2658,Z7040,Z2658,Z2658⟩,⟨Z3545,(R (R Z7843 u46 46) u47 47),Z3545,Z3545⟩⟩,⟨⟨(R u117 (R u93 Z1067 93) 117),(R (R Z5011 u15 15) u79 79),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨Z2010,Z6194,Z2010,Z2010⟩,⟨(R u53 Z2754 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4122 u86 86),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1335,Z5207,Z1335,Z1335⟩,⟨Z2226,Z6736,Z2226,Z2226⟩,⟨(R u57 Z2951 57),Z7491,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4528,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1646 96),(R Z5668 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2481,(R (R Z6878 u46 46) u47 47),Z2481,Z2481⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7722 u64 64) u128 128),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4914 u15 15) u79 79) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5859,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨Z2679,Z7076,Z2679,Z2679⟩,Z3620⟩,⟨⟨Z1130,(R (R Z5036 u15 15) u79 79),Z1130,Z1130⟩,⟨Z2033,Z6302,Z2033,Z2033⟩,⟨Z2806,(R (R Z7247 u64 64) u128 128),Z2806,Z2806⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1180,(R (R Z5056 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2073,Z6442,Z2073,Z2073⟩,⟨(R u117 Z2848 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4213 u106 106),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R Z1420 u32 32),Z5302,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2261,(R Z6775 u46 46),Z2261,Z2261⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4586 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1736,Z5752,Z1736,Z1736⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3355,(R (R Z7786 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4941 u15 15) u79 79),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1957,Z5990,Z1957,Z1957⟩,⟨Z2713,Z7118,Z2713,Z2713⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4076 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5137 u86 86),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u121 Z2123 121),(R Z6554 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2908,(R (R Z7387 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z345 4),Z4290,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5377 u106 106),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2293,(R (R Z6805 u64 64) u128 128),Z2293,Z2293⟩,⟨Z3076,(R Z7615 u47 47),Z3076,Z3076⟩⟩,⟨⟨(R u68 Z590 68),Z4679,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1813,(R Z5786 u106 106),Z1813,Z1813⟩,⟨Z2610,Z7010,Z2610,Z2610⟩,⟨Z3469,(R (R Z7826 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4998 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1975,Z6122,Z1975,Z1975⟩,⟨(R u117 Z2737 117),(R Z7148 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4105 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1311,(R Z5179 u86 86),Z1311,Z1311⟩,⟨(R Z2210 u47 47),(R (R (R Z6697 u46 46) u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2936 121),(R Z7449 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z384,Z4490,Z384,Z384⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5408,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2444,(R Z6844 u46 46),Z2444,Z2444⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7672 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4714,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u68 Z1853 68),Z5815,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2663,Z7053,Z2663,Z2663⟩,⟨Z3564,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z1088,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1088,Z1088⟩,⟨Z2018,(R (R Z6230 u64 64) u128 128),Z2018,Z2018⟩,⟨(R u53 Z2758 53),Z7189,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4150 u86 86) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1339,Z5255,Z1339,Z1339⟩,⟨Z2234,Z6742,Z2234,Z2234⟩,⟨(R u57 Z2955 57),Z7506,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z464,Z4550,Z464,Z464⟩,⟨(R (R u96 Z1655 96) u128 128),Z5687,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2487,(R (R Z6883 u64 64) u128 128),Z2487,Z2487⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R (R Z7729 u46 46) u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z882,(R (R (R Z4918 u15 15) u79 79) u86 86),Z882,Z882⟩,⟨(R u117 Z1909 117),Z5864,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2690,(R (R Z7081 u64 64) u128 128),Z2690,Z2690⟩,Z3637⟩,⟨⟨Z1137,(R (R Z5040 u15 15) u79 79),Z1137,Z1137⟩,⟨Z2047,Z6330,Z2047,Z2047⟩,⟨(R u53 Z2810 53),(R Z7274 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1186,(R Z5066 u86 86),Z1186,Z1186⟩,⟨Z2079,Z6486,Z2079,Z2079⟩,⟨(R Z2880 u64 64),Z7338,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z310,Z4234,Z310,Z310⟩,⟨Z1435,Z5311,Z1435,Z1435⟩,⟨Z2268,Z6783,Z2268,Z2268⟩,⟨(R u121 Z3026 121),(R (R Z7577 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4606,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1761,(R Z5768 u106 106),Z1761,Z1761⟩,⟨Z2576,(R (R Z6970 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3382,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4946 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,(R Z6014 u46 46),Z1963,Z1963⟩,⟨Z2717,(R Z7125 u47 47),Z2717,Z2717⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5150 u86 86) u106 106),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2140,Z6594,Z2140,Z2140⟩,⟨(R u57 Z2914 57),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4299,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5386,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R Z6817 u64 64) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3088,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4683,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1817,Z5798,Z1817,Z1817⟩,⟨Z2634,(R (R Z7026 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3491,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1990,Z6142,Z1990,Z1990⟩,⟨(R u117 Z2742 117),(R Z7155 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4112 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1317,(R Z5186 u86 86),Z1317,Z1317⟩,⟨Z2216,(R (R Z6710 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u121 Z2943 121),(R (R Z7467 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4501,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1633 96),Z5412,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z6853 u47 47),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R (R Z3183 u46 46) u61 61),(R Z7683 u46 46),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u96 Z804 96),Z4722,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1860 68),Z5845,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2668,Z7062,Z2668,Z2668⟩,Z3574⟩,⟨⟨Z1093,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1093,Z1093⟩,⟨Z2024,Z6254,Z2024,Z2024⟩,⟨(R u53 Z2762 53),Z7205,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4170 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u27 Z1344 27),(R Z5273 u106 106),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2239,(R (R Z6747 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u121 Z2976 121),Z7514,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4564 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1659,Z5697,Z1659,Z1659⟩,⟨Z2495,Z6899,Z2495,Z2495⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7740 u64 64) u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z905,(R (R Z4925 u15 15) u79 79),Z905,Z905⟩,⟨Z1931,Z5868,Z1931,Z1931⟩,⟨Z2697,(R (R Z7094 u64 64) u128 128),Z2697,Z2697⟩,Z3647⟩,⟨⟨Z1156,(R (R Z5044 u15 15) u79 79),Z1156,Z1156⟩,⟨Z2056,Z6350,Z2056,Z2056⟩,⟨(R u53 Z2820 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1163,(R (R Z5049 u15 15) u79 79),Z1163,Z1163⟩,⟨Z2062,Z6394,Z2062,Z2062⟩,⟨(R u117 Z2835 117),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u14 Z243 14),(R Z4185 u86 86),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u27 Z1358 27),Z5282,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2245,Z6764,Z2245,Z2245⟩,⟨Z2999,(R (R Z7530 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4571 u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u65 Z1698 65),(R Z5708 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2504 u128 128),Z6927,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3331,(R (R Z7758 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z4931 u15 15) u79 79),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1947,Z5958,Z1947,Z1947⟩,⟨Z2703,Z7100,Z2703,Z2703⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4052 u15 15) u79 79) u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 Z1216 96),(R Z5079 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2086 57),Z6514,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2895,(R Z7359 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R Z332 u79 79),Z4249,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u93 Z1474 93),Z5362,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2278,(R Z6790 u47 47),Z2278,Z2278⟩,⟨(R u121 Z3039 121),Z7588,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4619,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1782,(R Z5775 u106 106),Z1782,Z1782⟩,⟨Z2598,Z6990,Z2598,Z2598⟩,⟨Z3420,(R Z7805 u47 47),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4951 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1968,Z6062,Z1968,Z1968⟩,⟨(R u53 Z2725 53),(R Z7134 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4088 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1296,(R Z5161 u86 86),Z1296,Z1296⟩,⟨(R Z2159 u46 46),(R (R Z6650 u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2927 57),Z7424,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4309,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u14 Z1520 14),Z5399,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6824,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3099 u128 128),(R (R Z7642 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u14 Z658 14),Z4694,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u4 Z1831 4),Z5807,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2646,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2646,Z2646⟩,⟨Z3536,(R Z7840 u47 47),Z3536,Z3536⟩⟩,⟨⟨(R u117 Z1062 117),(R (R Z5008 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2007,Z6162,Z2007,Z2007⟩,⟨(R u117 Z2751 117),(R Z7168 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4118 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1329,Z5201,Z1329,Z1329⟩,⟨Z2222,Z6733,Z2222,Z2222⟩,⟨(R u57 Z2948 57),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4513 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1640 96),Z5662,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6871 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7693 u46 46),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4909 u15 15) u79 79) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1874 53),Z5855,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2675,Z7071,Z2675,Z2675⟩,Z3585⟩,⟨⟨Z1101,(R (R Z5026 u15 15) u79 79),Z1101,Z1101⟩,⟨Z2029,Z6286,Z2029,Z2029⟩,⟨(R u117 Z2784 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1176,(R (R Z5053 u15 15) u79 79),Z1176,Z1176⟩,⟨Z2068,Z6418,Z2068,Z2068⟩,⟨(R u117 Z2845 117),Z7301,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4190,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u27 Z1398 27),Z5294,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2256,Z6769,Z2256,Z2256⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7558 u47 47),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z546,(R Z4578 u106 106),Z546,Z546⟩,⟨Z1726,Z5746,Z1726,Z1726⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6945 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4935 u15 15) u79 79),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1952,Z5974,Z1952,Z1952⟩,⟨Z2707,Z7113,Z2707,Z2707⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4058 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1228 96),(R Z5127 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6534,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨Z2904,(R (R Z7369 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z339 4),Z4269,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u93 Z1481 93),(R Z5373 u106 106),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2290 u106 106),Z6796,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3073 u64 64),Z7597,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4674,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1799,(R Z5782 u106 106),Z1799,Z1799⟩,⟨Z2607,(R Z7005 u46 46),Z2607,Z2607⟩,⟨Z3427,Z7821,Z3427,Z3427⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4995 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1972,Z6106,Z1972,Z1972⟩,⟨(R u53 Z2731 53),(R Z7142 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4100 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1305,(R Z5174 u86 86),Z1305,Z1305⟩,⟨Z2189,(R Z6678 u47 47),Z2189,Z2189⟩,⟨(R u121 Z2932 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4474 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1539 96),Z5404,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2432,(R Z6835 u46 46),Z2432,Z2432⟩,⟨(R Z3103 u128 128),(R (R Z7659 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u14 Z666 14),Z4706,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u4 Z1838 4),Z5812,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2659,Z7042,Z2659,Z2659⟩,⟨Z3548,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R u117 (R u93 Z1069 93) 117),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨Z2011,Z6206,Z2011,Z2011⟩,⟨(R u53 Z2755 53),Z7175,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4126 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1336,(R Z5248 u106 106),Z1336,Z1336⟩,⟨Z2228,Z6737,Z2228,Z2228⟩,⟨(R u57 Z2952 57),Z7492,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z440,Z4540,Z440,Z440⟩,⟨(R u96 Z1649 96),(R Z5669 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2482,(R Z6879 u46 46),Z2482,Z2482⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7723 u46 46),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z859,(R (R (R Z4915 u15 15) u79 79) u86 86),Z859,Z859⟩,⟨(R u117 Z1900 117),Z5860,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2681,Z7077,Z2681,Z2681⟩,Z3632⟩,⟨⟨Z1132,(R (R Z5037 u15 15) u79 79),Z1132,Z1132⟩,⟨Z2038,Z6306,Z2038,Z2038⟩,⟨(R u53 Z2807 53),Z7248,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1181,(R Z5057 u86 86),Z1181,Z1181⟩,⟨Z2076,(R (R Z6446 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2859,Z7323,Z2859,Z2859⟩⟩,⟨⟨(R Z302 u15 15),(R Z4214 u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1431 96),Z5303,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2264,(R (R Z6778 u64 64) u128 128),Z2264,Z2264⟩,⟨(R u57 Z3013 57),(R (R Z7566 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4599,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1744,(R Z5755 u106 106),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6965,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3357,(R Z7787 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z4942 u15 15) u79 79) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1959,Z6002,Z1959,Z1959⟩,⟨Z2714,Z7119,Z2714,Z2714⟩,Z3708⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4077 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5138 u86 86) u106 106),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2125 121),Z6562,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2909 u128 128),(R (R Z7392 u46 46) u47 47),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4291,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5378 u106 106),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2294 u106 106),Z6808,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3078 u64 64),Z7618,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4680,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1814,(R Z5787 u106 106),Z1814,Z1814⟩,⟨Z2611,(R Z7013 u47 47),Z2611,Z2611⟩,⟨Z3471,(R (R Z7827 u46 46) u47 47),Z3471,Z3471⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4999 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1976,Z6126,Z1976,Z1976⟩,⟨(R u117 Z2738 117),(R Z7149 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4106 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1312,(R Z5182 u86 86),Z1312,Z1312⟩,⟨(R Z2212 u47 47),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2937 121),(R Z7450 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4494,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5409,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R Z2448 u109 109),(R Z6845 u47 47),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7674 u46 46),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z758,Z4717,Z758,Z758⟩,⟨(R u68 Z1854 68),Z5816,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2665,Z7055,Z2665,Z2665⟩,⟨Z3566,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z1090,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1090,Z1090⟩,⟨Z2020,Z6234,Z2020,Z2020⟩,⟨(R u53 Z2759 53),Z7191,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4151 u86 86) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1340,Z5267,Z1340,Z1340⟩,⟨Z2236,Z6743,Z2236,Z2236⟩,⟨(R u57 Z2956 57),(R Z7508 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z469,Z4551,Z469,Z469⟩,⟨(R (R u96 Z1656 96) u128 128),Z5689,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2489,Z6895,Z2489,Z2489⟩,⟨Z3256,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨Z885,(R (R (R Z4919 u15 15) u79 79) u86 86),Z885,Z885⟩,⟨(R u117 Z1913 117),Z5865,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2691,Z7085,Z2691,Z2691⟩,Z3641⟩,⟨⟨Z1146,(R (R Z5041 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2050,(R Z6334 u46 46),Z2050,Z2050⟩,⟨(R u53 Z2817 53),(R Z7275 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1198,(R Z5071 u86 86),Z1198,Z1198⟩,⟨Z2080,(R (R Z6490 u64 64) u128 128),Z2080,Z2080⟩,⟨(R Z2881 u64 64),(R (R Z7342 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z317,Z4238,Z317,Z317⟩,⟨Z1436,Z5312,Z1436,Z1436⟩,⟨Z2273,Z6784,Z2273,Z2273⟩,⟨(R u121 Z3027 121),Z7578,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4608,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1762 u106 106),(R Z5769 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2581,Z6976,Z2581,Z2581⟩,⟨Z3385,(R (R Z7796 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4947 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1964,Z6022,Z1964,Z1964⟩,⟨Z2718,(R (R Z7127 u64 64) u128 128),Z2718,Z2718⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5153 u86 86) u106 106),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2145,(R (R Z6598 u64 64) u128 128),Z2145,Z2145⟩,⟨(R u57 Z2917 57),(R (R Z7397 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4301,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1500,Z5388,Z1500,Z1500⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6818,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3092,(R (R Z7632 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u14 Z653 14),Z4686,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u4 Z1822 4),Z5802,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,(R Z7028 u47 47),Z2635,Z2635⟩,⟨Z3527,(R (R Z7832 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5003 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1998 u47 47),Z6146,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2744 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4113 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1319,(R Z5189 u86 86),Z1319,Z1319⟩,⟨Z2217,Z6725,Z2217,Z2217⟩,⟨(R u121 Z2944 121),(R (R Z7478 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4502,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1634 96),Z5414,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2452 u79 79),(R (R Z6855 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3203,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4726,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1862 68),Z5848,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2669,Z7063,Z2669,Z2669⟩,Z3575⟩,⟨⟨Z1097,(R (R Z5022 u15 15) u79 79),Z1097,Z1097⟩,⟨Z2025,Z6266,Z2025,Z2025⟩,⟨(R u53 Z2763 53),(R (R Z7214 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4174 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u27 Z1346 27),(R Z5274 u106 106),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2240,Z6751,Z2240,Z2240⟩,⟨(R u121 Z2977 121),Z7517,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4565 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u1 Z1663 1),Z5701,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,(R (R Z6900 u64 64) u128 128),Z2498,Z2498⟩,⟨(R (R Z3261 u125 125) u128 128),Z7746,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4926 u15 15) u79 79),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1937,Z5869,Z1937,Z1937⟩,⟨Z2698,Z7096,Z2698,Z2698⟩,Z3651⟩,⟨⟨Z1157,(R (R Z5045 u15 15) u79 79),Z1157,Z1157⟩,⟨Z2058,Z6354,Z2058,Z2058⟩,⟨(R u53 Z2821 53),(R Z7283 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1165,(R (R Z5050 u15 15) u79 79),Z1165,Z1165⟩,⟨Z2064,(R (R Z6398 u64 64) u128 128),Z2064,Z2064⟩,⟨(R u117 Z2836 117),Z7294,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4186 u86 86),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u27 Z1363 27),Z5283,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2247,Z6766,Z2247,Z2247⟩,⟨(R u57 Z3000 57),(R (R Z7538 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4573 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1700 65),(R Z5710 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2505 u128 128),(R Z6929 u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3333,(R (R Z7762 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z917,(R (R Z4932 u15 15) u79 79),Z917,Z917⟩,⟨(R Z1948 u46 46),Z5962,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2704,(R Z7103 u46 46),Z2704,Z2704⟩,Z3682⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4053 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 Z1217 96),(R Z5081 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z6517 u46 46),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨Z2897,Z7360,Z2897,Z2897⟩⟩,⟨⟨(R Z333 u79 79),Z4250,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u93 Z1475 93),Z5366,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2285,(R (R Z6792 u64 64) u128 128),Z2285,Z2285⟩,⟨(R Z3050 u91 91),Z7589,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u68 Z580 68),Z4652,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1787,(R Z5776 u106 106),Z1787,Z1787⟩,⟨Z2599,(R (R Z6991 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3422,(R (R Z7811 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4991 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1969,Z6077,Z1969,Z1969⟩,⟨(R u53 Z2726 53),Z7135,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4095 u15 15) u79 79),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1299,(R Z5162 u86 86),Z1299,Z1299⟩,⟨Z2160,Z6654,Z2160,Z2160⟩,⟨(R u57 Z2928 57),Z7428,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4310,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5401,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6828 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3100 u128 128),(R Z7649 u47 47),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u14 Z660 14),Z4696,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u4 Z1833 4),Z5808,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2648,(R (R Z7036 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3539,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R u117 (R u93 Z1064 93) 117),(R (R Z5009 u15 15) u79 79),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨Z2008,(R (R Z6166 u64 64) u128 128),Z2008,Z2008⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4119 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1330,Z5204,Z1330,Z1330⟩,⟨Z2223,Z6734,Z2223,Z2223⟩,⟨(R u57 Z2949 57),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4514 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1643 96),(R Z5663 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6873 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3209 u125 125),(R (R Z7696 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5856,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2677,Z7072,Z2677,Z2677⟩,Z3586⟩,⟨⟨Z1102,(R (R Z5027 u15 15) u79 79),Z1102,Z1102⟩,⟨Z2030,(R (R Z6290 u64 64) u128 128),Z2030,Z2030⟩,⟨(R u117 Z2785 117),Z7238,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1177,(R (R Z5054 u15 15) u79 79),Z1177,Z1177⟩,⟨Z2070,Z6422,Z2070,Z2070⟩,⟨(R u117 Z2846 117),Z7302,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z277 u86 86),Z4206,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u27 Z1403 27),Z5296,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2258,Z6773,Z2258,Z2258⟩,⟨(R u57 Z3010 57),(R (R Z7560 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4579 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1729,Z5749,Z1729,Z1729⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6953,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3352,(R (R Z7768 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z966,(R (R Z4936 u15 15) u79 79),Z966,Z966⟩,⟨Z1954,Z5978,Z1954,Z1954⟩,⟨Z2709,(R Z7114 u46 46),Z2709,Z2709⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4060 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1231 u86 86),(R Z5131 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u57 Z2097 57),Z6542,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2906 u128 128),(R Z7373 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4274 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u93 Z1485 93),(R Z5375 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2291 u106 106),Z6800,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3074 u64 64),(R Z7601 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4676,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1802,(R Z5783 u106 106),Z1802,Z1802⟩,⟨Z2608,Z7007,Z2608,Z2608⟩,⟨Z3451,(R (R Z7822 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4996 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1973,Z6110,Z1973,Z1973⟩,⟨(R u53 Z2735 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4101 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1308,(R Z5176 u86 86),Z1308,Z1308⟩,⟨Z2191,Z6682,Z2191,Z2191⟩,⟨(R u121 Z2933 121),Z7444,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4478,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1553,Z5405,Z1553,Z1553⟩,⟨Z2433,(R (R Z6838 u64 64) u128 128),Z2433,Z2433⟩,⟨(R Z3104 u128 128),Z7661,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u14 Z669 14),Z4707,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u68 Z1848 68),Z5813,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2660,Z7044,Z2660,Z2660⟩,⟨Z3550,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z1077,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1077,Z1077⟩,⟨Z2012,(R Z6222 u47 47),Z2012,Z2012⟩,⟨(R u53 Z2756 53),Z7179,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4141 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1337,Z5251,Z1337,Z1337⟩,⟨Z2232,Z6738,Z2232,Z2232⟩,⟨(R u57 Z2953 57),(R (R Z7500 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z452 14),Z4546,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u96 Z1653 96),(R Z5671 u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2484,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2484,Z2484⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7726 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z864,(R (R (R Z4916 u15 15) u79 79) u86 86),Z864,Z864⟩,⟨(R u117 Z1903 117),Z5861,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2683,(R Z7078 u46 46),Z2683,Z2683⟩,Z3633⟩,⟨⟨Z1134,(R (R Z5038 u15 15) u79 79),Z1134,Z1134⟩,⟨Z2044,Z6310,Z2044,Z2044⟩,⟨(R u53 Z2808 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1182,(R Z5062 u86 86),Z1182,Z1182⟩,⟨Z2077,Z6454,Z2077,Z2077⟩,⟨Z2871,(R (R Z7331 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R Z303 u15 15),Z4228,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1432 96),Z5306,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2266,Z6780,Z2266,Z2266⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7569,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4600,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1750,(R Z5757 u106 106),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6967 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3359,(R (R Z7790 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z970,(R (R Z4943 u15 15) u79 79),Z970,Z970⟩,⟨Z1961,Z6006,Z1961,Z1961⟩,⟨Z2715,Z7120,Z2715,Z2715⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4078 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1270 121),(R Z5147 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z6565 u64 64) u128 128),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R Z2910 u128 128),(R Z7393 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4294,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5379 u106 106),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6809,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3086,(R (R Z7627 u46 46) u47 47),Z3086,Z3086⟩⟩,⟨⟨Z595,Z4681,Z595,Z595⟩,⟨Z1815,(R Z5788 u106 106),Z1815,Z1815⟩,⟨Z2613,(R (R Z7015 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3472,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5000 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1977,Z6129,Z1977,Z1977⟩,⟨(R u117 Z2740 117),Z7150,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4107 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1313,(R Z5184 u86 86),Z1313,Z1313⟩,⟨Z2213,(R Z6702 u47 47),Z2213,Z2213⟩,⟨(R u121 Z2938 121),(R (R Z7452 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4497,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1588 96),Z5410,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z6847 u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7677 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4718,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1857 68),Z5839,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2666,Z7057,Z2666,Z2666⟩,Z3568⟩,⟨⟨Z1091,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1091,Z1091⟩,⟨Z2021,Z6238,Z2021,Z2021⟩,⟨(R u53 Z2760 53),Z7193,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4164 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u27 Z1342 27),(R Z5268 u106 106),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2237,(R Z6744 u46 46),Z2237,Z2237⟩,⟨(R u121 Z2973 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4554 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5691,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2491,Z6896,Z2491,Z2491⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7737 u46 46),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z888,(R (R (R Z4920 u15 15) u79 79) u86 86),Z888,Z888⟩,⟨(R Z1919 u109 109),Z5866,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2693,Z7087,Z2693,Z2693⟩,Z3642⟩,⟨⟨Z1151,(R (R Z5042 u15 15) u79 79),Z1151,Z1151⟩,⟨Z2052,Z6342,Z2052,Z2052⟩,⟨(R u53 Z2818 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1207 u32 32),(R Z5072 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2081,Z6493,Z2081,Z2081⟩,⟨(R Z2883 u64 64),(R Z7349 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z328 u79 79),Z4242,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1438 96),(R Z5353 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2274,Z6787,Z2274,Z2274⟩,⟨(R u121 Z3028 121),Z7579,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4609,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1763 u106 106),(R Z5770 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2582,(R Z6978 u46 46),Z2582,Z2582⟩,⟨Z3386,(R Z7799 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4948 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1965,(R (R Z6026 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u53 Z2721 53),Z7128,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1288,(R (R Z5154 u86 86) u106 106),Z1288,Z1288⟩,⟨Z2151,(R (R Z6626 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u57 Z2920 57),(R (R Z7410 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4302,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u14 Z1517 14),Z5389,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2388,Z6819,Z2388,Z2388⟩,⟨Z3093,Z7633,Z3093,Z3093⟩⟩,⟨⟨(R u14 Z654 14),Z4689,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u4 Z1825 4),Z5803,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2637,(R (R Z7030 u64 64) u128 128),Z2637,Z2637⟩,⟨Z3530,(R Z7834 u47 47),Z3530,Z3530⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z5005 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2000,Z6150,Z2000,Z2000⟩,⟨(R u117 Z2745 117),(R Z7160 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4114 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1325,(R Z5191 u86 86),Z1325,Z1325⟩,⟨Z2219,Z6726,Z2219,Z2219⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7482 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4506,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1635 96),Z5416,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z6859 u46 46),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R (R Z7686 u47 47) u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4730,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1863 68),Z5849,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2670,(R Z7064 u46 46),Z2670,Z2670⟩,Z3577⟩,⟨⟨Z1098,(R (R Z5023 u15 15) u79 79),Z1098,Z1098⟩,⟨Z2026,Z6270,Z2026,Z2026⟩,⟨(R u117 Z2780 117),Z7217,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3823⟩⟩,⟨⟨⟨Z228,(R Z4177 u86 86),Z228,Z228⟩,⟨(R u27 Z1347 27),(R Z5276 u106 106),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2241,Z6754,Z2241,Z2241⟩,⟨(R u121 Z2979 121),(R Z7518 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4566 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u65 Z1689 65),Z5704,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2501 u128 128),Z6910,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R Z3263 u125 125),(R (R Z7747 u64 64) u128 128),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z4927 u15 15) u79 79) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1943,Z5871,Z1943,Z1943⟩,⟨Z2699,Z7097,Z2699,Z2699⟩,Z3671⟩,⟨⟨Z1158,(R (R Z5046 u15 15) u79 79),Z1158,Z1158⟩,⟨Z2059,Z6358,Z2059,Z2059⟩,⟨(R u53 Z2822 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28351 ok28351)
