import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s11924 : Store4 := (node (node (node (node (node (lf 155659) (lf 5973352521) (lf 117656670355508) (lf 103363488432140)) (node (lf 5435957261) (lf 522465940991410196) (lf 8456142876) (lf 1044913185855356942)) (node (lf 17044242358287) (lf 15638257893) (lf 86869875228702) (lf 120958090608662)) (node (lf 8707709976289488486564) (lf 3162383) (lf 1026938369496236090) (lf 936852087592583204))) (node (node (lf 188423) (lf 1663171) (lf 1035940073407561804) (lf 103363488710668)) (node (lf 46732801155093) (lf 14564384921) (lf 119855223881756) (lf 720657307998093332)) (node (lf 53328528777241) (lf 7584194637) (lf 981880382318657582) (lf 846764701210902554)) (node (lf 11879702701) (lf 3277113) (lf 112158642438220) (lf 14899707966))) (node (node (lf 9597722763) (lf 8707854109071898132620) (lf 7516979207) (lf 7231790287708884205582)) (node (lf 3825475609) (lf 1810636) (lf 783713203023888414) (lf 120956211626004)) (node (lf 1384489) (lf 1958063) (lf 963865986225324078) (lf 936833390257618970)) (node (lf 34638576082975) (lf 3219847) (lf 8456634452) (lf 34638576082975))) (node (node (lf 918828891648401540) (lf 1071978771065127054) (lf 1035914782559158300) (lf 7674539167076483022862)) (node (lf 10604470410) (lf 4280131069392286416932) (lf 86869874786334) (lf 792718200033984534)) (node (lf 11611234443) (lf 7986798679) (lf 981902372551442484) (lf 122058408460320)) (node (lf 97926681079912863791333380) (lf 783720902088310828) (lf 126452293828710) (lf 97926681079912863791333380)))) (node (node (node (lf 1597579) (lf 15638012103) (lf 8926511156) (lf 7674539165976971395084)) (node (lf 9731956877) (lf 531473140380483606) (lf 7516667932) (lf 720657306387398676)) (node (lf 144132232251097102) (lf 909355) (lf 94566456393772) (lf 14765490198)) (node (lf 8707709976289488437388) (lf 3277077) (lf 119853210615866) (lf 120958090674224))) (node (node (lf 1253509) (lf 1679437) (lf 126452763508820) (lf 936852085981970444)) (node (lf 1220740) (lf 6107578394) (lf 125352782102556) (lf 990879888884105236)) (node (lf 10805829777) (lf 892973) (lf 95665028284462) (lf 990879889286758426)) (node (lf 31339638464533) (lf 3293509) (lf 981896877409255500) (lf 122060287737944))) (node (node (lf 10403045515) (lf 14966988999) (lf 125353251962980) (lf 792711602964185102)) (node (lf 14563877013) (lf 14967038111) (lf 783713205037154334) (lf 972880883537870868)) (node (lf 3825606697) (lf 508967238280806448) (lf 1026916379263762478) (lf 990906277566218266)) (node (lf 1548465) (lf 8925954076) (lf 981902374027870294) (lf 1548465))) (node (node (lf 9961448981879765196806) (lf 62128917192777) (lf 94566456066076) (lf 6493974567954688507918)) (node (lf 18143888236557) (lf 1062977070777794724) (lf 86868935475230) (lf 972862187813158934)) (node (lf 24741897609229) (lf 69826908110910) (lf 8456503348) (lf 990906277968871456)) (node (lf 1630279) (lf 95661404307461) (lf 5903597691702104670220) (lf 1630279)))) (node (node (node (lf 172037) (lf 1663051) (lf 125353251864634) (lf 720652909951582220)) (node (lf 14026940557) (lf 14497276102) (lf 6443139100) (lf 6051225691885624573972)) (node (lf 122606218076303) (lf 1941707) (lf 981879285223211052) (lf 14764458006)) (node (lf 1071953480082866318) (lf 3277079) (lf 126450683084858) (lf 990906279042613296))) (node (node (lf 1384593) (lf 114912724082829) (lf 981902375437156438) (lf 120955674804236)) (node (lf 1253401) (lf 122060556427466) (lf 6420241643651337650206) (lf 990882087907393556)) (node (lf 55528894341157) (lf 15906480301) (lf 918829989951537198) (lf 792718200973688858)) (node (lf 1405154423310975000) (lf 3244369) (lf 119854284357716) (lf 120960775290942))) (node (node (lf 7453250302387237781643) (lf 14966988943) (lf 8926511216) (lf 936826793187524622)) (node (lf 32437673631771) (lf 6510280736) (lf 86869874737182) (lf 7674728321559367811092)) (node (lf 1908905) (lf 958565) (lf 1035923579323858990) (lf 990888685782564896)) (node (lf 4765294659) (lf 8926511132) (lf 117656200675414) (lf 4765294659))) (node (node (lf 11745353871) (lf 114912656949392) (lf 1035923578652311580) (lf 792711603903922190)) (node (lf 15944663597068) (lf 531485236082262086) (lf 8486484145493424947230) (lf 87964688580630)) (node (lf 486413501586505740) (lf 3195139) (lf 112157702848570) (lf 792723698129174564)) (node (lf 14430036163) (lf 95666437783598) (lf 6051198665889813790732) (lf 14430036163)))) (node (node (node (lf 1220741) (lf 1679563) (lf 8926511162) (lf 846766899294666764)) (node (lf 7674638256168252850316) (lf 48934106603545) (lf 1035945568885194780) (lf 7969687075554907602964)) (node (lf 122056529404046) (lf 1663147) (lf 95665028235310) (lf 972886377069330454)) (node (lf 62125695672361) (lf 3178785) (lf 126451354222650) (lf 14765490232))) (node (node (lf 1646761) (lf 130306155323533) (lf 1035947769988956250) (lf 122060555780108)) (node (lf 5972893719) (lf 122060489179290) (lf 783713200071098398) (lf 7231916391796985692180)) (node (lf 1433769) (lf 8523735143) (lf 963865984212058158) (lf 936852086921494554)) (node (lf 4161232922) (lf 3309929) (lf 8456503380) (lf 4161232922))) (node (node (lf 112711552835723) (lf 1071978771065159878) (lf 86867055984668) (lf 5903651735997144842254)) (node (lf 50031738724379) (lf 1876069) (lf 86867861520414) (lf 990910675210141716)) (node (lf 3154485291) (lf 7852564533) (lf 6442926132) (lf 120957016932384)) (node (lf 1613893) (lf 86870344499230) (lf 125352782102624) (lf 1613893))) (node (node (lf 2214731791) (lf 522465940991524932) (lf 117653515960348) (lf 936852086116188174)) (node (lf 34636831121435) (lf 62129454227529) (lf 86869875097630) (lf 120957016735766)) (node (lf 130304007577741) (lf 3260681) (lf 7516880954) (lf 103365099323428)) (node (lf 5973286983) (lf 95666438012974) (lf 7231790286609372577804) (lf 5973286983))))) (node (node (node (node (lf 548875) (lf 13490512069) (lf 8926265396) (lf 120955674476556)) (node (lf 3288604689) (lf 1761367) (lf 117653516009500) (lf 990906276760911886)) (node (lf 34636696870935) (lf 15638257865) (lf 7895990184446622285868) (lf 12616925206)) (node (lf 8707655931444491223180) (lf 3244303) (lf 1035945568885194810) (lf 120958896865316))) (node (node (lf 581639) (lf 1794251) (lf 112159112429644) (lf 891789696731381772)) (node (lf 46732801187861) (lf 119311374549144) (lf 126450683084828) (lf 846764700808249364)) (node (lf 53328528777233) (lf 7584194605) (lf 95663954542638) (lf 720660606935629850)) (node (lf 11879686313) (lf 3309881) (lf 8043744298613848326220) (lf 120959568150598))) (node (node (lf 10403029131) (lf 8707854107422429315212) (lf 8456503301) (lf 990873291411587086)) (node (lf 5972959257) (lf 14967070935) (lf 8412499010814847860766) (lf 103364025630740)) (node (lf 3288670245) (lf 62129454063665) (lf 981880382721572910) (lf 972862187813453850)) (node (lf 69823216705583) (lf 95666437472263) (lf 981902372954128470) (lf 69823216705583))) (node (node (lf 81604190059559036492267526) (lf 1071978770662473870) (lf 86868935032860) (lf 7969687072256372719630)) (node (lf 14631026843) (lf 128108474179749) (lf 7896125284738862252062) (lf 103364427989014)) (node (lf 11745452171) (lf 1908953) (lf 119854284357684) (lf 120957016981536)) (node (lf 918844288368394372) (lf 94566925942828) (lf 666609717308719116) (lf 918844288368394372)))) (node (node (node (lf 13020250244) (lf 14564335817) (lf 112159112134714) (lf 7969687071156861091852)) (node (lf 10805715087) (lf 122610110881991) (lf 8456192028) (lf 81367618732052)) (node (lf 88521357615247) (lf 614443) (lf 8043744281021662281772) (lf 14899707926)) (node (lf 1433647) (lf 3162391) (lf 1035947767908483130) (lf 1044931877552980016))) (node (node (lf 1384581) (lf 44535388872717) (lf 8926396500) (lf 972880883000999948)) (node (lf 10256524826167014998022) (lf 6107512858) (lf 126451354222620) (lf 846766899831537684)) (node (lf 88521290481808) (lf 7315497005) (lf 95665967808558) (lf 999887088541499418)) (node (lf 63775432941604) (lf 3260743) (lf 112158642667596) (lf 14899970236))) (node (node (lf 11476787339) (lf 16040730823) (lf 125351842578439) (lf 103363622649870)) (node (lf 14563942553) (lf 122610177982622) (lf 86865311334430) (lf 120958896734228)) (node (lf 7046832169) (lf 958547) (lf 95665028595758) (lf 1044956070164627482)) (node (lf 1548449) (lf 117656670355484) (lf 981902374967394390) (lf 1548449))) (node (node (lf 10671497359) (lf 62128917192721) (lf 95661404307484) (lf 720654009865863182)) (node (lf 15944730714125) (lf 129757741613220) (lf 86869874999326) (lf 120956614033430)) (node (lf 26941055082509) (lf 8523792446) (lf 8456634420) (lf 990910676015448096)) (node (lf 12027664485213765386246) (lf 95666437570606) (lf 6493893502061884063756) (lf 12027664485213765386246)))) (node (node (node (lf 303109) (lf 6107537483) (lf 126452763508794) (lf 7674566187574735667212)) (node (lf 11879587985) (lf 14899929286) (lf 7516880924) (lf 6493947549655459119124)) (node (lf 87971601793166) (lf 1941675) (lf 94566456492076) (lf 14898675734)) (node (lf 1450033) (lf 3293463) (lf 7516979258) (lf 990910677089189936))) (node (node (lf 1646737) (lf 121510062301381) (lf 1035945570965700694) (lf 990900779068473356)) (node (lf 1677910037) (lf 122060556427418) (lf 774706001218994206) (lf 999889287162134548)) (node (lf 125905692598437) (lf 7584211047) (lf 95663954755630) (lf 990888685379911706)) (node (lf 171527639466008) (lf 3178841) (lf 119855223881812) (lf 14899970110))) (node (node (lf 1155085) (lf 14966939791) (lf 783713199668314140) (lf 972855590743359502)) (node (lf 50029859676187) (lf 6510215200) (lf 918821190502924318) (lf 990899680093700116)) (node (lf 15637749925) (lf 958549) (lf 1035923580263383086) (lf 999895885037305888)) (node (lf 5033730115) (lf 8455946247) (lf 119855223930970) (lf 5033730115))) (node (node (lf 783713206245908618) (lf 5839167571) (lf 95665028186140) (lf 990888684574605326)) (node (lf 1302559) (lf 130857454854342) (lf 981871588641816606) (lf 103364830691350)) (node (lf 97318390292621) (lf 3178761) (lf 112158642372666) (lf 846773497975144484)) (node (lf 15503777987) (lf 963865986695086126) (lf 6493920523659648335884) (lf 15503777987)))) (node (node (node (lf 1351813) (lf 13758980291) (lf 8456192007) (lf 846773496364531724)) (node (lf 1543675923) (lf 53332287332377) (lf 117655261069340) (lf 990876590349172756)) (node (lf 122056462254222) (lf 130857723052202) (lf 95665967759406) (lf 14899970070)) (node (lf 62125695672337) (lf 3244321) (lf 126452293746746) (lf 14899707960))) (node (node (lf 900812294652559492) (lf 8707854109071898132676) (lf 119855693824090) (lf 1044956069225103372)) (node (lf 2214797333) (lf 14832845004) (lf 783713200473751582) (lf 990888684977258516)) (node (lf 1892521) (lf 8523735087) (lf 8412679163596036030510) (lf 972880883940524058)) (node (lf 34088820228122) (lf 3285391) (lf 125352782102612) (lf 34088820228122))) (node (node (lf 112711552868493) (lf 999913480043151502) (lf 963857187447488540) (lf 6493947546356924235790)) (node (lf 50031738740763) (lf 57731139018789) (lf 1026907583170428958) (lf 122060555845652)) (node (lf 3959791659) (lf 7852433461) (lf 7516667956) (lf 122056528560160)) (node (lf 55531042021443) (lf 963857190602063902) (lf 126451354222688) (lf 55531042021443))) (node (node (lf 3288473615) (lf 396363501956268052) (lf 119852807651356) (lf 120958896685070)) (node (lf 18144022421519) (lf 62129454227497) (lf 1026907584915603486) (lf 122056528363542)) (node (lf 103915460010125) (lf 3293449) (lf 8456405050) (lf 120957285367844)) (node (lf 7047028807) (lf 95666438127662) (lf 7674512144379207122956) (lf 7047028807))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14027399367) (lf 126452763508788) (lf 6493947545257412608012)) (node (lf 5436088337) (lf 48934106488855) (lf 6442926108) (lf 990910674807488526)) (node (lf 34636696870927) (lf 15638241449) (lf 963864884029063212) (lf 12616974358)) (node (lf 8707709976289488486540) (lf 3260687) (lf 117655261069370) (lf 122058408493092))) (node (node (lf 79791760605869320014184452) (lf 1663115) (lf 112159112544332) (lf 120955674755084)) (node (lf 83418980732527781374738436) (lf 1794139) (lf 7516979228) (lf 7674566191972782178324)) (node (lf 10625756950164884619280) (lf 893029) (lf 1026916379263451182) (lf 7674566195271317061658)) (node (lf 11879686289) (lf 3350935) (lf 963882477960216652) (lf 120960239239248))) (node (node (lf 11476770955) (lf 8707854109071898083468) (lf 8926511200) (lf 693632409685639182)) (node (lf 5973155865) (lf 122610245099679) (lf 8486285987109820284958) (lf 882808890990297108)) (node (lf 3825541157) (lf 508967238281003088) (lf 981880383795314734) (lf 122056125956122)) (node (lf 69823216705567) (lf 86870344319004) (lf 8412697199984778100822) (lf 69823216705567))) (node (node (lf 9961376916589078724614) (lf 1712209) (lf 86869874556956) (lf 990876589946519566)) (node (lf 14631002250) (lf 129757943210180) (lf 918821193858514974) (lf 84666556301334)) (node (lf 1417261) (lf 1900760) (lf 119855223881780) (lf 122056528609312)) (node (lf 1026930679425286276) (lf 94566926499884) (lf 792714904921833492) (lf 1026930679425286276)))) (node (node (node (lf 1089541) (lf 15638077641) (lf 8926167098) (lf 990876589812301836)) (node (lf 10805715085) (lf 122060287959238) (lf 963882476215304220) (lf 103364025303060)) (node (lf 122606352326811) (lf 495455339215929386) (lf 963864885774172204) (lf 114354578505750)) (node (lf 34637904994319) (lf 3211543) (lf 119854284357690) (lf 120958896963632))) (node (node (lf 1646725) (lf 486432745389113412) (lf 8926511188) (lf 120958896668684)) (node (lf 84023517438318590189256710) (lf 50033282596890) (lf 126452293746716) (lf 738671706910261268)) (node (lf 1351717) (lf 15906676941) (lf 918829987132964910) (lf 846766900234190874)) (node (lf 63775432941588) (lf 3342663) (lf 117654187327572) (lf 127558114312296))) (node (node (lf 11476885643) (lf 14027382927) (lf 125353252077668) (lf 78069486501902)) (node (lf 118757994471572) (lf 53332287299617) (lf 1035914782559338526) (lf 122058408362004)) (node (lf 7046897705) (lf 974931) (lf 95665968119854) (lf 846766900636844064)) (node (lf 1450145) (lf 8926265372) (lf 1035945568885276758) (lf 1450145))) (node (node (lf 10671480971) (lf 12396716465226405969936) (lf 963865983540641820) (lf 990879888481452046)) (node (lf 18143888187405) (lf 4353927054535982596166) (lf 8486466131094915432478) (lf 122056125661206)) (node (lf 486415151055323172) (lf 8523726910) (lf 112155823800378) (lf 122060555943968)) (node (lf 12027736542807803314182) (lf 95661404307463) (lf 990869992742436876) (lf 12027736542807803314182)))) (node (node (node (lf 565253) (lf 6107521091) (lf 8926396474) (lf 7969714092754625363980)) (node (lf 14027071633) (lf 1777753) (lf 8456405020) (lf 693635710233821204)) (node (lf 122056529404058) (lf 1958091) (lf 95661404356654) (lf 127550328651798)) (node (lf 62125695688749) (lf 3326231) (lf 8456503354) (lf 12616974392))) (node (node (lf 1384601) (lf 130306960662733) (lf 117656670683222) (lf 990906276626694156)) (node (lf 2214797335) (lf 999920078253801626) (lf 8486276979910565527582) (lf 792714902036152340)) (node (lf 94569275629700) (lf 8523751535) (lf 95665028497454) (lf 103364428234778)) (node (lf 1405154423310975000) (lf 3227993) (lf 126450683084884) (lf 122060556337232))) (node (node (lf 42334217805837) (lf 14966907023) (lf 86865311154204) (lf 120955808694286)) (node (lf 32437539397651) (lf 827491) (lf 963857187447717918) (lf 990900779605344276)) (node (lf 15637815465) (lf 958517) (lf 95665968250926) (lf 103364830887968)) (node (lf 13356277955) (lf 774706006252159006) (lf 1035947768579670106) (lf 13356277955))) (node (node (lf 1187857) (lf 6107603027) (lf 95665967710236) (lf 103363622928398)) (node (lf 18144022454295) (lf 1908841) (lf 1035914782559698974) (lf 87965091233814)) (node (lf 103915460059301) (lf 3211529) (lf 6443139130) (lf 990888686051000356)) (node (lf 127008023044291) (lf 981880385204600878) (lf 666609714423037964) (lf 127008023044291)))) (node (node (node (lf 1613957) (lf 14698520779) (lf 963882479369502796) (lf 7674638245168773726220)) (node (lf 1812111379) (lf 12691792317210438467608) (lf 117656200593436) (lf 6051252713483388846100)) (node (lf 1318945) (lf 7584194661) (lf 95663149236270) (lf 6493974574551758274586)) (node (lf 11215841098488869093392) (lf 3309873) (lf 8456634426) (lf 114361826410558))) (node (node (lf 1006739467) (lf 8117504253868195217548) (lf 119855693938778) (lf 6051198666989325418510)) (node (lf 3825410069) (lf 1810650) (lf 7895990176750040891422) (lf 103364025581588)) (node (lf 1892527) (lf 1958119) (lf 8486466139891008454702) (lf 120958896783386)) (node (lf 3959767066) (lf 3252619) (lf 126451354222676) (lf 3959767066))) (node (node (lf 774698310208405636) (lf 1071971074081079438) (lf 981871586225405980) (lf 846761401870663694)) (node (lf 85232590831888008332066826) (lf 4280131071041755430980) (lf 1035914782559387678) (lf 1044956069761974292)) (node (lf 3959808043) (lf 8523800679) (lf 8456192052) (lf 103364830937120)) (node (lf 55531042054213) (lf 981871589111578654) (lf 126452293746784) (lf 55531042054213))) (node (node (lf 2214731789) (lf 522465940991524884) (lf 126450682724380) (lf 936826793187852302)) (node (lf 34636831121431) (lf 13282128667113555558440) (lf 1035914783230836766) (lf 103365904564246)) (node (lf 130304812884133) (lf 3326217) (lf 981902372551442490) (lf 1044925280483213348)) (node (lf 5436416069) (lf 95665967710215) (lf 7969660049559096819724) (lf 5436416069))))) (node (node (node (node (lf 1138821) (lf 14564270279) (lf 8926396468) (lf 693631312187310092)) (node (lf 5436219409) (lf 531473140380483654) (lf 126450682773532) (lf 122060555796494)) (node (lf 34636696838159) (lf 909387) (lf 963864884029112364) (lf 114361826410518)) (node (lf 8707709974640019669132) (lf 3293455) (lf 117656200593466) (lf 103365904629808))) (node (node (lf 1187973) (lf 14698504387) (lf 125353251864660) (lf 103363488759820)) (node (lf 10201768068) (lf 6107578442) (lf 8456503324) (lf 7969714097152671875092)) (node (lf 10805829785) (lf 7315693613) (lf 1035923578652409902) (lf 7969714100451206758426)) (node (lf 797232803100295312) (lf 3195205) (lf 963882478899740748) (lf 120960776110168))) (node (node (lf 13624254603) (lf 14966989003) (lf 8456503303) (lf 720654007852515342)) (node (lf 10805780629) (lf 14967070879) (lf 783713204097630238) (lf 936852086518841364)) (node (lf 7046766629) (lf 508967238281003056) (lf 981880384734838830) (lf 1044919782925123610)) (node (lf 69823216607263) (lf 95666437472284) (lf 8486484176279750525014) (lf 69823216607263))) (node (node (lf 9961448974183116652550) (lf 62128917192781) (lf 94565516541980) (lf 8559982882616152113166)) (node (lf 18143888236565) (lf 129757943210148) (lf 86867861733406) (lf 936833390257324054)) (node (lf 26941055131685) (lf 8523792494) (lf 7516979252) (lf 990900780410650656)) (node (lf 1026932878649892996) (lf 95666437521454) (lf 103364025933844) (lf 1026932878649892996)))) (node (node (node (lf 106501) (lf 15638143177) (lf 117656670355514) (lf 6493974566855176880140)) (node (lf 11879456909) (lf 14899937495) (lf 112158642372636) (lf 120956211347476)) (node (lf 122606352326799) (lf 1958125) (lf 963864886713696300) (lf 118753161887766)) (node (lf 16040452239) (lf 3227927) (lf 119855223881786) (lf 122058408591408))) (node (node (lf 1253521) (lf 486432745389113356) (lf 8456404999) (lf 122058408296460)) (node (lf 10256777031044749778950) (lf 122610379350171) (lf 8456634396) (lf 7969732111551181389844)) (node (lf 55528894275619) (lf 15906676909) (lf 7896125293534955274286) (lf 846773497304055834)) (node (lf 63775231475732) (lf 3342667) (lf 119853210615892) (lf 120960238354494))) (node (node (lf 13624369291) (lf 16040845521) (lf 126452763590758) (lf 891790796242731022)) (node (lf 1269787) (lf 6510280784) (lf 86868935213086) (lf 120956211675156)) (node (lf 1384613) (lf 64878971469906) (lf 1026916381008625710) (lf 7674638256163890004000)) (node (lf 12617908384) (lf 126452763508764) (lf 117655261151318) (lf 12617908384))) (node (node (lf 11745222795) (lf 14027432081) (lf 981880382318559260) (lf 846773496498749454)) (node (lf 17594132414484) (lf 531485236149411938) (lf 963857190132301854) (lf 1044919782924828694)) (node (lf 486415151055323148) (lf 69826908110910) (lf 963882476215304250) (lf 1044956070567280672)) (node (lf 15503794375) (lf 918829990421299246) (lf 5903624713299868942348) (lf 15503794375)))) (node (node (node (lf 1155205) (lf 12175256454401242972170) (lf 7516667911) (lf 990879888347234316)) (node (lf 14027202705) (lf 53332287348821) (lf 117654187327516) (lf 7674539170375017906196)) (node (lf 999887088878043278) (lf 1958059) (lf 963865983540690990) (lf 936857579513495574)) (node (lf 62125695688721) (lf 3326235) (lf 125352782102586) (lf 114361826410552))) (node (node (lf 1646745) (lf 121510062301325) (lf 119855693693018) (lf 990910674673270796)) (node (lf 3825410071) (lf 120960977551514) (lf 774706005782396958) (lf 846773496901402644)) (node (lf 125355601207428) (lf 7584210991) (lf 8043744282121173909550) (lf 103364428283930)) (node (lf 4161232938) (lf 3318163) (lf 7516979284) (lf 122060556402776))) (node (node (lf 81000834017446539126980612) (lf 16040845455) (lf 918821190502694940) (lf 1044913185855029262)) (node (lf 32437539397643) (lf 843875) (lf 981871586225635358) (lf 990906277163565076)) (node (lf 1400875) (lf 7852564565) (lf 117653516009524) (lf 972865486348288032)) (node (lf 111063963566275) (lf 783713205506916382) (lf 119855224062042) (lf 111063963566275))) (node (node (lf 1140973581) (lf 6107619411) (lf 5637570588) (lf 103363622977550)) (node (lf 18144022454287) (lf 62129454243941) (lf 86868935573534) (lf 891800691847462934)) (node (lf 103915460059277) (lf 3227913) (lf 126450682986554) (lf 8560081973902582349860)) (node (lf 15503909063) (lf 1026916381478387758) (lf 846758103201513484) (lf 15503909063)))) (node (node (node (lf 122887) (lf 13758980235) (lf 112159112298572) (lf 990888684440387596)) (node (lf 1812127763) (lf 14564384969) (lf 119853210615836) (lf 6493974571253223391252)) (node (lf 53328528793629) (lf 925805) (lf 963865983540740142) (lf 720660606532976666)) (node (lf 11216124826914660876304) (lf 3211577) (lf 1035940071327039564) (lf 14765490238))) (node (node (lf 5033385995) (lf 8707800064226900869260) (lf 126452763508832) (lf 846758103335731214)) (node (lf 5972893717) (lf 14832845004) (lf 8043564129339985739806) (lf 972858889278521364)) (node (lf 15436464296) (lf 16040911023) (lf 963865985285799982) (lf 122058408411162)) (node (lf 1548460) (lf 3187075) (lf 126452293746772) (lf 1548460))) (node (node (lf 918813498284261508) (lf 1071978771065159822) (lf 86867861291036) (lf 693632412101591054)) (node (lf 120407194820747) (lf 4280131071041755430948) (lf 86868935262238) (lf 720660604922314774)) (node (lf 11745468587) (lf 8523800663) (lf 8456405044) (lf 120958896832544)) (node (lf 55531042086981) (lf 1035914784640122910) (lf 8456634464) (lf 55531042086981))) (node (node (lf 3288473613) (lf 522464291522641940) (lf 7516618780) (lf 972855590743687182)) (node (lf 34636831121423) (lf 13282160193960214593576) (lf 1035914784170360862) (lf 96761184387094)) (node (lf 6936768500368374268044) (lf 3195149) (lf 117654187327546) (lf 103365099372580)) (node (lf 7047028805) (lf 8925954100) (lf 990873291277369356) (lf 7047028805))))))
set_option maxRecDepth 524288 in
private def p11924 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x206a455c1f7052522a641084c4914f208426e432b82b2065419548a5805e069a451c1f103ad228619a87d8913f05ac35b489d80e20d0418cc7e90632064208bc2c7022d226e0388118830b0c5c0c2489986760d9a44bc1a1030522560e2836a85e30ce417847fd82b61ff2414c1c31051224e0ae81bc877b07041de489184460b1c15a488f85821f1a446c0cf0f89015e01e807700ad222e10c823e855b03641564889867a0bca443c353110b09cc16b488385b60782440c0eb0c2d21fe051840886270bd4189487d8632060a117c213045d21ce19682e885af0b5c439487b84461fa243cc30b037921de06c886c845708ac36b487584ca08ea439c361069d21c600480e084830864120432b80aa0cac0b7486f8d9618b4076875e90db09d410982ac90d719ec3af80fb0e1121a63a886bb01ce1cca433c1f50015207e40f856a822f01c408b472d85d61cb409a47e986821fa2432c32506a20b7a42dc2270561214606987dc8f0b084c155415382b20654367413782a604da10fc21f10b50eae11187d080cf01dc03342e381660eaa020c04110a1080e101878480c30244030413785c604da431c08f10b9013e027804d0635055604b8155034d218604a827080030e041c58065000202aa40cc31d1031217e046885d8086017242dc05902c20142189c32d05cd06d6103803a831306a40da417f82fe0c4c0c44859855e0af242bc08d00b9215605b814d015606cc1bbc3a30725022601e807700c9017e020808900bd08360118376800f001c01d4047841a09c2022c045008e0c6a429c14f0269029600880a490a3022402e484f802e023401d4551841609c20d8c3a3036100ce01985508713119422a81c308a50de6059809b015502961bc838901492136044804100e5212e06380a684bf01ac12f43c7878e00ea1bec37d0339212618783130321211e2f08135108b0cbc172478583aa0792396c2eb02a60b9230cc72d0c3203ac35541878662061a317c62f0f0a05ac3c7480786be09dc4034843843a1f6a420c30106c920fe3f58470907b0cd41908267068920ee0ad81b690330bdc16e43958082022402e805f00e6091610c8341103108f612283110479063e0c7881884c30e9c1ca425b84b6098241cc09704e120661988818906f0c7c1a3437783f60dda41ac04301c920ce021805e80cf00f403348318d6e1aac0b585f6905f0a5c3d442ff86ea0e7417f479384ee09cc2d947918ea21e4c16687908feb0d543fa40c98192029a416c297014620ae139827c90530cec1b4466b820219aa0d6c0a30359209e19d854a904b0d7c1b54823869a0a9e18382a690430cf40fb82f2903f028c257481d82620d6416f41b9838a06e23e0c1c70f81206e0af81909033057c18d481781b606f240ac1310355204e06982a984ea0aa2408c319030900c601880350255203e0178270901b0cbc175480b838a1eea1d8c15b037909b61d8826c901309d4403c2a7060e0d9a3fac0a304fd0f0614b82d086fb0df41ba43bb812a04aa1dcc277076f084c15343af82920e8218ac1a5034600ea0cfc37506fa067a12dc31504b50eb610987b8875700843fa42dd85aa0b72176c2d705d9078600a81e080af003c02b40ad804202b2057c021015d02ae01080aa80c7007c0314067803e019a032c01f00c901a600f8068814b004405241ed804607b20f5c02303d50e161dd8384874b0eec1d54217874a085a1d3c3a507590e761db83b886fb0edc1ce4005878200121bdc3c1074d085e1d78216804b0df4012437586f600921b9c37500490dc61b98024800b0dc400242ef86660b5c17747bf838a1efa16fc2d505bd017e00b805e815300640544061802e018209ac01b026904de00d813683c700740f141e5803a07920f3c01d03cd201604383a08d9f0c9c098816c8c6318c436780ed0ec5183607380ed0c19200e150829090031b6c07686388fff1ca437c81010cd91ff60e181b68ff702f41d047f98e3a1a7c075860e877b05740db40a181420e821bbc3bd06ee00921d8c3b100491fde1458118873704941cd829c877f0ecc1c5c3bf07150e1e1ce83b7070d1fd604d80ac876b0d641a74381877e0e021cdc3b5077a0e6a1bfc3c106fd0ec61bb83bd07611fce226803a86df0cec1af836e8fe3047c16947ef84ee0a9a3f6c0db05551fae1ae833906cd0de61bc802487470edc1d147e980e2097a3eec2ab05520c1c3ee47e7806600dc09547e584ee0aa23f1c35d06cd1f86112822100151f7e1ae833906d10bc616b82f08fbb0d341b347db858a0ae23ecc35f06cd1f5e17a83468fab0cd41b3436f83860dba177c2f705dd0a1e13982868f7b0b1414943a1836600941d0837987760de22f0c01b029e04da053c019014d17560af8331043a0c6a2ccc2090075017600b805c8aa300bc15142638682098a27ec0df001512ae25585d50f7a13f42f0859904461f44163844f0b7a1544038834104be098c10287d3027200ec13782c08fa7049c08c47d1858e0ac23e7c2c70f8516f60e187c0895716f425542e185aa0d6419382e08b7b16f413a82a901b216623e6c297059d0e3e1c783bd07051f2e1b3834d054d1f2609880a30d551f1e161822305611f1616187c384460ae23e0c33b06d91ef62f087bd038a16623dfc0db03711ef62cc84ab0f7703440dc42e182620b823dcc275054d) (ReplayFast.packedGroup 6 0xa42de8411081a0cc400b801b003a08fc132834506920bd417b81930236060c18b83c905e6028c1268019031a0da41a687f505b606ba00cc0190036007431e82db0c8100a601385bd07fd009e0e98167004e0bac1fb402782ce0f9c0e9800d02ce0f841988169063e0cd400b801b003a009c457834704ca064c43e823e804f059c1f581d3001a0f8419880170036009c0db81571152061a013c16702d20fac0e9800d07c20cc41f881df063e0cd400b801d038a0f5c01381930692099444540278662059c0148027002e006c015802d0306055c1e381bd0146036406781af07ea0b6c421827f07e500360e981df02d20c7c19a8167001a07841e183f107d6056c1f3822b0332066c11e83f70262207417c81ab014206ba11ec2eb03a508ae0b3801b003a0d1c36782f510e60fda0f0c1d302d20c7c19a801b003a1ff40ca83ff02a6104419687d705d1077e1a9835105d6109a0e9c16703a60fbc2de840a83a7074c013802d04e2059c014802b03c20f9c16081df078d07860e98027005a09c42de83ff05820f240efc0a30455074e0b383f10b7a10320b4c16707f216f420a416782ce077c1ae8169087d059e11e81d30452059c21482430876078413a83b484871f540ef423d82d2100a0e9c1d302d210a41d6841e83a7059c21b816982d2077c0b38429087620241ae816f827a12aa0b4c1df063e0cd40b4816f05ea0d1413387eb027a10820b7c16903be10a445081670fd605bc4108439075a10820b7c167085210c41d6841c82d3077c18f833502ce005c00e821902d201c40b782650692064c42482bd048505be0b4821903be22843f482c90fd604f4219416982ce005c00e8169057a08f20b4c1df11420c7c19a8265115e0bd40b7836d038a05a20b7c1670852077c1ee83db101220841ae83de82d3077c207882110b5059e0ef816708521fac09e83cf014610120b3c3c506520bf419483c502de05a40b3813103be074c0ad81b7038a0dec0b28019037e0f6416286cc86f70ca41e281df05fa05bc0b4816702621002194c3290856006c00b815f112e0cc418882c305820ac2194c1d303be0064215858b037e071436682c507a9074e0e983e3002e006c0af8897066205a420541d3878a074c17ec407026205a40f0c44905d6108a0e9c3c502d205bc0b3813107fd05be00c80170396073444f85f682d3009c0168229058209c41154167878a077c19a83290032005c006801d02ce1b142fb86a30bce05ac0b4807d089e0c340ff814703a61af40f080c105f9059e1e28019002e07240b7816702d217ca0b7c1df078a07241e683350652006400b801d061a0e742fc85ef02de17d40e98143018206cc1cf837b03c2220c0fe88ae873b077c0e483290032003400e816b0d721ad434f844f03a60514060807d03fe220c17ec3a906f60e741b983b705f90f3600c80170bc605ac2f243cb838a162a1e2c4290052006400d802d08a218541e282c505461abc1e5829707990f162288029004e006400d866b0d220f14095869d01f21ab2335c6150032006c15786b088a3006400d86b108a21a4415786158032006c35944518032006c00b85f101d21aac0e5869c85d7006c00e832d05d5113e19a83468857077c3f5813d03be10cc450844e8803101c45084008853077c215833506ce0d7409e84288457006400b801d0bfe08ac369443f827a10fa1dac2d507691136353861501d61c9a212c7230cd61bd21f2c6a911021ca20efc3d1081210b4051801700361cb41f2815f112e1114228802700320074016832f06621134212827104ce077c368472d82ca10b420480a30e5a111422880270032005c016842504e2099c02a85fa8e5b007401581bf0f920cb439646bf81821afa209c2c108260af245dc0d90aad22e6063812a814b0274052427f84e609fa16ec35105b922de065812a8417082c1514805829220123c1c1a90f0521fe43f83d0903f207c2e047c98f920f923f9c2c90db51f2601480270032006c01683d108121fcc3e4842c90b71fac08d42b390b613f415948a98392060a1d3c2c9022900961d38024837705740dd48998122011a40bc0d90761089e11381d684df0d7c44c426186b6028c0d7425f822a012408c41ed84de097a055c1ed04c202aa3f6c7ed0616205a16ec32505b920ae19b8195106d0e4e0b8807f02d906c60d883928fb7087427e87da8f671ecc07f86868fdf22a425e459b81b21f722c8c297105506ee0e081ba8b170db418481b68b07076413cc273052e09e22bbc2c10755149e1af880889bb0cd41b6448786ba2022209c21d05710ede01182f08633004400a8280860f07c4149411b860e15dc2c8811b09ba0b4414a83c10b06121c409858b05860a3a183c5910236137408f848684c70124070425b869a0eda103c22304c5046e2c8811b0b06081c14b8576840f164416782650b36046c2c1835f06ce0c1c19d87ef0a4e21ec2c5411b8592104c14981f1001601b408d80cf09fa162c154857680c70b24038811900c604e41478093819600ec103820b04b5018e0388341012a024c18c403d807a018a45ac0d90f09220e0ff888285e30d74178487b858e21ea0c0c1a103012076193881c900320043b6426380e2098a459c333068922c61608890915f0cd41a2433f867e17521d3c3a703d906060af8180915b01c40d0881b8682)) (q (ReplayFast.packedGroup 6 0x72c01e82c1057a00ac0df87c5043a0a8414f83310132066c43880e1047e012403b409985860a4c0f8817c80ef02640f2405b80b60c8202ec21d031e0462015c05d0056038401e82c1046608d417281bf0bc200b2015c03d057a01741608233043a037c015405d807a1f1415e403d8f8e0d8c03b82a1007a20840e5814700ba029c07180b4828f072c01e836305fe01dc0a380e30695051e07c80f50e2102ce05d80b2826702f40c440e5860a04ca044c221114502160af889680cf19c432481030cb5017622e846108ca121c22c403d807a09341288292807b019c01e81cb028d00f6033829f007a09c411c823101220a4c125805c807b1f1c033803d0192072c03b880101c900f6064822900ce0a0c01e808880cf0a7c127824700ce0244138823900b9019e0e587c704ca01dc042828b03960d8c0a580c900cd052e03b829506210216071808080cf021403341478f661db2072c45708b20eb422e405d808a0172052c35304f901de0e580a5074d01a60c6807b00d20e1c0ce403d8c721a1c01e80768113187c38086bb0ce6022417140a5814a1f1c02480e4814b072c05241198fee1ef205bc2e1028d02961648118807b0e341c8837f070a015c0ca803c80ef1b6c1bc871a80cf02dc13d834500ee18c40a580a502f20c8c0fd818d00d2019c1c18625032217fa052c76703f6029202ec17700b905e60bc86d486970d2c3a4434d8d961d7c073873c86971ccc1a1874a865f218c43741d383a61da2121c34504f60d0c17f81d38dae03b431a40b5816a090a099c13303a505ee00887fa8133074c099817b013106c63c181b084f70d2c3b7407784f601da193c32f01d2039c2fa431b86361a5c1a6872486370c6c1a680e90bf50c6e19386a4804b09a40124177866205dc18d401980321fe213dc08304f505360a686e70cc2041c3a0414d86d205343284369820a040438643598cde1cbc08086fc86af1c1c33c81010e710d1e1ab875e85bf0d1c1f242438e921b5c0738768815f0b7c12180af0ffd0536081867c814b03ec3b787590df219b430b814d000202921abc62d01d21cf21a5c6dd01da18ea1a2c34b0ea100661a2801901d217ca1a6c0e701da1822191c3230c850d2e30f80ed0d7502d64348343016902de01080b685d3008c01086f685bf090c375414785be0ba43b881470f150bfe17f8768868f183434d80e90bfd0d1600c8692865f181c07686948653180c076868e86230b3c22f417981da18ca0b9c17302f20c6a187c311102106161878184816b1dbc3a580e70db9021605a8084864f03ac309432381da17b2190c13900750c5e3b9878703521ada159c2b30d4509fe3cb86c703521e0203fc31f068901f603e807e816f008c13f4085810a1a2405b86a0862b008c010871685bf0ba416f407d810601f203fc07d010e01fc30940f78022004c00785f08103020407b430d82061c8217fc75106861dba07bc42501ee196408386de85fb03d407e8744816b02ec05a42eb8ca20d0c32b42e98296050c0a482e10ef90b7e17082de813f027c42a42e18282211a16fc145029a1dda033c0a50702019a07dc02101f50ace3aa81a90e9903fe07f8731020e1b8207fc10502021bfa07dc01f0c8d02ce05f86be810b02f405d80b30de1020607b80fb01fe03f4322407d810201f4042861c8103183c040874e80ef0acc33480770c1d02d606080b50d150ace03e80790bd50a060b881d68133026401d427f803e193a13dc07b00fe17a2138c09104e1095e12b878902861dea12bc14502921dd20c4c145031106c605981b106f103ee372872301f6197a07bc0f7020a03e4081864681ef109407b80f50c9907b60ae81ec844f0394113800a841b057c197831a8053027c10080288323053400880bd041902fe05f80c3018a1a82026c049009a0642065c0cb0545094e01a88a484871ffc07a80fb0cc9033609380cc82a3054401d423d86ae0b7a028c55f0a1201442bd422f81b21f92003c00701c908ae01c8035054507fe16d81ff05fd089628a81c70995084e0e0851a840f1dfc3ca81a90d8507ae109832104ce07ac15541ed866e0c3201bc037101d02e61908267116500a605c829d077e00a20f5c2d301d208ba0f0c2c31155077e1b5882306d9074e19782e6836f04f429441b5829e04fa0d7c7d300da002a0d6c25f001502261c78088835704a4093803a8337010c070419986aa06ba006c00d0369061e00682b282fb00343ed4093801a024a0bac00d09f905c6006886682db003418a4169801a1f820b3c00d0b31002e006800a8077003401d4063801a018a0b1c21903d905861ad81ac804f08940134159858e081a01ec0770079055e1ad882c815f03dc32a40ad82ea05f4032c25704a60c6a001c385074a019400181ea814b003c03b83708143004400785ee80df06cc1bb80ae80b30c8c0ac819502d901462dd881d0b7610bc0ad813106b20c9c170816d072605c40d581af037a07fc0a480eb017a0292004c00901c900b6198816100b2060a015c00d1146002a014c0b90159009e0b1806f00a10076140834b04f5006e0ab8182801b00340b383fb0832057400d835507a211140de80cf01b210f43e2842d086a21fc2c8401b801a102200cc0ed01ce181200bc359102900360068027002e16f41f1401783a608640b481d303be0cd411e831f004e) (ReplayFast.packedGroup 6 0x4ec06b833d03920af400381ab02ca03cc01a80a9001201b4021834502c218c4061805c80130024005403583560cc410c811902ee0902003c15d115a011c0ae82bd0276035c02f8009000e078c00e400782ca057406b813b057a017c05480cf03ce1784003815f0bad001e00281c90276035c0d580f3006e001c03580350122049201bc13b01ae06ac00280f3006e016c088803480bf06ac08980a900bd011e2a383b90a6100d615f81c904ae011c1b180330069011e023812100d21e420c1c34d019200020aec1830b0e22b42a0815d031f0b1c11181bd019e0ae20c3c2c705821eaa06ac2c7044603520c1c8ad0f9e15dc0c381830313039409f4183915a1f3c2bb818701be033c0c1859d112615520c3c0df058e088c19e818702ea07cc113823304b1060e067818306a206241b0833305ee0bb440c81e903b2089a0c4c11b1126154a0c1c5971126153a0bcc1570b7616fc1b083b482c31b043ac80ed0c49057e2e0886d0b550546054886e829722240f9800a825f04b418940d783de0c0c44440d582ea0ae202dc1af0fa6016c11081d6813f03644494093867a222412c82f504ca01fa02dc06b03e607bc0d7813b0075003606c88790555001600284a7092e0d7c3ea84a4800b001400685cf0956221c2db400d801a17442ee88870b71003619a809306cd001609e815f001a210404f816105ea00142ca814b0fb100160a883371126035c06a836f0886111c2ec85b900b615a44328273106e076c0ee80a3028604bc0cb8005014a0a641b94161801a0d920afc5d10afe16f429c41518a6615242a6835304e60b541af834e828f07cc0ba410b864e042a08cc11304a20452020c0c910dd0036020800d0922125c2538527058e127a020c0410ba20a542dc835304e609f4051856881270d7c1ae85cc8083054408c80c90126051c15e82df0082044a08cc8ad029604641b3835f0afd052e19a88268233046406c85bd0a85051e0a384a5028e125c45084a6828f054406781470b720aa42e9414782be054406480330126033c0a588ad02330464450814682bf21640064151858e00320a5c85d037e21ba0a3c7dd0b85042e350861101d61c7a01ac0c9057620cc2a88242801b0d8c04980350416024c08a8093001a00d601a810a801b024c00680090359003643d803304560032092c631068a063402e410b9136042a08cc5cf013f027c2ef405f80be0b7a006c00d111204fa085c1af027e07cc44440c3829201a204fc59306de152a049c093041e032a049c1cb018604a404f810b0456024a04fc0c301e6104c04f410d8e6e1b0c075862681870b1c1b181cb021a03cc15e809f8f5a1cf43cc809f0e11014631086bd01d61cd2001c05100061d9205bc7390f3a040c383400f8022003c2fb40af85660b3413f407980f202bc38781010cfd02be08181050ca5026610685e080f3198c3a181070dd101460018098805305441b2400380060bf4376400381f203d438940018f560144001800100f20b2c079825504a21cf43d387090f4600a43d240798006014400082c7072a0d1c2538497090a117c1af889480a3000408882628003000c3d3875f01861d7c384867b10d601e4000812480530a14014404780a21a12001c7ab0006011c165811304a202da04cc72b02061bea001c0a90f5602dc02382cb022203cc124800280a31a0c166866c80071b2c33d87a70ebe1e8c384807903f20a140014047808e014404bc0a90699014605b80471122088c15a8251015e116c23188a108c9011e05b83ab0296073c0aa8097008e01441968341028d01460e7814b019e02a4197819304ca02640af811900a1057e19a806681330264231415582aa0d920a5c0b7039e0694023821d06621f4410e8147049e0ac20a3c871009e002a023c04706c905161a0820c81230244419400180020e62091c389038a071c235411982321272090c7b10f5e0b343b14119852e1e9a07fc223056d02de3d3875f059a1e9205ac76d0f6a0b343db4099895e06e4244408386521be202ec3230cd900ae01581c50131016e16e85d88037072400d402b89be070c263401d8602211200dc01b03960d8c0158295037e032402d82c102960d4c18c80b500ba11042b380a302c2098400e86bb0d521b740a28083018207fa02ec353063201742cd80b70f8e158a05bc0a302c2098400e86bb0d521b74096814503b2020c09082db101a112c0ff405d8232156c08f80a30fe6137a02dc1bf0036072c015805b092615e440584e90b3616f42d8805d0a69016e0df833100360a8414f802b01fe02dc2c985670b7a152c130815f025a016c0c140b781fe00ac11481bf0036072c1b18295016e166c40585bd0246158c267805d0a31048e00d802b052a03fc0df80a304c2007409681d9005a002c10d81d703d207d417884aa816f0d4c18c841702320b3c2ad81210246028c00e81d903fa02dc13640ff8056006c05ac489079616f407f401b8056051c257859d016a167425785c1037e207c2b5833101e2098402981bd025a006a0a5c4930af2202c27485bd115a14d20a3c2c1005617042d584af0f8e175c43b859c82330b442c940ff88e6018c23140b581b2175c06780d11086140204cc1c70a5101de09682e680cf0c7c1a4402b839200aa024c335066613fa01ec0ff00cd00ae1b1802a80070b8c00183908057))) (q (q (ReplayFast.packedGroup 6 0x7140e3802481531c2c39f81030f4100d601a8001072900d6054803503960b7a066c0ff0595032e24284a7018204f43f584a2818712a400b84a08123127424d84dd0122024c0e1848281230cd409e8090816b1f040614017802e01fe066848b0002204c2704017819a005c06c80ca802f120405a84af063a0a941e982bd00fe0cc4234813102b6207400b839303320be417d817a80ff02d4066821904ea034c16e81d904760994153807e81a7086425382d905ea0bdc2568821067a0bcc24e820310ea1f32065c879019503362bd87ed019a13aa065c275055902d606980cb092a000405a84ea81a70eb4247800110261392066c001092902d60698784804b02d428e852b0976148c29487d506ba046c19a831f06da228428f83ed07d207840fb8821067a148417a83010fba1ee441b88af0a4a03e4108821504ca09a4135823d05a209740a1829b109a00941d0837d02d6188a025c04b043d032e2d080cb019a04f429640cd8b7a15b2065c7eb0b3d032623287eb08c211542de80c3827a024a04bc8a1012d03062de809280cb0d6c44240458e2a04043404027808a009a025c04b00c902fe04588b88093012426084d90b7a13e2024c4f7027a13e427a80490fc500ce10080c506e9006e00d8032816b000404940b3800212ba04cc17f030a0c3c04c40af8236036406d8460814315d405780a109cd02be05985b9038a02ba059c5af0f7e16e2057c7df0b6a078441285ac81430004248409f813e0004246409f89c6169c246880b0add025e3f584aa8127024c2378475100e11b423587bf08a60b24455883e812711cc23a846b11420f2c23684530f7a0b140f487c301be05c4178847081230d9c3f5835f0931023e26281c30235020e12d87d4804b09ac012407b846e2262011c02300420c5417482cd0e3101de100819e80e301c403b830d0de501de07e80f90dc501c63ae870501ea1cda037c6770e0a040439b406b8292050c3bc406180c21132034c0c5017a1b22020c07b010e19e200ac0150d8900160ea8174800300140008041058a1f0a020c00501be00041628066800b010442580048083000415e800501e6049c09481cb005200ec0a0814f008100a61b2802904120a42033c30700150106365879903621c2201ac62d006a1cf2002c005023202a415e8041106a21ba020c0a90002006c41a81c9057a0a0c079834502c2017c0a4806f0105001615e8067012e019c00282bd00020104064832f05420a7c0b6404180ce0af40a880050002023c43181a301520a44066816706c900160e780a90002006c03482bd00020a0c1a281d305be01f40b0805f029200141008041016a0b3408880a101f60e82020c1d3000a080402f807d01e601041cd83b30d520e2c171808280d30af40338835012d019e000801b00020b24147406180c217f4074869880c303b4073860a80bf02cc05f8757017a0304353403b85420a7c01d405d86020b9202dc021003e192a02cc73b0c5603ac36440558d1a1b8c0758600808f1ce436380eb0c51010e3cc87830d950106100829c806b03ac36540098d6e186c075872e800f081443040058db21dac07686368003001400480010b9200342c24001801200040038005006a01043ee88bb001a1fac08d813d0085010619a8041027a1fac2e340418a16158429b8153032a171441b832d05ea01dc02c4035915a011c3ee87eb001a033c08d833d01ae04ec0d582bd006a060a004c009000b001c000800500820b1c02a85050aae1ff428b80710682056443d81390fa6058c102803a80ab0b1c0df80550682056443d8163040a099402d85850a1a056c0de8139019e06ac08a405b866a019c0c981cf024e0c8202ac05d008616f401c85028087141c28f8153105601640978580808300140038001115a0b1c10c805b066a1fac02185bd008214f2021c2c70432046c020c09303e60352002c001000a010443d826502b20d7c450836705a60ce408e84ab028e045a020c26f114214640ab8534800f001c0008005057e010c0348061115a06fc02f850b0b46099c02a804080d317242d288b50b090186023805f8b3607ac2b740478a6e16f42be4043800e002600088a100121f6419c816e80130d7c403854510521632003c001008622c406781bf0012001c023805d8a1a14fc3fe8584808f011c2de81bd02b6140a023c5070ade0cac28f400982b221ec10280088087000400288b1008622b4023805b8a7e16f42c24047915a037c067831f008e16f40de852f0616099c41e822d05ea07640a588450a7a0bdc29d4047915a037c2b7883d05ea052c08d82f703121602021c8ad1162033c003c35f11420d9c184833b037a14a2000c001000a001c02185cb0a1e205c2c340438086011c117855c808f010c00681570af5010e2b281570b65010631680610f49001e00080070b0e143c01cc15b031d00de06787ce800f0b1c0df800700e20d040ac887b040a00240b187d3064100264308839039d001e16381bf000a001c00480a9006e00e409f4037806e04a409380cb005100de0e7885304a60a8c0aa882f0f5202bc2af4009867a035c09d81630356069c0e74007837e061a000c15d115a00042c385cb013e1502000c15d00020014456813f01ca1e4c0bc855d001a1592000c15d067a035c09d81ab000e073c0b48173057a0104000400782ba) (ReplayFast.packedGroup 6 0x2200ac0010016001400881cd000e212400f812b117202c402d835906ae00a403c8041040200740128181026e009c0a483af02f60052013c7030e6a040433a4025839a21240138856803b08040c58099001e014442981490066007430c401f8002073400580050022062c03a808d0132214c425804700b2002400780510c320804035806900b600cc00ec37d074604cc4184011839a001c45b808b06c600a2006c00d0016005c0008007023e0094015802d1096073401880370f1e1e6c3668149002202f401d801f003a1fc4168808700ed00ee0b2885f026a18ba01bc2af000a1e6400f878c805b1d84157875e8057072c0058001000e005c08f800d004a0724015802d0eb6007c002402d801600040038017023e00340e4802b055e001400f87588057072c3a882af0ea5009600580170002001c08f8025039200ac0e5871c8057002c00080070056005a00fc149023e007a015c11f0396001438f8149003d009600580170002001c08f8721039a1cbc003811f0e6a0524002801f85a6021c13480ef02f60076010801f021100360008007001a0074012858e803b0004005801701c60074003811f0e6e072c391401d8002001c0e080170016202c08f800d0a8e001416983b104ce144412285a8802f00340008007002e16241e585d2802f00040058017000e007406883b10796144c3dd81c10a9a04f42ee800500560cc405080a304c203c40968053010900ae01583610446051417785d88057223c2e8401d800e00942ca4017800e15644058568801b002c000800710a201fc00087ed000d002e04e801d0002001c00583cb077a024c00687c5048a033c1d88468801b223c00e400b813a000400383cb0fda1282000c001003a0b24000801d007e097c03340078016001c27f802b09e6005c0068301104100ae005800709fe0784006c04900161344277802b0191001e00584e1001a134400380370f8a033c449802d099100de00584d1001a001c446803a800f002c003402b82ae13aa006c0c9001613cc00684e08017002c015803709ae16f409e84be806f00ac00288a103c213542de813d097900ae3f5811b0b16023c00584f1005612d4022835f09da00b60d083410f8a0134070402b8236002c27880450762033c1af87c509d9002e01582a5100e002c0ef87eb0fba00b409e8042805b023c01685bd09621fbc17a8301103a130a016c4d5114e0c0417a80368017002c2cd80c880171fac40384d50236229c00282f506020cd4041883709b617843e5803d03260b74108802d03b2002a015c02b027a1fac26640458faa0012015c4b90b7a132a003c4ef00ca13aa002c02b0002124c01580f3009e0d4c02b800504e60a5c1e0835f014a02ec13c87cd03fa0a1c14481d101361fac0554005800e0114002802a808b011401540078056000424d805700da16f4015800700c61512003c02b000e0172036c02b000e163402ec2a9019e0e9a02bc0b30057017402b802b009e12bc40f811f01a203ba02ec02b0796015e280802b00ae0d7425585bd027a131a02bc501005620a402e84c68057137c2ce8057005601763f5816e80af16743ef84ab0f8206da027c0cb0112032c2c980d1009e06ec2a5404f827a177c2ed81c50fbd0116000849a807f001c00e403b89c20ec425b40398c7e17dc4188056806f132c26d881d09650076048803b0072027406584af003a03241de809306821fb425085d50446051424784a9008a04f4256401d807222b4049803b013a013c449801d006e123c1dc84a0803b22b404980cb06aa224c01b84a104ee0b5c256803f095200742c1849480770d7c04e803b1052024a01dc825007202740e288ad019100e6036809d013e056c04b80af007201740de80cb0076125202ec83b013900e604e80c9012e032c01c84a104ee0ee424782d7065a12b424a858300b902be04e809f012e12a425780af095a0d8417740af895212bc09e809302a6013a04bc0c1027a025a036c35300da125204fc467114211a204ec48b013a0d7c1ae80910236122419a88ab027a0b24091836c813b1f54244403f895e0b64061833f01260a94114832506a20b5424581ed077a224c064803f000a127424a827903b6164410b809d072e0372022c2f7017100f62b88573007a228404f403d8ae6011426980258f821fac01e8024808b15cc16488ab10b500f609e811a8053053401e834300520114333810305d5011608381050ddd00a601e814d06860114014406d9142124a021c0af09e100ee07c83c080170a0400540298e8e1d041a18730800f00a4094803b029e001c0e5812700da05f415e80a70086035a036c307058a0af408781cb039a049c09480290076029c000814f0272035c04980b5040d00a609381290051001e00081cb039a049c0948005057e0b2400380a70f3e0b2444e80931156013c0da806d016b0c5c05a818d0c7d001e2a8800680db01b403340278682009a06bc001009d02d63c18798800f001c1464095812a22da044c0010091001616287c301be1ef400580050111013e23f848101ae0d74027847d016a032206bc0d70901013e027847b0902201c3ea847906ba0b24455847c81af013c23d880908ed013e23f8481114211e40f087eb08f9012e198804a804f013c0134017802e13ea06ac0d509a2084c2ae40d581a608940e184b881a7)) (q (ReplayFast.packedGroup 3 0x1a002c00b0002001c0e680310fce00540e58005049202541dd825110c202c40638359004e01bc114814901aa06cc09f839f111221042f0837f1006033403d8619035200e2002c0010016072c00a800500220734007884b0011003e00081cb002a001400887e7006207340038395109e02c402d835906ae009c0378079008208040a480d5100a05ec00981988013001c02380590012003c028810d04020314069880507fa0ef420d40158396000400581cd000e00541dd8251018e206c037802500aa041c081865c802b00040058005002207340038015011602fc09580b1016e0e5402c800f040201540108051100a) (ReplayFast.packedGroup 2 0x2033c0064001800600140008007072a0202001c0050002001c04080050002001c0018009037e00140058001039200d4160825100fa09540258245015a01cc017801b014e0064085831b00c2017c07b8201075e008c00b4009800a00040388006800b00140e580010152))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11924 : (runProg 6 (evenMask 217) (s11924,get4 s11924 0) p11924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h30 h46 h47 h62 h64 h75 h78 h91 h95 h96 h103 h106 h124 h128 h190
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u190 := posOk (f:=f) (i:=190) ((endpointIff z 61 (by decide)).mpr h190)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u89 := (R (R (R (R u91 (R Z1390 u75 75) 91) u92 92) u95 95) u123 123)
  have u83 := (R (R (R (R u91 (R Z1392 u75 75) 91) u92 92) u95 95) u123 123)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u67 := (R u83 (R u68 (R u65 Z117 65) 68) 83)
  have u81 := (R u89 (R u83 (R u65 Z851 65) 83) 89)
  have u19 := (R u83 Z917 83)
  have u25 := (R u89 Z1235 89)
  have u90 := (R u121 (R u91 (R u89 Z1265 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1274 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1277 89) 91) 121)
  have good : Claims4 f s11924 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u4 Z1836 4),(R Z4278 u90 90),(R (R Z6754 u30 30) u75 75)⟩,⟨(R u4 Z347 4),(R (R Z2162 u46 46) u170 170),(R (R (R Z4798 u78 78) u90 90) u127 127),(R Z7007 u95 95)⟩,⟨Z716,(R u124 Z2694 124),(R (R Z5053 u120 120) u127 127),(R (R Z7234 u46 46) u75 75)⟩,⟨Z1124,Z3382,(R Z5553 u93 93),(R Z7525 u30 30)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R u117 (R u103 Z1909 103) 117),Z4494,(R (R Z6829 u30 30) u92 92)⟩,⟨Z456,(R u124 Z2278 124),(R (R Z4882 u78 78) u127 127),(R Z7071 u92 92)⟩,⟨Z771,(R u53 Z2756 53),(R Z5227 u93 93),(R Z7297 u30 30)⟩,⟨(R u96 Z1210 96),Z3585,(R (R Z5671 u106 106) u127 127),(R (R (R Z7738 u30 30) u47 47) u95 95)⟩⟩,⟨⟨(R u65 Z202 65),Z1974,(R (R Z4659 u112 112) u120 120),Z6893⟩,⟨(R u4 Z563 4),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R Z4930 u112 112),(R (R Z7124 u46 46) u92 92)⟩,⟨Z970,(R u117 (R u103 Z2848 103) 117),(R Z5284 u127 127),(R Z7364 u95 95)⟩,⟨Z1567,Z3868,(R (R (R Z5785 u106 106) u120 120) u127 127),Z1567⟩⟩,⟨⟨(R Z280 u78 78),(R u103 Z2028 103),(R Z4746 u78 78),Z6926⟩,⟨(R (R (R Z646 u73 73) u78 78) u93 93),(R Z2585 u178 178),(R (R Z4978 u93 93) u127 127),(R Z7176 u75 75)⟩,⟨(R u117 Z1059 117),(R u57 Z3013 57),(R Z5382 u90 90),(R (R Z7450 u30 30) u47 47)⟩,⟨Z1735,Z4122,(R (R Z5865 u120 120) u127 127),Z1735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u68 Z1854 68),(R (R Z4310 u90 90) u127 127),Z6773⟩,⟨(R u68 Z361 68),(R (R Z2212 u47 47) u171 171),(R (R (R Z4822 u78 78) u93 93) u120 120),(R Z7038 u75 75)⟩,⟨(R (R Z727 u47 47) u143 143),(R u53 Z2729 53),(R (R Z5156 u106 106) u127 127),(R (R (R Z7253 u30 30) u46 46) u75 75)⟩,⟨Z1128,Z3417,(R (R Z5559 u93 93) u112 112),(R (R Z7639 u46 46) u92 92)⟩⟩,⟨⟨(R u68 Z165 68),Z1924,(R Z4570 u106 106),(R Z6842 u30 30)⟩,⟨(R (R (R (R Z491 u73 73) u78 78) u90 90) u106 106),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R Z4893 u78 78) u127 127),(R Z7078 u46 46)⟩,⟨(R u96 Z792 96),(R u62 (R u53 Z2762 53) 62),(R (R Z5231 u93 93) u120 120),(R Z7303 u46 46)⟩,⟨Z1302,Z3639,(R Z5686 u127 127),(R (R Z7760 u30 30) u47 47)⟩⟩,⟨⟨(R u65 Z212 65),(R u103 Z2008 103),(R Z4678 u120 120),(R Z6905 u75 75)⟩,⟨(R u68 Z587 68),(R u103 Z2445 103),(R Z4936 u127 127),(R Z7132 u30 30)⟩,⟨(R u4 Z987 4),(R (R Z2883 u64 64) u184 184),(R Z5292 u112 112),(R Z7384 u46 46)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z3994 u78 78) u93 93),(R Z5792 u120 120),(R u128 (R u96 Z1647 96) 128)⟩⟩,⟨⟨(R Z306 u39 39),Z2047,(R (R Z4767 u78 78) u127 127),Z6934⟩,⟨Z654,(R Z2609 u113 113),(R (R Z5017 u106 106) u120 120),(R Z7183 u75 75)⟩,⟨Z1082,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z5402 u90 90) u112 112) u127 127),(R Z7475 u46 46)⟩,⟨Z1765,(R Z4197 u93 93),Z6716,Z1765⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z1871,(R Z4398 u93 93),(R Z6782 u92 92)⟩,⟨(R u68 Z373 68),(R (R (R Z2239 u75 75) u105 105) u123 123),(R (R (R Z4861 u78 78) u106 106) u112 112),Z7054⟩,⟨Z746,(R u117 Z2740 117),(R Z5171 u127 127),(R (R (R Z7261 u46 46) u75 75) u95 95)⟩,⟨(R Z1179 u95 95),Z3427,(R (R Z5567 u93 93) u112 112),(R Z7674 u46 46)⟩⟩,⟨⟨(R u68 Z169 68),Z1954,Z4590,(R (R Z6852 u46 46) u95 95)⟩,⟨Z546,(R (R Z2342 u105 105) u125 125),Z4904,(R Z7091 u46 46)⟩,⟨Z882,(R u117 Z2789 117),(R Z5257 u127 127),(R Z7334 u95 95)⟩,⟨(R (R Z1415 u27 27) u32 32),Z3691,(R (R Z5764 u106 106) u120 120),(R (R Z7787 u46 46) u95 95)⟩⟩,⟨⟨Z225,(R u103 Z2012 103),(R (R Z4718 u120 120) u127 127),(R Z6911 u75 75)⟩,⟨Z602,(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R Z4951 u90 90) u127 127),Z7146⟩,⟨(R u83 (R u68 Z1006 68) 83),(R u62 (R u57 Z2951 57) 62),(R Z5303 u120 120),(R Z7430 u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z4046 u78 78) u127 127),(R (R Z5801 u112 112) u127 127),(R u1 Z1663 1)⟩⟩,⟨⟨(R u103 Z327 103),(R (R Z2082 u112 112) u120 120),(R Z4779 u78 78),(R Z6973 u95 95)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z2639 u19 19) u179 179),Z5031,(R (R Z7191 u75 75) u92 92)⟩,⟨(R (R Z1101 u30 30) u150 150),Z3319,(R (R Z5528 u93 93) u120 120),(R Z7501 u92 92)⟩,⟨(R u103 Z1802 103),(R Z4214 u106 106),Z6734,(R u103 Z1802 103)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u117 (R u103 Z1900 103) 117),(R (R Z4418 u93 93) u127 127),(R Z6796 u30 30)⟩,⟨Z384,Z2246,(R Z4871 u78 78),Z7063⟩,⟨(R (R Z756 u75 75) u95 95),(R u117 Z2751 117),(R (R Z5204 u90 90) u120 120),(R Z7273 u75 75)⟩,⟨Z1195,Z3469,(R (R Z5577 u93 93) u120 120),(R (R (R Z7693 u30 30) u46 46) u92 92)⟩⟩,⟨⟨(R u68 Z173 68),Z1966,Z4630,(R (R Z6878 u46 46) u47 47)⟩,⟨(R u4 Z555 4),(R (R Z2347 u105 105) u125 125),(R Z4921 u90 90),Z7110⟩,⟨(R u91 (R u83 Z948 83) 91),(R u53 Z2817 53),(R Z5278 u112 112),(R Z7356 u30 30)⟩,⟨(R (R (R (R Z1470 u25 25) u30 30) u61 61) u157 157),Z3799,(R (R (R Z5773 u106 106) u112 112) u127 127),(R (R (R (R Z1470 u25 25) u30 30) u61 61) u157 157)⟩⟩,⟨⟨Z264,(R u103 Z2024 103),(R (R Z4741 u78 78) u106 106),Z6917⟩,⟨Z609,Z2560,(R (R Z4972 u93 93) u112 112),(R Z7163 u46 46)⟩,⟨(R u53 Z1027 53),(R u57 Z2955 57),(R (R (R Z5333 u90 90) u93 93) u112 112),(R (R Z7440 u46 46) u92 92)⟩,⟨Z1712,(R Z4058 u90 90),(R (R Z5842 u112 112) u127 127),Z1712⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z2157 u46 46) u170 170),(R (R Z4790 u78 78) u90 90),(R Z6995 u30 30)⟩,⟨Z708,Z2678,(R (R Z5041 u112 112) u127 127),(R (R Z7198 u46 46) u75 75)⟩,⟨Z1118,Z3355,(R (R (R Z5547 u93 93) u106 106) u120 120),(R (R Z7512 u30 30) u92 92)⟩,⟨(R u4 Z1827 4),(R Z4238 u120 120),Z6740,(R u4 Z1827 4)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u68 Z1848 68),(R (R Z4286 u90 90) u112 112),(R (R Z6760 u46 46) u75 75)⟩,⟨(R u4 Z351 4),Z2189,(R (R Z4817 u78 78) u93 93),(R Z7023 u46 46)⟩,⟨Z717,(R u124 Z2700 124),Z5064,(R (R (R Z7238 u30 30) u75 75) u92 92)⟩,⟨Z1125,Z3385,(R Z5554 u93 93),(R (R Z7527 u30 30) u46 46)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R u117 (R u103 Z1911 103) 117),(R Z4498 u120 120),(R Z6832 u92 92)⟩,⟨Z459,(R (R Z2290 u106 106) u112 112),(R (R Z4884 u78 78) u112 112),(R Z7072 u30 30)⟩,⟨Z773,(R u53 Z2757 53),(R (R Z5228 u93 93) u112 112),(R Z7298 u95 95)⟩,⟨(R u96 Z1219 96),Z3586,Z5672,(R (R Z7750 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z206 65),Z1975,(R (R Z4669 u112 112) u127 127),(R Z6897 u46 46)⟩,⟨(R u4 Z564 4),(R u103 Z2438 103),Z4931,(R (R Z7128 u30 30) u95 95)⟩,⟨(R u4 Z982 4),Z2878,(R Z5285 u112 112),(R Z7365 u95 95)⟩,⟨Z1568,Z3907,(R Z5789 u112 112),Z1568⟩⟩,⟨⟨Z302,(R u103 Z2029 103),(R (R Z4747 u78 78) u120 120),Z6927⟩,⟨(R (R (R Z648 u73 73) u78 78) u93 93),Z2602,Z4993,(R (R Z7178 u30 30) u75 75)⟩,⟨(R u117 Z1065 117),(R u128 (R u124 Z3095 124) 128),(R (R Z5393 u90 90) u120 120),(R (R Z7457 u46 46) u95 95)⟩,⟨(R Z1760 u106 106),(R Z4134 u93 93),Z5957,(R Z1760 u106 106)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R u68 Z1862 68),(R Z4374 u93 93),Z6774⟩,⟨(R u68 Z365 68),Z2220,(R (R (R Z4825 u78 78) u93 93) u127 127),(R (R Z7042 u75 75) u92 92)⟩,⟨Z733,(R u53 Z2735 53),Z5157,(R (R (R Z7254 u30 30) u47 47) u75 75)⟩,⟨Z1129,Z3422,(R Z5561 u93 93),(R Z7641 u92 92)⟩⟩,⟨⟨(R u68 Z166 68),Z1937,(R (R Z4574 u106 106) u120 120),(R Z6843 u30 30)⟩,⟨(R Z514 u27 27),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R Z4894 u78 78) u120 120),(R Z7085 u30 30)⟩,⟨(R (R Z806 u78 78) u112 112),(R u53 Z2763 53),(R (R Z5234 u93 93) u127 127),(R Z7304 u47 47)⟩,⟨(R (R (R Z1310 u25 25) u30 30) u154 154),Z3647,(R (R Z5704 u120 120) u127 127),(R (R (R Z7763 u30 30) u46 46) u47 47)⟩⟩,⟨⟨(R u65 Z213 65),(R u103 Z2009 103),(R Z4679 u120 120),(R (R Z6907 u30 30) u75 75)⟩,⟨(R u68 Z590 68),(R (R Z2450 u112 112) u127 127),(R (R Z4938 u90 90) u93 93),(R (R Z7133 u30 30) u46 46)⟩,⟨(R u4 Z989 4),(R u57 Z2917 57),(R (R Z5294 u112 112) u120 120),(R Z7393 u46 46)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z4014 u78 78),(R Z5795 u127 127),(R u128 (R u96 Z1648 96) 128)⟩⟩,⟨⟨(R u103 Z316 103),Z2050,(R (R Z4770 u78 78) u93 93),(R Z6937 u95 95)⟩,⟨Z657,(R (R Z2611 u113 113) u122 122),(R (R Z5020 u106 106) u127 127),(R (R Z7184 u46 46) u75 75)⟩,⟨Z1088,(R (R (R (R Z3234 u47 47) u61 61) u64 64) u191 191),(R (R (R Z5414 u90 90) u120 120) u127 127),(R Z7479 u46 46)⟩,⟨(R Z1787 u39 39),(R Z4198 u93 93),Z6719,(R Z1787 u39 39)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u53 Z1879 53),(R Z4402 u93 93),Z6787⟩,⟨(R u68 Z377 68),(R (R (R Z2241 u75 75) u105 105) u123 123),(R (R (R Z4864 u78 78) u106 106) u120 120),Z7056⟩,⟨(R (R Z752 u75 75) u95 95),(R u117 Z2741 117),(R (R Z5177 u112 112) u127 127),(R (R (R Z7262 u47 47) u75 75) u95 95)⟩,⟨Z1182,Z3428,(R (R (R Z5568 u93 93) u112 112) u120 120),(R Z7678 u46 46)⟩⟩,⟨⟨(R u68 Z170 68),Z1961,Z4602,(R Z6865 u46 46)⟩,⟨(R u4 Z548 4),(R (R Z2344 u105 105) u125 125),(R Z4907 u93 93),(R Z7092 u47 47)⟩,⟨Z903,(R u53 Z2807 53),(R (R Z5270 u106 106) u112 112),(R Z7339 u46 46)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),Z3725,(R (R Z5767 u106 106) u127 127),(R (R (R Z7791 u46 46) u47 47) u95 95)⟩⟩,⟨⟨Z228,(R u103 Z2018 103),(R Z4734 u78 78),(R Z6912 u75 75)⟩,⟨Z603,(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R Z4967 u93 93),(R Z7148 u46 46)⟩,⟨(R u68 Z1012 68),(R u62 (R u57 Z2952 57) 62),(R Z5306 u127 127),(R Z7431 u47 47)⟩,⟨(R u1 Z1666 1),(R (R Z4047 u78 78) u127 127),(R (R Z5822 u112 112) u127 127),(R u1 Z1666 1)⟩⟩,⟨⟨(R Z328 u67 67),(R u57 Z2086 57),(R (R Z4780 u78 78) u120 120),(R Z6978 u46 46)⟩,⟨Z705,(R (R Z2660 u113 113) u123 123),(R Z5035 u127 127),(R (R Z7192 u30 30) u75 75)⟩,⟨Z1105,Z3351,(R (R Z5531 u93 93) u127 127),(R Z7502 u30 30)⟩,⟨(R u103 Z1803 103),Z4218,Z6736,(R u103 Z1803 103)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u117 Z1903 117),(R (R Z4419 u93 93) u127 127),(R Z6819 u30 30)⟩,⟨(R u1 Z389 1),Z2255,(R (R Z4872 u78 78) u120 120),(R Z7064 u46 46)⟩,⟨(R (R Z757 u75 75) u95 95),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z5207 u90 90) u127 127),(R (R (R Z7287 u46 46) u47 47) u75 75)⟩,⟨Z1198,Z3471,(R (R Z5580 u93 93) u127 127),(R (R (R Z7694 u30 30) u47 47) u92 92)⟩⟩,⟨⟨(R u68 (R Z174 u67 67) 68),Z1971,(R Z4634 u120 120),(R Z6879 u46 46)⟩,⟨(R u4 Z557 4),(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z4923 u93 93),(R Z7114 u46 46)⟩,⟨(R u91 (R u83 Z952 83) 91),(R u53 Z2821 53),Z5279,(R Z7357 u30 30)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z3823,(R (R Z5778 u106 106) u127 127),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩⟩,⟨⟨Z270,(R u103 Z2025 103),(R Z4742 u78 78),Z6920⟩,⟨Z615,Z2576,(R Z4973 u93 93),(R (R Z7167 u46 46) u47 47)⟩,⟨(R u53 Z1032 53),(R u57 Z2956 57),(R (R (R Z5336 u90 90) u93 93) u120 120),(R (R Z7441 u47 47) u92 92)⟩,⟨Z1720,Z4086,(R (R Z5843 u112 112) u120 120),Z1720⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z2158 u46 46) u170 170),(R (R Z4791 u78 78) u90 90),(R (R Z6997 u30 30) u46 46)⟩,⟨Z710,Z2679,(R Z5046 u127 127),(R (R Z7199 u47 47) u75 75)⟩,⟨Z1119,Z3357,(R (R (R Z5550 u93 93) u106 106) u127 127),(R (R Z7518 u46 46) u92 92)⟩,⟨(R u4 Z1828 4),(R Z4250 u127 127),Z6742,(R u4 Z1828 4)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u68 Z1851 68),(R Z4294 u90 90),Z6767⟩,⟨(R u4 Z352 4),Z2198,(R (R (R Z4819 u78 78) u93 93) u112 112),(R Z7027 u46 46)⟩,⟨Z719,(R u124 Z2707 124),(R Z5079 u90 90),(R (R (R Z7248 u30 30) u75 75) u95 95)⟩,⟨Z1126,Z3386,(R (R Z5555 u93 93) u120 120),(R (R Z7528 u30 30) u47 47)⟩⟩,⟨⟨(R u4 Z158 4),(R u117 (R u103 Z1913 103) 117),(R Z4510 u127 127),(R (R Z6835 u46 46) u92 92)⟩,⟨Z462,Z2295,(R (R (R Z4885 u78 78) u112 112) u120 120),Z7076⟩,⟨(R Z783 u32 32),(R u62 (R u53 Z2758 53) 62),(R Z5229 u93 93),Z7301⟩,⟨(R u96 Z1222 96),Z3613,(R Z5676 u120 120),(R (R Z7755 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z207 65),Z1976,(R (R Z4670 u112 112) u127 127),(R Z6901 u75 75)⟩,⟨(R u4 Z566 4),Z2440,Z4932,(R Z7129 u30 30)⟩,⟨(R u4 Z984 4),(R (R Z2880 u64 64) u184 184),(R Z5288 u120 120),(R (R Z7367 u47 47) u95 95)⟩,⟨Z1569,(R Z3974 u78 78),Z5790,Z1569⟩⟩,⟨⟨(R Z303 u39 39),Z2030,(R (R Z4750 u78 78) u127 127),(R Z6928 u46 46)⟩,⟨(R (R (R Z650 u73 73) u78 78) u93 93),(R (R Z2607 u113 113) u122 122),(R Z5001 u127 127),(R (R Z7179 u75 75) u95 95)⟩,⟨Z1076,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R (R Z5396 u90 90) u127 127),(R (R Z7458 u47 47) u95 95)⟩,⟨(R Z1762 u106 106),(R Z4186 u127 127),Z6121,(R Z1762 u106 106)⟩⟩⟩,⟨⟨⟨Z35,(R u68 Z1863 68),(R (R Z4382 u93 93) u106 106),(R Z6775 u46 46)⟩,⟨(R u68 Z371 68),(R (R Z2236 u105 105) u123 123),(R Z4840 u78 78),(R (R Z7043 u30 30) u75 75)⟩,⟨Z735,(R (R (R u53 Z2736 53) u61 61) u181 181),(R Z5161 u120 120),(R (R Z7259 u75 75) u95 95)⟩,⟨Z1137,Z3424,(R (R Z5562 u93 93) u120 120),(R (R Z7648 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z167 68),(R (R Z1945 u46 46) u166 166),(R (R Z4586 u106 106) u127 127),(R (R Z6844 u30 30) u46 46)⟩,⟨Z515,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4897 u78 78) u127 127),(R Z7086 u95 95)⟩,⟨Z864,(R u117 Z2785 117),(R Z5248 u106 106),(R Z7310 u30 30)⟩,⟨(R (R (R Z1311 u25 25) u30 30) u154 154),Z3651,(R (R Z5754 u106 106) u112 112),(R (R Z7764 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z218 65),(R u103 Z2010 103),(R Z4690 u127 127),(R (R Z6908 u75 75) u95 95)⟩,⟨(R (R Z595 u75 75) u92 92),Z2472,(R Z4947 u90 90),(R (R Z7134 u30 30) u47 47)⟩,⟨(R u4 Z990 4),(R u57 Z2921 57),(R (R Z5297 u112 112) u127 127),(R Z7401 u30 30)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z4022 u78 78) u112 112),(R Z5797 u112 112),(R u128 (R u96 Z1652 96) 128)⟩⟩,⟨⟨(R u103 Z322 103),(R Z2053 u39 39),(R Z4775 u78 78),(R Z6942 u46 46)⟩,⟨Z663,(R Z2634 u179 179),Z5024,(R (R Z7185 u47 47) u75 75)⟩,⟨(R (R Z1098 u30 30) u150 150),(R (R (R (R Z3235 u47 47) u61 61) u64 64) u191 191),(R (R Z5522 u93 93) u106 106),(R (R Z7483 u46 46) u47 47)⟩,⟨(R Z1788 u39 39),(R Z4199 u93 93),(R Z6727 u46 46),(R Z1788 u39 39)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u53 Z1888 53),(R (R Z4406 u93 93) u120 120),Z6788⟩,⟨(R u68 Z378 68),Z2242,(R (R (R Z4867 u78 78) u106 106) u127 127),(R Z7057 u92 92)⟩,⟨(R (R Z754 u75 75) u95 95),(R u117 Z2744 117),(R (R Z5194 u90 90) u93 93),(R (R Z7263 u75 75) u95 95)⟩,⟨Z1186,Z3430,(R (R (R Z5571 u93 93) u112 112) u127 127),(R (R (R Z7688 u30 30) u92 92) u95 95)⟩⟩,⟨⟨(R u68 Z171 68),Z1964,(R Z4618 u127 127),(R Z6870 u46 46)⟩,⟨(R u4 Z551 4),(R Z2345 u125 125),Z4916,(R Z7107 u92 92)⟩,⟨(R (R Z911 u81 81) u90 90),(R u53 Z2808 53),(R (R Z5273 u106 106) u120 120),(R (R Z7343 u30 30) u92 92)⟩,⟨(R (R Z1420 u32 32) u60 60),Z3727,(R (R Z5769 u106 106) u112 112),(R (R Z7837 u46 46) u47 47)⟩⟩,⟨⟨Z248,(R u103 Z2021 103),(R (R Z4737 u78 78) u93 93),(R (R Z6913 u46 46) u75 75)⟩,⟨Z605,(R u57 (R u53 Z2512 53) 57),(R Z4970 u93 93),(R Z7154 u46 46)⟩,⟨(R u68 Z1015 68),(R u62 (R u57 Z2953 57) 62),(R (R Z5309 u120 120) u127 127),(R (R Z7434 u30 30) u92 92)⟩,⟨(R u65 Z1689 65),Z4050,(R Z5828 u120 120),(R u65 Z1689 65)⟩⟩,⟨⟨Z334,(R u57 Z2089 57),(R (R Z4783 u78 78) u127 127),(R (R Z6982 u30 30) u92 92)⟩,⟨Z706,Z2666,(R Z5037 u112 112),(R (R Z7193 u75 75) u95 95)⟩,⟨Z1107,Z3352,(R (R (R Z5544 u93 93) u106 106) u112 112),(R Z7508 u46 46)⟩,⟨Z1805,Z4222,(R Z6737 u92 92),Z1805⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u117 Z1905 117),Z4478,Z6823⟩,⟨(R u1 Z392 1),(R Z2267 u60 60),(R (R Z4875 u78 78) u127 127),Z7068⟩,⟨Z758,(R u53 Z2754 53),(R (R Z5225 u93 93) u106 106),Z7295⟩,⟨(R Z1203 u32 32),Z3550,(R (R (R Z5583 u93 93) u120 120) u127 127),(R (R Z7735 u30 30) u95 95)⟩⟩,⟨⟨(R u1 Z176 1),Z1972,(R Z4646 u127 127),Z6887⟩,⟨(R u4 Z560 4),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),Z4928,(R (R Z7118 u30 30) u92 92)⟩,⟨(R u91 (R u83 Z961 83) 91),(R u117 (R u103 Z2844 103) 117),Z5280,(R (R Z7358 u30 30) u46 46)⟩,⟨(R (R (R (R Z1472 u25 25) u30 30) u61 61) u157 157),Z3854,(R (R Z5779 u106 106) u120 120),(R (R (R (R Z1472 u25 25) u30 30) u61 61) u157 157)⟩⟩,⟨⟨(R Z275 u78 78),(R u103 Z2026 103),(R Z4743 u78 78),(R Z6922 u30 30)⟩,⟨Z621,(R Z2581 u178 178),(R Z4974 u93 93),(R Z7168 u46 46)⟩,⟨(R u53 Z1038 53),(R u57 Z3010 57),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R Z7444 u30 30) u95 95)⟩,⟨Z1726,Z4090,(R (R Z5846 u112 112) u127 127),Z1726⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z2159 u46 46) u170 170),(R (R Z4794 u78 78) u90 90),(R Z7003 u95 95)⟩,⟨Z711,(R Z2690 u60 60),(R Z5047 u120 120),(R (R Z7228 u30 30) u75 75)⟩,⟨Z1120,Z3359,(R Z5551 u93 93),(R Z7520 u92 92)⟩,⟨(R u4 Z1831 4),(R Z4251 u127 127),Z6743,(R u4 Z1831 4)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u68 Z1853 68),(R (R Z4298 u90 90) u120 120),(R Z6768 u92 92)⟩,⟨(R u4 Z353 4),(R (R Z2210 u47 47) u171 171),(R (R Z4821 u78 78) u93 93),(R (R Z7031 u46 46) u47 47)⟩,⟨Z722,(R u53 Z2728 53),(R Z5106 u93 93),(R (R Z7251 u30 30) u75 75)⟩,⟨Z1127,Z3388,(R (R Z5558 u93 93) u127 127),(R (R Z7633 u30 30) u92 92)⟩⟩,⟨⟨(R u68 Z164 68),(R u117 Z1914 117),(R Z4566 u106 106),(R (R Z6839 u30 30) u95 95)⟩,⟨(R (R (R Z487 u73 73) u78 78) u90 90),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R Z4888 u78 78) u112 112) u127 127),Z7077⟩,⟨(R u96 Z790 96),(R u53 Z2760 53),(R Z5230 u93 93),Z7302⟩,⟨(R Z1231 u120 120),Z3633,(R Z5679 u127 127),(R (R Z7759 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z208 65),(R u103 Z2005 103),(R (R Z4671 u112 112) u127 127),(R Z6902 u75 75)⟩,⟨(R u68 Z583 68),(R u103 Z2442 103),(R Z4933 u120 120),(R Z7131 u30 30)⟩,⟨(R u4 Z986 4),(R (R Z2881 u64 64) u184 184),(R Z5291 u127 127),(R Z7368 u95 95)⟩,⟨Z1573,(R Z3982 u78 78),Z5791,Z1573⟩⟩,⟨⟨(R Z304 u39 39),Z2044,(R (R Z4764 u78 78) u120 120),Z6930⟩,⟨Z653,(R (R Z2608 u113 113) u122 122),(R (R Z5014 u106 106) u112 112),(R Z7182 u75 75)⟩,⟨Z1077,(R (R (R (R Z3232 u47 47) u61 61) u64 64) u191 191),(R (R (R Z5399 u90 90) u112 112) u120 120),(R Z7470 u46 46)⟩,⟨(R Z1764 u106 106),(R Z4190 u90 90),(R Z6129 u30 30),(R Z1764 u106 106)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u68 Z1864 68),(R Z4386 u93 93),Z6781⟩,⟨(R u68 Z372 68),(R (R (R Z2238 u75 75) u105 105) u123 123),(R (R Z4848 u78 78) u127 127),(R (R Z7049 u46 46) u75 75)⟩,⟨Z740,(R u117 Z2737 117),(R Z5164 u127 127),(R (R Z7260 u75 75) u95 95)⟩,⟨(R u83 Z1174 83),Z3425,(R (R Z5565 u93 93) u127 127),(R (R Z7649 u30 30) u47 47)⟩⟩,⟨⟨(R u68 Z168 68),(R (R Z1948 u46 46) u166 166),(R (R Z4587 u106 106) u127 127),(R (R Z6845 u30 30) u47 47)⟩,⟨(R Z518 u27 27),Z2325,(R (R (R Z4900 u78 78) u120 120) u127 127),Z7090⟩,⟨Z873,(R u117 Z2786 117),Z5249,(R Z7333 u30 30)⟩,⟨(R (R (R Z1313 u25 25) u30 30) u154 154),Z3670,(R (R Z5761 u106 106) u112 112),(R (R Z7783 u46 46) u95 95)⟩⟩,⟨⟨(R u65 Z219 65),(R u103 Z2011 103),(R Z4694 u120 120),(R Z6910 u75 75)⟩,⟨Z599,(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R Z4948 u90 90) u120 120),(R (R Z7141 u46 46) u95 95)⟩,⟨(R u83 (R u68 Z999 68) 83),(R (R (R u57 (R Z2929 u25 25) 57) u61 61) u185 185),(R Z5302 u127 127),Z7428⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),(R Z4030 u78 78),(R (R Z5798 u112 112) u120 120),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩⟩,⟨⟨(R u103 Z323 103),(R u103 Z2060 103),(R Z4776 u78 78),(R Z6972 u30 30)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z2635 u19 19) u179 179),(R Z5028 u127 127),(R Z7186 u75 75)⟩,⟨(R (R Z1100 u30 30) u150 150),(R (R (R Z3237 u47 47) u61 61) u191 191),(R Z5523 u93 93),(R Z7484 u46 46)⟩,⟨(R u103 Z1797 103),Z4206,Z6733,(R u103 Z1797 103)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z1893 u39 39),(R (R Z4407 u93 93) u120 120),(R Z6789 u46 46)⟩,⟨(R u68 Z379 68),Z2243,(R (R Z4869 u78 78) u112 112),Z7062⟩,⟨(R Z755 u95 95),(R u117 Z2745 117),(R Z5199 u90 90),(R Z7272 u75 75)⟩,⟨Z1192,Z3449,(R (R Z5576 u93 93) u127 127),(R (R Z7691 u30 30) u92 92)⟩⟩,⟨⟨(R u68 Z172 68),Z1965,(R Z4622 u112 112),(R Z6874 u46 46)⟩,⟨(R u4 Z554 4),(R (R Z2346 u105 105) u125 125),(R Z4920 u127 127),(R Z7108 u30 30)⟩,⟨(R (R Z914 u81 81) u90 90),(R u53 Z2810 53),Z5277,(R (R Z7353 u30 30) u95 95)⟩,⟨(R (R (R (R Z1469 u25 25) u30 30) u61 61) u157 157),Z3756,(R (R (R Z5770 u106 106) u112 112) u120 120),(R (R Z7843 u46 46) u47 47)⟩⟩,⟨⟨Z251,(R u103 Z2023 103),(R Z4739 u78 78),(R Z6915 u75 75)⟩,⟨Z607,(R u57 (R u53 Z2518 53) 57),(R Z4971 u93 93),(R Z7159 u46 46)⟩,⟨Z1023,(R u57 Z2954 57),(R (R Z5331 u90 90) u93 93),(R Z7439 u92 92)⟩,⟨(R (R Z1706 u105 105) u113 113),Z4054,(R (R Z5834 u120 120) u127 127),(R (R Z1706 u105 105) u113 113)⟩⟩,⟨⟨(R u4 Z335 4),(R u57 Z2095 57),(R (R (R Z4789 u78 78) u90 90) u106 106),(R (R Z6992 u30 30) u95 95)⟩,⟨Z707,Z2667,(R (R Z5038 u112 112) u120 120),(R Z7195 u75 75)⟩,⟨Z1110,Z3353,(R (R Z5546 u93 93) u106 106),Z7510⟩,⟨(R u103 Z1808 103),Z4230,(R Z6738 u30 30),(R u103 Z1808 103)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u117 Z1907 117),(R Z4486 u112 112),(R Z6825 u46 46)⟩,⟨(R u1 Z398 1),(R u124 Z2276 124),(R (R Z4876 u78 78) u112 112),Z7070⟩,⟨Z762,(R u62 (R u53 Z2755 53) 62),(R Z5226 u93 93),(R Z7296 u92 92)⟩,⟨(R Z1208 u32 32),Z3582,(R Z5667 u106 106),(R (R (R Z7737 u30 30) u46 46) u95 95)⟩⟩,⟨⟨(R u1 Z193 1),Z1973,(R Z4654 u112 112),(R Z6891 u30 30)⟩,⟨(R u4 Z561 4),(R (R (R Z2398 u78 78) u112 112) u126 126),Z4929,(R Z7123 u92 92)⟩,⟨(R u83 (R (R Z966 u67 67) u81 81) 83),(R u117 Z2845 117),(R Z5281 u120 120),(R (R Z7359 u30 30) u47 47)⟩,⟨(R (R (R (R Z1551 u78 78) u90 90) u93 93) u126 126),Z3866,(R (R Z5782 u106 106) u127 127),(R (R (R (R Z1551 u78 78) u90 90) u93 93) u126 126)⟩⟩,⟨⟨(R Z276 u78 78),(R u103 Z2027 103),(R (R Z4744 u78 78) u112 112),(R Z6923 u95 95)⟩,⟨Z640,(R Z2582 u178 178),(R (R Z4975 u93 93) u120 120),(R Z7173 u75 75)⟩,⟨(R u117 Z1053 117),(R u57 Z3011 57),(R (R (R Z5381 u90 90) u106 106) u127 127),(R (R Z7449 u30 30) u46 46)⟩,⟨Z1729,Z4102,(R (R (R Z5849 u112 112) u120 120) u127 127),Z1729⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z2161 u46 46) u170 170),(R (R (R Z4795 u78 78) u90 90) u120 120),(R Z7004 u95 95)⟩,⟨Z713,(R Z2692 u60 60),(R Z5050 u127 127),(R (R Z7229 u75 75) u95 95)⟩,⟨Z1123,Z3373,(R (R Z5552 u93 93) u112 112),(R (R Z7522 u30 30) u95 95)⟩,⟨(R u4 Z1834 4),(R (R Z4258 u90 90) u93 93),(R Z6744 u46 46),(R u4 Z1834 4)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p11924 ok11924)
