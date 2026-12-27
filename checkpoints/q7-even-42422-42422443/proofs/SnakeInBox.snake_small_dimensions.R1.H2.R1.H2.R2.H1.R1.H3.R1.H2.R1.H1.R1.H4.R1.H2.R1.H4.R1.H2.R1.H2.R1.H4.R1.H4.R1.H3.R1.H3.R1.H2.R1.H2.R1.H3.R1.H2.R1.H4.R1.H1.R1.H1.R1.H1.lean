import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s34315 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359103) (lf 122058542907452) (lf 90119)) (node (lf 10773348927598900822020) (lf 981880382318624814) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302231115) (lf 124804636262420) (lf 5302231115) (lf 5302231115)) (node (lf 13577312605488510992432) (lf 114361826246676) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1138699) (lf 1144009971790233646) (lf 1138699) (lf 1138699)) (node (lf 12684976293) (lf 98963563331636) (lf 12684976293) (lf 12684976293)) (node (lf 14765670596) (lf 1044959919260631078) (lf 14765670596) (lf 14765670596)) (node (lf 68727329366109) (lf 122058542596118) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 1144026464464650316) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579221) (lf 9298077849736501100602) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810651) (lf 7231844329804901122060) (lf 1810651) (lf 1810651)) (node (lf 3162395) (lf 7231952427191074488352) (lf 3162395) (lf 3162395))) (node (node (lf 14832607387) (lf 810734797969588254) (lf 14832607387) (lf 14832607387)) (node (lf 140200551866543) (lf 8412697199984778100822) (lf 140200551866543) (lf 140200551866543)) (node (lf 13282128667113555558440) (lf 999895883829346318) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408207) (lf 122058542727206) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1335431) (lf 837756396002066437) (lf 1153049060572987452) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 9298077843139431333934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713566560397) (lf 17181728788) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 140752253059092) (lf 2023635) (lf 2023635))) (node (node (lf 1206973497100812292) (lf 98964972896308) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1062952877965000844) (lf 1135006070466281524) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 135804250415303) (lf 124808529936444) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358953183) (lf 855771900465643546) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 118208171532435) (lf 117656804786262) (lf 118208171532435) (lf 118208171532435)) (node (lf 103366442524850) (lf 981886980865081402) (lf 103366442524850) (lf 103366442524850)) (node (lf 139652943757470) (lf 7305739392490930634764) (lf 139652943757470) (lf 139652943757470)) (node (lf 3309863) (lf 140750240350240) (lf 3309863) (lf 3309863))) (node (node (lf 1288047087694594070) (lf 1134993975837900830) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 1597507) (lf 1035947768579670106) (lf 1597507) (lf 1597507)) (node (lf 811083) (lf 1153029266276384782) (lf 811083) (lf 811083)) (node (lf 3539291) (lf 999902483180912688) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1105927) (lf 86868935032837) (lf 140753059168360) (lf 1105927)) (node (lf 3825606697) (lf 9298194936729743179822) (lf 3825606697) (lf 3825606697)) (node (lf 12322920480632667160590) (lf 140752723329050) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7986798647) (lf 7969714098252183502870) (lf 7986798647) (lf 7986798647))) (node (node (lf 96217938927759) (lf 139647037456438) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458762415) (lf 117653516173366) (lf 131404458762415) (lf 131404458762415)) (node (lf 5973401673) (lf 1022435875822960708) (lf 5973401673) (lf 5973401673)) (node (lf 3326211) (lf 122058542628890) (lf 3326211) (lf 3326211))) (node (node (lf 5973155865) (lf 1135026961187028999) (lf 5973155865) (lf 5973155865)) (node (lf 101716906541208) (lf 1135019264605536332) (lf 101716906541208) (lf 101716906541208)) (node (lf 64328745951333) (lf 1044949472155336716) (lf 64328745951333) (lf 64328745951333)) (node (lf 3506487) (lf 140752387833888) (lf 3506487) (lf 3506487))) (node (node (lf 122608365592731) (lf 981871586225799198) (lf 122608365592731) (lf 122608365592731)) (node (lf 8412634141899923931268) (lf 1022401787203895308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056363) (lf 114359275798548) (lf 2056363) (lf 2056363)) (node (lf 3539303) (lf 122059750768688) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1106053) (lf 918829990421299246) (lf 122060287901784) (lf 1106053)) (node (lf 3959808043) (lf 8043618184630142189620) (lf 3959808043) (lf 3959808043)) (node (lf 1761491) (lf 1022408385884373028) (lf 1761491) (lf 1761491)) (node (lf 17248755897) (lf 8560081966206000955414) (lf 17248755897) (lf 17248755897))) (node (node (lf 11879456911) (lf 1144016568860000314) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914795094032) (lf 1144034160575987766) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610379350219) (lf 140752253116508) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326221) (lf 1153011675298037792) (lf 3326221) (lf 3326221))) (node (node (lf 10671579283) (lf 138547525812336) (lf 10671579283) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 1035940071998275660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731273252903) (lf 1153006176531857422) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440961) (lf 122059750670372) (lf 3440961) (lf 3440961))) (node (node (lf 270353) (lf 1134993975838375966) (lf 270353) (lf 270353)) (node (lf 5973286983) (lf 124804099375118) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 140748226035732) (lf 1957999) (lf 1957999)) (node (lf 3391859) (lf 140750240546872) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155659) (lf 3473791) (lf 1153029269363392572) (lf 155659)) (node (lf 15369281699) (lf 7527109347266800336942) (lf 15369281699) (lf 15369281699)) (node (lf 14698520779) (lf 124805710135316) (lf 14698520779) (lf 14698520779)) (node (lf 974965) (lf 13960200212) (lf 974965) (lf 974965))) (node (node (lf 2885902347) (lf 837768495797583924) (lf 2885902347) (lf 2885902347)) (node (lf 11879620749) (lf 963869283820683316) (lf 11879620749) (lf 11879620749)) (node (lf 48934106488855) (lf 1022424879364341808) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050138345532) (lf 936857584211116054) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1243006692703223812) (lf 119855693643854) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339638464533) (lf 1035930175722340410) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980353229) (lf 8560009903114404757516) (lf 16980353229) (lf 16980353229)) (node (lf 3408159) (lf 999900283083882528) (lf 3408159) (lf 3408159))) (node (node (lf 14832607373) (lf 7896017198347805163550) (lf 14832607373) (lf 14832607373)) (node (lf 139650796044462) (lf 9371927891819419615318) (lf 139650796044462) (lf 139650796044462)) (node (lf 15638257833) (lf 936849887092736014) (lf 15638257833) (lf 15638257833)) (node (lf 3539279) (lf 990906278371622950) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1597579) (lf 918821194328277022) (lf 990900782424096838) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1035923578652573742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306960662733) (lf 1022413882503069718) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056371) (lf 855768601662275606) (lf 2056371) (lf 2056371))) (node (node (lf 1155211) (lf 1144013270325116980) (lf 1155211) (lf 1155211)) (node (lf 26941189349415) (lf 102259816349750) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609976631447) (lf 140754334220348) (lf 122609976631447) (lf 122609976631447)) (node (lf 141304358756543) (lf 8560027925209495666714) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 963857191877664902) (lf 1135024762902249558) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 31339772698647) (lf 1026922977138868282) (lf 31339772698647) (lf 31339772698647)) (node (lf 193520221224992) (lf 1153022669072302092) (lf 193520221224992) (lf 193520221224992)) (node (lf 3457327) (lf 936857584882204704) (lf 3457327) (lf 3457327))) (node (node (lf 105014166282395) (lf 8043618172535514284062) (lf 105014166282395) (lf 105014166282395)) (node (lf 13624729795) (lf 9372081016405773746266) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 990906276761010190) (lf 1958125) (lf 1958125)) (node (lf 3440993) (lf 114361961414704) (lf 3440993) (lf 3440993)))) (node (node (node (lf 581639) (lf 1134993975837704197) (lf 1044949475913433156) (lf 581639)) (node (lf 11879653543) (lf 918833285130797108) (lf 11879653543) (lf 11879653543)) (node (lf 14027423944) (lf 1022413883174158368) (lf 14027423944) (lf 14027423944)) (node (lf 2023639) (lf 936838892513165334) (lf 2023639) (lf 2023639))) (node (node (lf 783705509597364358) (lf 102263641718842) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131404458745999) (lf 7516831798) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564384969) (lf 124808530018374) (lf 14564384969) (lf 14564384969)) (node (lf 3383707) (lf 972891879056801818) (lf 3383707) (lf 3383707))) (node (node (lf 12416458905) (lf 1035953267547095140) (lf 12416458905) (lf 12416458905)) (node (lf 11585104750433446281242) (lf 8486466156383682871372) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 107598678076773038304280644) (lf 140752387670028) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277113) (lf 6789194542823244169252) (lf 3277113) (lf 3277113))) (node (node (lf 122608365592719) (lf 1144001175227056158) (lf 122608365592719) (lf 122608365592719)) (node (lf 56630687948871) (lf 1022413881831981068) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194661) (lf 114359544266772) (lf 7584194661) (lf 7584194661)) (node (lf 3359083) (lf 999920075367219248) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1646727) (lf 963865983540641797) (lf 1044956073788506204) (lf 1646727)) (node (lf 1433771) (lf 9297996781644673400884) (lf 1433771) (lf 1433771)) (node (lf 14698602707) (lf 124807321780260) (lf 14698602707) (lf 14698602707)) (node (lf 140753998905528) (lf 936849887629606934) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 14026940557) (lf 963882479369502796) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 1144039658134208566) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 936826797213990924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260687) (lf 936839992695898144) (lf 3260687) (lf 3260687))) (node (node (lf 12550627475) (lf 1144052852743716988) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 9372081008709192351820) (lf 68723570860085) (lf 68723570860085)) (node (lf 131407277777063) (lf 999887087736193038) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 6789194543922755797030) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 6862999539014284247086) (lf 1335331) (lf 1335331)) (node (lf 7047159881) (lf 1022413881966198798) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 1044926379994693652) (lf 7584210991) (lf 7584210991)) (node (lf 3539315) (lf 936857586492817464) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548899) (lf 783713199668314119) (lf 990906279848017980) (lf 548899)) (node (lf 8412526037914533249156) (lf 8486340039101441851438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 981896882577490058) (lf 107758783856660) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974947) (lf 114362363183124) (lf 974947) (lf 974947))) (node (node (lf 13624254603) (lf 98965106835508) (lf 13624254603) (lf 13624254603)) (node (lf 15906250893) (lf 981883682330198068) (lf 15906250893) (lf 15906250893)) (node (lf 12618104419557713788950) (lf 140752723509296) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1153060609606779068) (lf 122059750555670) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1237015) (lf 9060614222) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 8043744288718243676218) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202699612375) (lf 6494001588452941152268) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178789) (lf 936852087323983904) (lf 3178789) (lf 3178789))) (node (node (lf 990895282853200012) (lf 810734801861902366) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4094107697) (lf 9298194958719975735382) (lf 4094107697) (lf 4094107697)) (node (lf 909421) (lf 936852086116024334) (lf 909421) (lf 909421)) (node (lf 3211609) (lf 1153042462026727462) (lf 3211609) (lf 3211609)))) (node (node (node (lf 7158066364012550996100) (lf 86866653331463) (lf 14899871934) (lf 7158066364012550996100)) (node (lf 1384489) (lf 8043744282121173909550) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 124809469149206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1126035161941164210) (lf 6051252714582900473878) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 13758505101) (lf 117656804573238) (lf 13758505101) (lf 13758505101)) (node (lf 11142328842871013457934) (lf 102262098051126) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 135804116066455) (lf 16846143678) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099734106302) (lf 999895884634652698) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2214797335) (lf 1144031962157006934) (lf 2214797335) (lf 2214797335)) (node (lf 11437512780695877238806) (lf 9298194943326812946490) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 843875) (lf 114361961119756) (lf 843875) (lf 843875)) (node (lf 3309873) (lf 122059750637600) (lf 3309873) (lf 3309873))) (node (node (lf 122606352326807) (lf 9371783745845017919518) (lf 122606352326807) (lf 122606352326807)) (node (lf 11953940559313576148996) (lf 1144039658134306916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941675) (lf 1153040261392826382) (lf 1941675) (lf 1941675)) (node (lf 3539297) (lf 7305793455477668479024) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1630343) (lf 1144001175226662917) (lf 122059750948934) (lf 1630343)) (node (lf 12416524453) (lf 1026919677798301748) (lf 12416524453) (lf 12416524453)) (node (lf 14027391120) (lf 138001461280800) (lf 14027391120) (lf 14027391120)) (node (lf 17249001705) (lf 8560036930209727168534) (lf 17249001705) (lf 17249001705))) (node (node (lf 1140973581) (lf 1035930177802911802) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 1026938369496236086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1794139) (lf 124809066971224) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 1153042461221421082) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 1144039658604183652) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 8412697194487219961932) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307766132933) (lf 122055320305678) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440955) (lf 936849888569131044) (lf 3440955) (lf 3440955))) (node (node (lf 8191210140627843072142) (lf 981871587702292510) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 127008023044291) (lf 1022424876948422668) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693645) (lf 792721498568917012) (lf 7315693645) (lf 7315693645)) (node (lf 3375473) (lf 936852088934596664) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1646725) (lf 1026916381478387758) (lf 140752388292696) (lf 1646725)) (node (lf 11745452195) (lf 8043699249423435006004) (lf 11745452195) (lf 11745452195)) (node (lf 14698569875) (lf 124808529739812) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 1153022669743390742) (lf 1040507) (lf 1040507))) (node (node (lf 7674638256168252850316) (lf 981896878013235276) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3691405347) (lf 139646433361974) (lf 3691405347) (lf 3691405347)) (node (lf 9224371956382669815962) (lf 114358604693516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 6789194540624220913696) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 783713200205316126) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 1135026961187029070) (lf 12685107381) (lf 12685107381)) (node (lf 9076870068535266394278) (lf 1153011674090078222) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 936849888703348774) (lf 3162439) (lf 3162439))) (node (node (lf 12013838499) (lf 8043591159733843034158) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 124808529559566) (lf 15638012103) (lf 15638012103)) (node (lf 8523735119) (lf 114361020842004) (lf 8523735119) (lf 8523735119)) (node (lf 3219847) (lf 122059750834232) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 810734797835190279) (lf 1153040264479834172) (lf 1335429)) (node (lf 56628540137507) (lf 918829986730311726) (lf 56628540137507) (lf 56628540137507)) (node (lf 12249124496039062568972) (lf 118753900298260) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811059) (lf 120960238452756) (lf 811059) (lf 811059))) (node (node (lf 11476885643) (lf 1026919680013271092) (lf 11476885643) (lf 11476885643)) (node (lf 15906349197) (lf 1026919678603984948) (lf 15906349197) (lf 15906349197)) (node (lf 119311441748119) (lf 1044959920468590648) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884832141422) (lf 999920073622388758) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 84022336846697872777953286) (lf 981902375437156438) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740197) (lf 9298122885732774887482) (lf 101716973740197) (lf 101716973740197)) (node (lf 139652943790294) (lf 936845488911941644) (lf 139652943790294) (lf 139652943790294)) (node (lf 3309861) (lf 114361961283616) (lf 3309861) (lf 3309861))) (node (node (lf 18144022454295) (lf 86866653528094) (lf 18144022454295) (lf 18144022454295)) (node (lf 175925887434800) (lf 9372081014206750490710) (lf 175925887434800) (lf 175925887434800)) (node (lf 892971) (lf 114361961136142) (lf 892971) (lf 892971)) (node (lf 3391835) (lf 8560118009296671146032) (lf 3391835) (lf 3391835)))) (node (node (node (lf 565253) (lf 981871589111578654) (lf 140751985426520) (lf 565253)) (node (lf 7046766631) (lf 9298140893534214635566) (lf 7046766631) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 1022425977399590938) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800679) (lf 855771900197208086) (lf 8523800679) (lf 8523800679))) (node (node (lf 43433863536651) (lf 8926396470) (lf 43433863536651) (lf 43433863536651)) (node (lf 105015240155303) (lf 1026932871938015286) (lf 105015240155303) (lf 105015240155303)) (node (lf 9076770979996205891734) (lf 17181728958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249059068) (lf 855787293628661786) (lf 17249059068) (lf 17249059068))) (node (node (lf 3825410069) (lf 119855693824090) (lf 3825410069) (lf 3825410069)) (node (lf 3825639449) (lf 9372080998813587701818) (lf 3825639449) (lf 3825639449)) (node (lf 1892579) (lf 936857583540027404) (lf 1892579) (lf 1892579)) (node (lf 3522869) (lf 1153040262600785952) (lf 3522869) (lf 3522869))) (node (node (lf 105014032031895) (lf 918821192918990878) (lf 105014032031895) (lf 105014032031895)) (node (lf 15369543875) (lf 1144052852273938544) (lf 15369543875) (lf 15369543875)) (node (lf 1958059) (lf 1153049057485979662) (lf 1958059) (lf 1958059)) (node (lf 3359079) (lf 936857585955946544) (lf 3359079) (lf 3359079)))) (node (node (node (lf 598033) (lf 810743593928343557) (lf 999917877820325958) (lf 598033)) (node (lf 15637881001) (lf 1144013269854765108) (lf 15637881001) (lf 15637881001)) (node (lf 5839151171) (lf 124809469231136) (lf 5839151171) (lf 5839151171)) (node (lf 16577798329) (lf 855780696290361366) (lf 16577798329) (lf 16577798329))) (node (node (lf 3288473613) (lf 102262098051079) (lf 3288473613) (lf 3288473613)) (node (lf 3288719401) (lf 1144031961552699446) (lf 3288719401) (lf 3288719401)) (node (lf 12765696388745191309338) (lf 138004280246376) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3195149) (lf 7231862355198526914592) (lf 3195149) (lf 3195149))) (node (node (lf 50031738707979) (lf 1144040758250029158) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029098) (lf 9371927886321861476428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8707908163813707907236) (lf 936831195394785294) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244349) (lf 140750240383012) (lf 3244349) (lf 3244349))) (node (node (lf 2214846489) (lf 9298185920734395400222) (lf 2214846489) (lf 2214846489)) (node (lf 1035945575462789254) (lf 124809469067276) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941733) (lf 114359946969108) (lf 1941733) (lf 1941733)) (node (lf 3482023) (lf 972881985465417784) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1384601) (lf 95666572230702) (lf 1384601) (lf 1384601)) (node (lf 12550758539) (lf 9298077846437966217268) (lf 12550758539) (lf 12550758539)) (node (lf 14832836805) (lf 1022425978204897318) (lf 14832836805) (lf 14832836805)) (node (lf 2089211) (lf 8560136009401529499670) (lf 2089211) (lf 2089211))) (node (node (lf 1812127763) (lf 1135019264605519877) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 8043699252721969889338) (lf 12550824099) (lf 12550824099)) (node (lf 68725718605901) (lf 6789077436038792790028) (lf 68725718605901) (lf 68725718605901)) (node (lf 3211543) (lf 999895885037305888) (lf 3211543) (lf 3211543))) (node (node (lf 12684894363) (lf 7895990176750040891422) (lf 12684894363) (lf 12684894363)) (node (lf 16980091061) (lf 1135033558256894030) (lf 16980091061) (lf 16980091061)) (node (lf 62129454243941) (lf 1153012773601722382) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391821) (lf 999902482509824038) (lf 3391821) (lf 3391821))) (node (node (lf 1351717) (lf 9297969756748374245422) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 140747018625038) (lf 14564335817) (lf 14564335817)) (node (lf 16040911023) (lf 114361557778452) (lf 16040911023) (lf 16040911023)) (node (lf 3441021) (lf 1153042463234687032) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 1044939579771912252) (lf 155655)) (node (lf 10773348927599102173188) (lf 1026916379263418414) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 6107537483) (lf 124805307432980) (lf 6107537483) (lf 6107537483)) (node (lf 1657386792662171696) (lf 122058407641108) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1006739467) (lf 1144009971924451374) (lf 1006739467) (lf 1006739467)) (node (lf 11476967565) (lf 1135006070466002996) (lf 11476967565) (lf 11476967565)) (node (lf 14765719748) (lf 140752723427366) (lf 14765719748) (lf 14765719748)) (node (lf 14020088513050675347548) (lf 1044939577221775382) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14161240211) (lf 1144026463994478599) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 9371864826031473524794) (lf 33538930286629) (lf 33538930286629)) (node (lf 139103053766861) (lf 7305631306099873546252) (lf 139103053766861) (lf 139103053766861)) (node (lf 3244315) (lf 7305739403486046912544) (lf 3244315) (lf 3244315))) (node (node (lf 12684894349) (lf 6862999530218191224862) (lf 12684894349) (lf 12684894349)) (node (lf 140200551866527) (lf 8486484176279750525014) (lf 140200551866527) (lf 140200551866527)) (node (lf 13282160193960214593576) (lf 1153018271159943182) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3440975) (lf 1044939578295517222) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1597575) (lf 837756401035460638) (lf 114362364182596) (lf 1597575)) (node (lf 127005338443943) (lf 9371864819434403758126) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510062301381) (lf 17181925396) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023603) (lf 127558247841812) (lf 2023603) (lf 2023603))) (node (node (lf 9887797105876965343236) (lf 98965107114036) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062952877562298508) (lf 1144013269855240244) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 119311441649815) (lf 124809469460540) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358953151) (lf 999887088541499418) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 711652314142883974) (lf 1135024762163740677) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101167217918116) (lf 9298140900131284402234) (lf 101167217918116) (lf 101167217918116)) (node (lf 6241853473) (lf 936849886958518284) (lf 6241853473) (lf 6241853473)) (node (lf 3359023) (lf 7305793446681575456800) (lf 3359023) (lf 3359023))) (node (node (lf 1288047087694561294) (lf 7527109338470707314718) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 4765294659) (lf 9298194960918998990938) (lf 4765294659) (lf 4765294659)) (node (lf 811051) (lf 936857583674245134) (lf 811051) (lf 811051)) (node (lf 3318163) (lf 1153024870511509552) (lf 3318163) (lf 3318163)))) (node (node (node (lf 122887) (lf 86870344990750) (lf 936857587298123844) (lf 122887)) (node (lf 7046832169) (lf 1135002771931398190) (lf 7046832169) (lf 7046832169)) (node (lf 1504262753983479822) (lf 140754333941786) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7986667575) (lf 999887088273063958) (lf 7986667575) (lf 7986667575))) (node (node (lf 96217938911371) (lf 918836583665713157) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221903) (lf 119852807864374) (lf 131403519221903) (lf 131403519221903)) (node (lf 5973401625) (lf 124809469526084) (lf 5973401625) (lf 5973401625)) (node (lf 3416479) (lf 1044939577490210842) (lf 3416479) (lf 3416479))) (node (node (lf 10805780631) (lf 1135026961925505114) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 1144026463994495052) (lf 1531963) (lf 1531963)) (node (lf 59930430971973) (lf 140751448145932) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522871) (lf 1153049058693939232) (lf 3522871) (lf 3522871))) (node (node (lf 105014031999119) (lf 1026907583170592798) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 1022405085738827788) (lf 1630279) (lf 1630279)) (node (lf 1663147) (lf 972859988789870612) (lf 1663147) (lf 1663147)) (node (lf 3211625) (lf 1044949474571255856) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1187975) (lf 918829990555516974) (lf 1044953874765250648) (lf 1187975)) (node (lf 3154468875) (lf 8412553066105004310580) (lf 3154468875) (lf 3154468875)) (node (lf 1794259) (lf 1022413883442593828) (lf 1794259) (lf 1794259)) (node (lf 15638143161) (lf 1153018271696814102) (lf 15638143161) (lf 15638143161))) (node (node (lf 14026940559) (lf 112159112151116) (lf 14026940559) (lf 14026940559)) (node (lf 11879702697) (lf 1035953265466703926) (lf 11879702697) (lf 11879702697)) (node (lf 122610379350171) (lf 127558584352872) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162383) (lf 6789149504627947126816) (lf 3162383) (lf 3162383))) (node (node (lf 10671579275) (lf 139646903238768) (lf 10671579275) (lf 10671579275)) (node (lf 1548349) (lf 9298194953222417596492) (lf 1548349) (lf 1548349)) (node (lf 108203214782563847118798918) (lf 6125039686479826386958) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473729) (lf 1044949473765949476) (lf 3473729) (lf 3473729))) (node (node (lf 10805829785) (lf 1144001175227334686) (lf 10805829785) (lf 10805829785)) (node (lf 7047028807) (lf 1022405085873045518) (lf 7047028807) (lf 7047028807)) (node (lf 7584211047) (lf 882795691481792532) (lf 7584211047) (lf 7584211047)) (node (lf 3424627) (lf 7305793459875714990136) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286731) (lf 3506559) (lf 936857586761252924) (lf 286731)) (node (lf 12148088997) (lf 837765193437495342) (lf 12148088997) (lf 12148088997)) (node (lf 13758980235) (lf 124806381305876) (lf 13758980235) (lf 13758980235)) (node (lf 958563) (lf 118760007204884) (lf 958563) (lf 958563))) (node (node (lf 9597722763) (lf 918833288956182580) (lf 9597722763) (lf 9597722763)) (node (lf 15906250917) (lf 9298122882434240004148) (lf 15906250917) (lf 15906250917)) (node (lf 47834326425623) (lf 124808529838128) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852565098911132447113276) (lf 1153030366324899862) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10182836929063844724740) (lf 119855827861582) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325255864341) (lf 102262098214970) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810637) (lf 1153009474932572172) (lf 1810637) (lf 1810637)) (node (lf 3473695) (lf 8560118000500578123808) (lf 3473695) (lf 3473695))) (node (node (lf 103364831690892) (lf 8043591150937750011934) (lf 103364831690892) (lf 103364831690892)) (node (lf 139650796044446) (lf 1026938370301657174) (lf 139650796044446) (lf 139650796044446)) (node (lf 15638241481) (lf 999900281875922958) (lf 15638241481) (lf 15638241481)) (node (lf 3408215) (lf 122059750686758) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335443) (lf 918821190502694919) (lf 140750777466950) (lf 1335443)) (node (lf 1035920284480454790) (lf 95665028448302) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301325) (lf 1022424877619511318) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859795) (lf 936833394954944534) (lf 1859795) (lf 1859795))) (node (node (lf 13758472331) (lf 112159112134710) (lf 13758472331) (lf 13758472331)) (node (lf 26941189349391) (lf 981886979388424246) (lf 26941189349391) (lf 26941189349391)) (node (lf 118211661586583) (lf 124807724646468) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310257855) (lf 8560036932408750424090) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 963857191810515078) (lf 1144031961552699397) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11437233557518980268054) (lf 9298185936127558189114) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 23623073824) (lf 936852085981806604) (lf 23623073824) (lf 23623073824)) (node (lf 3506479) (lf 8560181050895361425440) (lf 3506479) (lf 3506479))) (node (node (lf 122606352326811) (lf 8486340030305348829214) (lf 122606352326811) (lf 122606352326811)) (node (lf 14161600707) (lf 1035953266137808996) (lf 14161600707) (lf 14161600707)) (node (lf 1941731) (lf 122059750490126) (lf 1941731) (lf 1941731)) (node (lf 3473761) (lf 122058542809136) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1171591) (lf 1134993976442454046) (lf 140751448604740) (lf 1171591)) (node (lf 12416524455) (lf 98961281433652) (lf 12416524455) (lf 12416524455)) (node (lf 114912656949392) (lf 1022418281220735008) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114783975) (lf 855775198732140566) (lf 17114783975) (lf 17114783975))) (node (node (lf 783713206245908614) (lf 963872583764852794) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7010555477762724118670) (lf 138546787237942) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564384921) (lf 124809469542470) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 122059750588442) (lf 3178761) (lf 3178761))) (node (node (lf 14563942553) (lf 125353251962980) (lf 14563942553) (lf 14563942553)) (node (lf 11585104750433446215706) (lf 963882477960216652) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 107598678076773038304280612) (lf 1153049057351761932) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309881) (lf 936845490522554404) (lf 3309881) (lf 3309881))) (node (node (lf 7010483411371519295630) (lf 963857189192777758) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 98531217821732469624815622) (lf 1022418279878557708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389533805) (lf 1044919782924828692) (lf 8389533805) (lf 8389533805)) (node (lf 3391851) (lf 1153042462697816112) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1187973) (lf 963865986695086126) (lf 140752254009436) (lf 1187973)) (node (lf 1400995) (lf 9371783757939645825076) (lf 1400995) (lf 1400995)) (node (lf 14430134467) (lf 1022424878559035428) (lf 14430134467) (lf 14430134467)) (node (lf 135255501242552) (lf 8117396137233185439766) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 11879587985) (lf 963882476215304199) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 126451354222646) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029675162) (lf 1152999579327774732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 999890387479085088) (lf 3178773) (lf 3178773))) (node (node (lf 14698111123) (lf 1144052852273938439) (lf 14698111123) (lf 14698111123)) (node (lf 8389107765) (lf 117655261069390) (lf 8389107765) (lf 8389107765)) (node (lf 128108608413863) (lf 8560009904213916385294) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 6936768496512700645414) (lf 3227973) (lf 3227973))) (node (node (lf 2617548835) (lf 7527082325669036064814) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 1022424877082640398) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 828759092217905172) (lf 8523735143) (lf 8523735143)) (node (lf 3252619) (lf 8117459206319666413624) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 783713205641134110) (lf 122059750867004) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 837765195719196718) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 124807723646996) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 114362497417236) (lf 974931) (lf 974931))) (node (node (lf 10403045515) (lf 963869285229969460) (lf 10403045515) (lf 10403045515)) (node (lf 12684927117) (lf 9298140896832749518900) (lf 12684927117) (lf 12684927117)) (node (lf 12618104419007622332438) (lf 1022420481854636088) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1139548160517701820) (lf 1044949472826425366) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 30238650343447) (lf 138547391594574) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593337364) (lf 8412679170193105797178) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610245099679) (lf 8560036924712169029644) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195173) (lf 999902482107170848) (lf 3195173) (lf 3195173))) (node (node (lf 120958896783500) (lf 9297969747952281223198) (lf 120958896783500) (lf 120958896783500)) (node (lf 4094107681) (lf 9371981935014948159574) (lf 4094107681) (lf 4094107681)) (node (lf 893027) (lf 999902480899211278) (lf 893027) (lf 893027)) (node (lf 3277145) (lf 6936804530807277813808) (lf 3277145) (lf 3277145)))) (node (node (node (lf 106501) (lf 86870478929950) (lf 127557309022312) (lf 106501)) (node (lf 2751782949) (lf 963865985285799982) (lf 2751782949) (lf 2751782949)) (node (lf 8117504253868195217548) (lf 1044959918186889238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566565) (lf 6125039690877872898070) (lf 8389566565) (lf 8389566565))) (node (node (lf 1679501) (lf 119855693643830) (lf 1679501) (lf 1679501)) (node (lf 11142328842320922066958) (lf 1135009369000722486) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 9076798002144061571270) (lf 127558584090728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099733975230) (lf 1153018271965249562) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3825410071) (lf 1026940570734198874) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 9371981919621785370682) (lf 1515577) (lf 1515577)) (node (lf 811075) (lf 1044939576550686732) (lf 811075) (lf 811075)) (node (lf 3375413) (lf 1044949473497514016) (lf 3375413) (lf 3375413))) (node (node (lf 105014166282383) (lf 918821190637289502) (lf 105014166282383) (lf 105014166282383)) (node (lf 13490495683) (lf 9372081021903331885156) (lf 13490495683) (lf 13490495683)) (node (lf 1958115) (lf 999920073085517838) (lf 1958115) (lf 1958115)) (node (lf 3391845) (lf 936856486444302384) (lf 3391845) (lf 3391845)))) (node (node (node (lf 204807) (lf 1144001175697211422) (lf 1044949476047650886) (lf 204807)) (node (lf 15637749925) (lf 1035926877187260468) (lf 15637749925) (lf 15637749925)) (node (lf 114912656949392) (lf 1022424878290599968) (lf 114912656949392) (lf 114912656949392)) (node (lf 17249001689) (lf 1153012774138593302) (lf 17249001689) (lf 17249001689))) (node (node (lf 2214731791) (lf 1035930177937129530) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715618958) (lf 1035945568885194806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51133398278171) (lf 14899871843) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293449) (lf 140752387784730) (lf 3293449) (lf 3293449))) (node (node (lf 32437673615379) (lf 126452897808486) (lf 32437673615379) (lf 32437673615379)) (node (lf 103916399648923) (lf 8486484170782192386124) (lf 103916399648923) (lf 103916399648923)) (node (lf 128108474179749) (lf 140747017977870) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473723) (lf 8560118002699601379364) (lf 3473723) (lf 3473723))) (node (node (lf 8191210140077751713934) (lf 9298140884738121613342) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 963880284776317062) (lf 1022425976460066828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389501005) (lf 828750296124751892) (lf 8389501005) (lf 8389501005)) (node (lf 3408241) (lf 8560136028093227171896) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1253521) (lf 1035923580733145134) (lf 140752388325468) (lf 1253521)) (node (lf 12550791339) (lf 8412634130898297126964) (lf 12550791339) (lf 12550791339)) (node (lf 14832836819) (lf 1044959919126413348) (lf 14832836819) (lf 14832836819)) (node (lf 1007707) (lf 855787293360226326) (lf 1007707) (lf 1007707))) (node (node (lf 1204243) (lf 1026932874152804428) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 1144052852273938486) (lf 12550840499) (lf 12550840499)) (node (lf 1810525) (lf 1044912086343385100) (lf 1810525) (lf 1810525)) (node (lf 3293461) (lf 855780696961450016) (lf 3293461) (lf 3293461))) (node (node (lf 120409073901723) (lf 6862972508620426952734) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548475) (lf 125351842578510) (lf 1548475) (lf 1548475)) (node (lf 9076843046387410583718) (lf 7305658328797149446158) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260743) (lf 8560118003799113007142) (lf 3260743) (lf 3260743))) (node (node (lf 12013854883) (lf 8412526041208705155118) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 1022438071222370318) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 990888681219162132) (lf 8523735087) (lf 8523735087)) (node (lf 3375485) (lf 1044949475108126776) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597573) (lf 86865042718725) (lf 999920076172525628) (lf 1597573)) (node (lf 56628540203047) (lf 7896125293534955274286) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124504285601153036) (lf 15235530772) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 679987) (lf 14899871764) (lf 679987) (lf 679987))) (node (node (lf 13624369291) (lf 1026919677798285319) (lf 13624369291) (lf 13624369291)) (node (lf 846773498378748044) (lf 9298185932829023305780) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 122610110881991) (lf 1130531062167699512) (lf 122610110881991) (lf 122610110881991)) (node (lf 210015244730486) (lf 1153042460952985622) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 84023517438318590189256710) (lf 981902375571374166) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996995749) (lf 9371909862027747311674) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610177982622) (lf 1153018271025725452) (lf 122610177982622) (lf 122610177982622)) (node (lf 3162407) (lf 972881983854805024) (lf 3162407) (lf 3162407))) (node (node (lf 18144022454287) (lf 981871586225602590) (lf 18144022454287) (lf 18144022454287)) (node (lf 175925887434784) (lf 1026940569324912730) (lf 175925887434784) (lf 175925887434784)) (node (lf 909411) (lf 1044939576684904462) (lf 909411) (lf 909411)) (node (lf 3440987) (lf 1153022671488221232) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1155205) (lf 981871589245796382) (lf 122060556189788) (lf 1155205)) (node (lf 3288670245) (lf 9371927869829187059758) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898083468) (lf 124808529657882) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800663) (lf 7231844335302459260950) (lf 8523800663) (lf 8523800663))) (node (node (lf 43433863667727) (lf 9060614198) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 112157702848566) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798002144061472918) (lf 17181925566) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 936852086921330714) (lf 3162371) (lf 3162371))) (node (node (lf 5972893717) (lf 119855828041818) (lf 5972893717) (lf 5972893717)) (node (lf 11511025036863824265240) (lf 963882476215320652) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1859779) (lf 972891878117277708) (lf 1859779) (lf 1859779)) (node (lf 3408183) (lf 999920074293477408) (lf 3408183) (lf 3408183))) (node (node (lf 122606218076311) (lf 9298077834343338311710) (lf 122606218076311) (lf 122606218076311)) (node (lf 13758963909) (lf 1022395190134030348) (lf 13758963909) (lf 13758963909)) (node (lf 1859787) (lf 720658405899026452) (lf 1859787) (lf 1859787)) (node (lf 3408231) (lf 8560181059691454447664) (lf 3408231) (lf 3408231)))) (node (node (node (lf 598041) (lf 810743599364210734) (lf 1153040265150922822) (lf 598041)) (node (lf 8560118009301034123428) (lf 7527109350565335220276) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5839151123) (lf 1044959918857977888) (lf 5839151123) (lf 5839151123)) (node (lf 16577667257) (lf 7231916392896497319958) (lf 16577667257) (lf 16577667257))) (node (node (lf 3288604689) (lf 102263641997370) (lf 3288604689) (lf 3288604689)) (node (lf 7583703087) (lf 1026940568519524406) (lf 7583703087) (lf 7583703087)) (node (lf 104576584816600607743361050) (lf 17181573219) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 7305649331493499338784) (lf 3244301) (lf 3244301))) (node (node (lf 10404224882845061103626) (lf 138546787516421) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9224227824150620029082) (lf 1026932872743518284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1044961022799544484) (lf 999881590177972238) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3350935) (lf 936856485638996004) (lf 3350935) (lf 3350935))) (node (node (lf 2214846481) (lf 9371972897029367824414) (lf 2214846481) (lf 2214846481)) (node (lf 1035945575395639430) (lf 1044959917515800588) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484301) (lf 972865486348091412) (lf 16980484301) (lf 16980484301)) (node (lf 3506545) (lf 990896383974932536) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1646745) (lf 1135002771930857477) (lf 1646745) (lf 1646745)) (node (lf 11879669925) (lf 9371864822732938641460) (lf 11879669925) (lf 11879669925)) (node (lf 120960776290500) (lf 114360350171174) (lf 120960776290500) (lf 120960776290500)) (node (lf 2056411) (lf 1153024868766679062) (lf 2056411) (lf 2056411))) (node (node (lf 10403111059) (lf 1135019265209892940) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 8412634134196832010298) (lf 12550824083) (lf 12550824083)) (node (lf 8389369933) (lf 936831195260567564) (lf 8389369933) (lf 8389369933)) (node (lf 3227927) (lf 8560081971703559094304) (lf 3227927) (lf 3227927))) (node (node (lf 14832378011) (lf 8043564129339985739806) (lf 14832378011) (lf 14832378011)) (node (lf 16980091061) (lf 138546787516494) (lf 16980091061) (lf 16980091061)) (node (lf 57731273498665) (lf 6789194530728616263694) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457357) (lf 8560136018197622521894) (lf 3457357) (lf 3457357))) (node (node (lf 10773132748219717271556) (lf 837765192095285294) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15638077641) (lf 140752723230734) (lf 15638077641) (lf 15638077641)) (node (lf 17114718383) (lf 972878680487821332) (lf 17114718383) (lf 17114718383)) (node (lf 3473789) (lf 1044957171689521208) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 286727) (lf 3408255) (lf 140750240579644) (lf 286727)) (node (lf 11342749859) (lf 95665028251694) (lf 11342749859) (lf 11342749859)) (node (lf 6107553867) (lf 137999446966292) (lf 6107553867) (lf 6107553867)) (node (lf 1657386792662138928) (lf 1044938474622779412) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1812045835) (lf 98965106638900) (lf 1812045835) (lf 1812045835)) (node (lf 12684976269) (lf 1144013269854961716) (lf 12684976269) (lf 12684976269)) (node (lf 1761367) (lf 1022418282294476848) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675347516) (lf 140750240268310) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 945853788618670227) (lf 117656670355534) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 33538930286613) (lf 963872580610670650) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832853197) (lf 936836692818788364) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 936849888300695584) (lf 3277083) (lf 3277083))) (node (node (lf 14832377997) (lf 7527082316872943042590) (lf 14832377997) (lf 14832377997)) (node (lf 140200551768223) (lf 981902374027870294) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638257893) (lf 6936804512115580141582) (lf 15638257893) (lf 15638257893)) (node (lf 3457359) (lf 140750240399398) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1204363) (lf 837756396002066439) (lf 114362498400326) (lf 1204363)) (node (lf 127005338427555) (lf 963865983540903982) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323589) (lf 1022405086409916438) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056419) (lf 17181687828) (lf 2056419) (lf 2056419))) (node (node (lf 1207006482650996740) (lf 1135006071070359604) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1062952877964951692) (lf 9372080995515052818484) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 135804250415255) (lf 1044959920737026108) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358887647) (lf 1153009475872096282) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7895918115861830975622) (lf 1135024762768031830) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103366241173668) (lf 9371927876426256826426) (lf 103366241173668) (lf 103366241173668)) (node (lf 23623073880) (lf 999900281741705228) (lf 23623073880) (lf 23623073880)) (node (lf 3408175) (lf 936856485370560544) (lf 3408175) (lf 3408175))) (node (node (lf 88521357615255) (lf 837756397344473118) (lf 88521357615255) (lf 88521357615255)) (node (lf 13356277955) (lf 1135026961187209306) (lf 13356277955) (lf 13356277955)) (node (lf 614443) (lf 1153030365788028942) (lf 614443) (lf 614443)) (node (lf 3375457) (lf 882809992380973104) (lf 3375457) (lf 3375457)))) (node (node (node (lf 188423) (lf 86868935032839) (lf 972891881875374148) (lf 188423)) (node (lf 7046897705) (lf 9372080992216517935150) (lf 7046897705) (lf 7046897705)) (node (lf 1504262753983447054) (lf 1022407286104293408) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 2089207) (lf 8560009908611962896406) (lf 2089207) (lf 2089207))) (node (node (lf 6420178585566483398790) (lf 918836583665713159) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105904783) (lf 125351037091894) (lf 105015105904783) (lf 105015105904783)) (node (lf 1549287205854838808) (lf 1044959921273897028) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3514795) (lf 140750240301082) (lf 3514795) (lf 3514795))) (node (node (lf 12416393367) (lf 1144034161046044762) (lf 12416393367) (lf 12416393367)) (node (lf 33539064422427) (lf 8043744298613848326220) (lf 33539064422427) (lf 33539064422427)) (node (lf 64328477483045) (lf 1153042460281896972) (lf 64328477483045) (lf 64328477483045)) (node (lf 3178809) (lf 936839992964333604) (lf 3178809) (lf 3178809))) (node (node (lf 122606218043535) (lf 86868935426078) (lf 122606218043535) (lf 122606218043535)) (node (lf 47834058006599) (lf 1022407284762116108) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444023323630321834) (lf 122055857192980) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3260777) (lf 140751448440880) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1253511) (lf 95666437734446) (lf 140751985573976) (lf 1253511)) (node (lf 3959775267) (lf 8486340042399976734772) (lf 3959775267) (lf 3959775267)) (node (lf 1728707) (lf 1022418281489170468) (lf 1728707) (lf 1728707)) (node (lf 140753999036632) (lf 855785094336938006) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 10805715085) (lf 112159246368844) (lf 10805715085) (lf 10805715085)) (node (lf 11879702673) (lf 125351842578486) (lf 11879702673) (lf 11879702673)) (node (lf 122610245066907) (lf 17181728990) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 7231871362397781671968) (lf 3211535) (lf 3211535))) (node (node (lf 12550660251) (lf 139647037456496) (lf 12550660251) (lf 12550660251)) (node (lf 4094124085) (lf 1135019264605814860) (lf 4094124085) (lf 4094124085)) (node (lf 108203214782563847118798886) (lf 6789122473134578204686) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 140751448342564) (lf 3522881) (lf 3522881))) (node (node (lf 10805829777) (lf 9372080983420424912926) (lf 10805829777) (lf 10805829777)) (node (lf 5973286981) (lf 1022407284896333838) (lf 5973286981) (lf 5973286981)) (node (lf 8523751535) (lf 114360215437332) (lf 8523751535) (lf 8523751535)) (node (lf 3473779) (lf 936856486981173304) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548875) (lf 3539327) (lf 1153030368875036732) (lf 548875)) (node (lf 15369314469) (lf 7896044228741662457902) (lf 15369314469) (lf 15369314469)) (node (lf 14698504387) (lf 124806918242324) (lf 14698504387) (lf 14698504387)) (node (lf 958547) (lf 127556100358164) (lf 958547) (lf 958547))) (node (node (lf 10403029131) (lf 918833289090400308) (lf 10403029131) (lf 10403029131)) (node (lf 12685025421) (lf 9371909858729212428340) (lf 12685025421) (lf 12685025421)) (node (lf 65426780905495) (lf 1022438073504071728) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153060609606910172) (lf 972891878788366358) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1243022085866012676) (lf 126452897726542) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 33538661720085) (lf 1135009369000886330) (lf 33538661720085) (lf 33538661720085)) (node (lf 2072797) (lf 7231862344203410636812) (lf 2072797) (lf 2072797)) (node (lf 3490079) (lf 1153022670414479392) (lf 3490079) (lf 3490079))) (node (node (lf 120957017735308) (lf 8412526032412612132894) (lf 120957017735308) (lf 120957017735308)) (node (lf 1144019321196232862) (lf 9298185951520720978006) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15638241449) (lf 8560117990604973473806) (lf 15638241449) (lf 15638241449)) (node (lf 3424599) (lf 1044949473900167206) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 918821194462494750) (lf 118761216000088) (lf 1597587)) (node (lf 1035923583082487942) (lf 1135002771931119662) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306155323533) (lf 1022425977131155478) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 8559982887014198624278) (lf 1859763) (lf 1859763))) (node (node (lf 13758472331) (lf 9060335670) (lf 13758472331) (lf 13758472331)) (node (lf 26941189316623) (lf 1026922976333217846) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609976533143) (lf 13960200291) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203773386943) (lf 855780696558796826) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1253401) (lf 1144031962022789206) (lf 1253401) (lf 1253401)) (node (lf 11437512781245968695334) (lf 9371972912422530613306) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 23623041056) (lf 8560136003903971360780) (lf 23623041056) (lf 23623041056)) (node (lf 3522863) (lf 1153030366995988512) (lf 3522863) (lf 3522863))) (node (node (lf 88521357582479) (lf 837756399626174494) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 9298194966416557129828) (lf 1613893) (lf 1613893)) (node (lf 2056429) (lf 1044949472289554446) (lf 2056429) (lf 2056429)) (node (lf 3490145) (lf 1044939578966605872) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1237127) (lf 1134993975837704199) (lf 972891882009591878) (lf 1237127)) (node (lf 15637749927) (lf 963869282075590708) (lf 15637749927) (lf 15637749927)) (node (lf 114912656949392) (lf 1022420480244023328) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114783959) (lf 7305658333195195957270) (lf 17114783959) (lf 17114783959))) (node (node (lf 783713206178758790) (lf 981886982274367546) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959783715651750) (lf 139646433083446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777865) (lf 1044959921408114758) (lf 1777865) (lf 1777865)) (node (lf 3211529) (lf 1044949473094860826) (lf 3211529) (lf 3211529))) (node (node (lf 14564139161) (lf 1135032459349426276) (lf 14564139161) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 9298122895628379537484) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598382910851810972958756) (lf 720654007852498958) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3359035) (lf 8560081973902582349860) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627843104918) (lf 9298122870339612098590) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127007083520195) (lf 1022420478901846028) (lf 127007083520195) (lf 127007083520195)) (node (lf 7584194637) (lf 738678302235164692) (lf 7584194637) (lf 7584194637)) (node (lf 3457387) (lf 140752387964976) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1253509) (lf 963865983540641799) (lf 17181688016) (lf 1253509)) (node (lf 1532075) (lf 918833285265195060) (lf 1532075) (lf 1532075)) (node (lf 14430134419) (lf 1022425978070679588) (lf 14430134419) (lf 14430134419)) (node (lf 140753059381432) (lf 999900282412793878) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 14027071633) (lf 963882479503720524) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 1135033558256894006) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029609626) (lf 720652908340871180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 8560036935707285307424) (lf 3195157) (lf 3195157))) (node (node (lf 12550627467) (lf 1144052852877934716) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656064114740) (lf 1135024762163740750) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 135805189808295) (lf 1153009475066789902) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260741) (lf 936845490656772134) (lf 3260741) (lf 3260741))) (node (node (lf 11208532131) (lf 810743595673223214) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 1022425976594284558) (lf 14027399367) (lf 14027399367)) (node (lf 7449927759) (lf 104465416192020) (lf 7449927759) (lf 7449927759)) (node (lf 3449251) (lf 972891881070067768) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 810734797835190277) (lf 1044949475376562236) (lf 1138821)) (node (lf 30239724216359) (lf 9297996778346138517550) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458639373) (lf 124807857881108) (lf 51132458639373) (lf 51132458639373)) (node (lf 974899) (lf 972886377069330452) (lf 974899) (lf 974899))) (node (node (lf 11476787339) (lf 981883683739484212) (lf 11476787339) (lf 11476787339)) (node (lf 15906349221) (lf 9371927873127721943092) (lf 15906349221) (lf 15906349221)) (node (lf 122610110882003) (lf 1022424879901212728) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089087) (lf 140751448227862) (lf 2089087) (lf 2089087))) (node (node (lf 47832446984211) (lf 138547525812302) (lf 47832446984211) (lf 47832446984211)) (node (lf 93091568025196665124454420) (lf 8486466146488078221370) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 140202699612319) (lf 6789194529629104635916) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227941) (lf 8560136014899087638560) (lf 3227941) (lf 3227941))) (node (node (lf 120958896832652) (lf 9371756724247253647390) (lf 120958896832652) (lf 120958896832652)) (node (lf 4094042145) (lf 1135024762163953750) (lf 4094042145) (lf 4094042145)) (node (lf 1007725) (lf 8560136005003482988558) (lf 1007725) (lf 1007725)) (node (lf 3342681) (lf 855785096081768496) (lf 3342681) (lf 3342681)))) (node (node (node (lf 172037) (lf 963857190602063902) (lf 17181573310) (lf 172037)) (node (lf 3288670247) (lf 9298122879135705120814) (lf 3288670247) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 140752723296278) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389566517) (lf 6493974572352735019030) (lf 8389566517) (lf 8389566517))) (node (node (lf 1171471) (lf 125353251864630) (lf 1171471) (lf 1171471)) (node (lf 105015240155307) (lf 112155421147190) (lf 105015240155307) (lf 105015240155307)) (node (lf 8191327264458147414166) (lf 138004280098920) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9408965512754617893054) (lf 936849887898042394) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5972893719) (lf 1026940570868416602) (lf 5972893719) (lf 5972893719)) (node (lf 3825655861) (lf 1135009369001164858) (lf 3825655861) (lf 3825655861)) (node (lf 811043) (lf 140750240186380) (lf 811043) (lf 811043)) (node (lf 3424565) (lf 140751448309792) (lf 3424565) (lf 3424565))) (node (node (lf 122606352326799) (lf 7896125284738862252062) (lf 122606352326799) (lf 122606352326799)) (node (lf 13758931139) (lf 1135033558256975974) (lf 13758931139) (lf 13758931139)) (node (lf 2056431) (lf 1153042460416114702) (lf 2056431) (lf 2056431)) (node (lf 3424613) (lf 8560172052492199690288) (lf 3424613) (lf 3424613)))) (node (node (node (lf 204817) (lf 1144001175226662919) (lf 140751448621126) (lf 204817)) (node (lf 12416589993) (lf 98963563135028) (lf 12416589993) (lf 12416589993)) (node (lf 1728595) (lf 124808529707040) (lf 1728595) (lf 1728595)) (node (lf 17249001657) (lf 6789194535126662774806) (lf 17249001657) (lf 17249001657))) (node (node (lf 3288473615) (lf 102262098051077) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 117655261069366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12765696388745191374922) (lf 15235530960) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3326217) (lf 1153049058291286042) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 1135033558861054054) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276699) (lf 981896876469731404) (lf 105015911276699) (lf 105015911276699)) (node (lf 1062977070778040516) (lf 5903633721598635327502) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3506491) (lf 936852087592419364) (lf 3506491) (lf 3506491))) (node (node (lf 1318945) (lf 9371927861033094037534) (lf 1318945) (lf 1318945)) (node (lf 1035937878814244998) (lf 124808529543180) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980484325) (lf 882793492458504212) (lf 16980484325) (lf 16980484325)) (node (lf 3441009) (lf 1153024871048380472) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1384593) (lf 1035923580867362862) (lf 1384593) (lf 1384593)) (node (lf 11745452171) (lf 8486421107193269551156) (lf 11745452171) (lf 11745452171)) (node (lf 14564352197) (lf 1022413883576811558) (lf 14564352197) (lf 14564352197)) (node (lf 1007675) (lf 936852086652895254) (lf 1007675) (lf 1007675))) (node (node (lf 1543675923) (lf 112159112429644) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 918836583800078394) (lf 12148170915) (lf 12148170915)) (node (lf 6241869901) (lf 5903633720499123699724) (lf 6241869901) (lf 6241869901)) (node (lf 3326229) (lf 7231916398394055458848) (lf 3326229) (lf 3326229))) (node (node (lf 8043618172539877081226) (lf 7527055295275178770462) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16980091067) (lf 1135032458745249870) (lf 16980091067) (lf 16980091067)) (node (lf 9076870067985174806694) (lf 936839991487938574) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342663) (lf 855787294433968166) (lf 3342663) (lf 3342663))) (node (node (lf 12013887651) (lf 8486313017503677579310) (lf 12013887651) (lf 12013887651)) (node (lf 14564270277) (lf 124809469083662) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 1044931877552914452) (lf 7449731119) (lf 7449731119)) (node (lf 3391869) (lf 140751448506424) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138823) (lf 86870344515614) (lf 1153042463503122492) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 8043699246124900122670) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082885) (lf 127558583386132) (lf 114912724082885) (lf 114912724082885)) (node (lf 111830139851395718072385586) (lf 127557308317716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7453250302387237781643) (lf 1026919680147488820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877965000868) (lf 9371972909123995729972) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 135804653084887) (lf 140752723574840) (lf 135804653084887) (lf 135804653084887)) (node (lf 210015244730478) (lf 140752387751958) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 84023517546404981246148614) (lf 1026938371710943318) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 8412697184591615311930) (lf 103916265447589) (lf 103916265447589)) (node (lf 1144036915530088606) (lf 6936804511016068513804) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3227943) (lf 990896382364319776) (lf 3227943) (lf 3227943))) (node (node (lf 18144022421519) (lf 1026907583170396190) (lf 18144022421519) (lf 18144022421519)) (node (lf 175925887369248) (lf 9298185953719744233562) (lf 175925887369248) (lf 175925887369248)) (node (lf 909387) (lf 140750240202766) (lf 909387) (lf 909387)) (node (lf 3473755) (lf 855787295105056816) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1351813) (lf 1026907585385365534) (lf 140752253861980) (lf 1351813)) (node (lf 3825541157) (lf 9298185929530488422446) (lf 3825541157) (lf 3825541157)) (node (lf 1504262753983479878) (lf 1044959918455324698) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 8523800631) (lf 7305631311597431685142) (lf 8523800631) (lf 8523800631))) (node (node (lf 81604190059559036492267526) (lf 138547391594550) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221927) (lf 1135019264605519926) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076798001593970114710) (lf 1022425980218163268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 1153024869035114522) (lf 3227907) (lf 3227907))) (node (node (lf 3825475609) (lf 1135026961187028997) (lf 3825475609) (lf 3825475609)) (node (lf 12416622761) (lf 981896874993238092) (lf 12416622761) (lf 12416622761)) (node (lf 1859747) (lf 990906276626792460) (lf 1859747) (lf 1859747)) (node (lf 3424567) (lf 1153042461624074272) (lf 3424567) (lf 3424567))) (node (node (lf 105014032031887) (lf 9371864810638310735902) (lf 105014032031887) (lf 105014032031887)) (node (lf 15369576645) (lf 124803965157388) (lf 15369576645) (lf 15369576645)) (node (lf 1859755) (lf 792716001010696212) (lf 1859755) (lf 1859755)) (node (lf 3424615) (lf 1153030368069730352) (lf 3424615) (lf 3424615)))) (node (node (node (lf 598057) (lf 95666571755566) (lf 1153042464174211142) (lf 598057)) (node (lf 1400875) (lf 837768491972378676) (lf 1400875) (lf 1400875)) (node (lf 6107586627) (lf 140752723378208) (lf 6107586627) (lf 6107586627)) (node (lf 17248887001) (lf 936845489583030294) (lf 17248887001) (lf 17248887001))) (node (node (lf 9731956877) (lf 1135009369605242938) (lf 9731956877) (lf 9731956877)) (node (lf 7583703081) (lf 119854284357686) (lf 7583703081) (lf 7583703081)) (node (lf 12765696388194831515674) (lf 17181728976) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260685) (lf 936838893184253984) (lf 3260685) (lf 3260685))) (node (node (lf 10404368998033136959498) (lf 138547391594608) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9224227824150619963546) (lf 9298185946023162839116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1062975421309026468) (lf 8559964868217642598414) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375425) (lf 936857585150640164) (lf 3375425) (lf 3375425))) (node (node (lf 270367) (lf 1035914783230836766) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 140752723214348) (lf 1646665) (lf 1646665)) (node (lf 2072813) (lf 122056528363540) (lf 2072813) (lf 2072813)) (node (lf 3539313) (lf 122058542874680) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1646761) (lf 1135002772535476270) (lf 1646761) (lf 1646761)) (node (lf 12685025451) (lf 981883680853704756) (lf 12685025451) (lf 12685025451)) (node (lf 14765719762) (lf 124808529756198) (lf 14765719762) (lf 14765719762)) (node (lf 2056379) (lf 114361961201686) (lf 2056379) (lf 2056379))) (node (node (lf 12013723795) (lf 1135019265344110668) (lf 12013723795) (lf 12013723795)) (node (lf 837768498751226002) (lf 8486421110491804434490) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14832853197) (lf 8559964867118130970636) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 1153018272367902752) (lf 3277079) (lf 3277079))) (node (node (lf 12684845197) (lf 783713204097630238) (lf 12684845197) (lf 12684845197)) (node (lf 2072765) (lf 139646433361998) (lf 2072765) (lf 2072765)) (node (lf 62129454243913) (lf 855780695753490446) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490125) (lf 1153024869840420902) (lf 3490125) (lf 3490125))) (node (node (lf 10773348921001831055364) (lf 918829986595913774) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638143177) (lf 140747018821646) (lf 15638143177) (lf 15638143177)) (node (lf 139654017630382) (lf 1044936275599491092) (lf 139654017630382) (lf 139654017630382)) (node (lf 3506557) (lf 140752388030520) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 548871) (lf 3441023) (lf 936856487249608764) (lf 548871)) (node (lf 12148056227) (lf 1135002771930923054) (lf 12148056227) (lf 12148056227)) (node (lf 13758980291) (lf 124805575901204) (lf 13758980291) (lf 13758980291)) (node (lf 1657386792527921200) (lf 140750105313300) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1812062219) (lf 837768495663366196) (lf 1812062219) (lf 1812062219)) (node (lf 12685025445) (lf 8043744285419708792884) (lf 12685025445) (lf 12685025445)) (node (lf 48934106587159) (lf 1022420481317765168) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020088513050675216444) (lf 936856484699471894) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10182836929063844724740) (lf 117656804573262) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325524332597) (lf 981886979388588090) (lf 64325524332597) (lf 64325524332597)) (node (lf 16980353243) (lf 999887087601975308) (lf 16980353243) (lf 16980353243)) (node (lf 3359007) (lf 7969822190140798730272) (lf 3359007) (lf 3359007))) (node (node (lf 14832607393) (lf 810734799580200990) (lf 14832607393) (lf 14832607393)) (node (lf 105015844126878) (lf 9298140915524447191126) (lf 105015844126878) (lf 105015844126878)) (node (lf 15638257865) (lf 7231952417295469838350) (lf 15638257865) (lf 15638257865)) (node (lf 3490127) (lf 936856485773213734) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335435) (lf 837756401169678366) (lf 972886383914582086) (lf 1335435)) (node (lf 783718705347707014) (lf 981880382318821422) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724033677) (lf 1022408384944848918) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 140753058463764) (lf 2056403) (lf 2056403))) (node (node (lf 9731940491) (lf 1135006071204577332) (lf 9731940491) (lf 9731940491)) (node (lf 1433647) (lf 918836583665713206) (lf 1433647) (lf 1433647)) (node (lf 122609976631495) (lf 140752723607612) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304358887615) (lf 936838892781600794) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 963853893275631750) (lf 1135024762163740679) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103366442524836) (lf 8486529196882861523002) (lf 103366442524836) (lf 103366442524836)) (node (lf 193520221224992) (lf 8560117989505461846028) (lf 193520221224992) (lf 193520221224992)) (node (lf 3440943) (lf 8560172043696106668064) (lf 3440943) (lf 3440943))) (node (node (lf 88521357615247) (lf 7896044219945569435678) (lf 88521357615247) (lf 88521357615247)) (node (lf 13624713411) (lf 1144034160576168026) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133264657432618) (lf 972891878251495438) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3408225) (lf 891817191635730480) (lf 3408225) (lf 3408225)))) (node (node (node (lf 319495) (lf 86870479208478) (lf 122059750932548) (lf 319495)) (node (lf 11342766245) (lf 837768490630168628) (lf 11342766245) (lf 11342766245)) (node (lf 12322920480632667160590) (lf 1022408385615937568) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023655) (lf 1153009475603660822) (lf 2023655) (lf 2023655))) (node (node (lf 711647915559436422) (lf 102263507501114) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015105872015) (lf 126450682937398) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777879) (lf 140752723673156) (lf 1777879) (lf 1777879)) (node (lf 3547567) (lf 936857584479551514) (lf 3547567) (lf 3547567))) (node (node (lf 14563877015) (lf 1144034161180262490) (lf 14563877015) (lf 14563877015)) (node (lf 11585104750433446281258) (lf 8412679180088710447180) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 57731139018789) (lf 1044957168736731148) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211577) (lf 1153012775078117412) (lf 3211577) (lf 3211577))) (node (node (lf 122608365592727) (lf 1134993975838097438) (lf 122608365592727) (lf 122608365592727)) (node (lf 56630151012419) (lf 1022408384273760268) (lf 56630151012419) (lf 56630151012419)) (node (lf 1941613) (lf 1044917583901540372) (lf 1941613) (lf 1941613)) (node (lf 3309929) (lf 1153040263674527792) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1384583) (lf 95666571952174) (lf 122060556337244) (lf 1384583)) (node (lf 3959775243) (lf 837768494254080052) (lf 3959775243) (lf 3959775243)) (node (lf 1728659) (lf 1022420480512458788) (lf 1728659) (lf 1728659)) (node (lf 140753999036600) (lf 7231952421693516349462) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 11879456909) (lf 963882476215304197) (lf 11879456909) (lf 11879456909)) (node (lf 97318457376912) (lf 1135032458745249846) (lf 97318457376912) (lf 97318457376912)) (node (lf 122610245001371) (lf 140753059471464) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 7305658338692754096160) (lf 3244303) (lf 3244303))) (node (node (lf 14698143899) (lf 1144052852273938437) (lf 14698143899) (lf 14698143899)) (node (lf 8389107771) (lf 1144026463994773580) (lf 8389107771) (lf 8389107771)) (node (lf 108203214782563297027211302) (lf 936836692953006094) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3547567) (lf 1153049058962374692) (lf 3547567) (lf 3547567))) (node (node (lf 88521290481808) (lf 810743594062610478) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047028805) (lf 1022408384407977998) (lf 7047028805) (lf 7047028805)) (node (lf 7584211023) (lf 114360349671444) (lf 7584211023) (lf 7584211023)) (node (lf 3506547) (lf 8560172056890246201400) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286739) (lf 86870478536709) (lf 972891881338503228) (lf 286739)) (node (lf 15369412773) (lf 8043618181331607306286) (lf 15369412773) (lf 15369412773)) (node (lf 14698504331) (lf 124807186710548) (lf 14698504331) (lf 14698504331)) (node (lf 958515) (lf 17181425684) (lf 958515) (lf 958515))) (node (node (lf 11476770955) (lf 98964972617780) (lf 11476770955) (lf 11476770955)) (node (lf 15906349233) (lf 8412697181293080428596) (lf 15906349233) (lf 15906349233)) (node (lf 12618104419557713788998) (lf 1044959919931719728) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1153060609606910140) (lf 990906277297881110) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1243022086067363844) (lf 8926396494) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 93089501971846011145191444) (lf 1144016568389845050) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16980353229) (lf 936838891842076684) (lf 16980353229) (lf 16980353229)) (node (lf 3522847) (lf 855787294031314976) (lf 3522847) (lf 3522847))) (node (node (lf 120958896832666) (lf 8486313008707584557086) (lf 120958896832666) (lf 120958896832666)) (node (lf 139650795946142) (lf 9371972927815693402198) (lf 139650795946142) (lf 139650795946142)) (node (lf 1049465172316979368) (lf 1153022669206519822) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473751) (lf 140751448358950) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1597603) (lf 86866653331461) (lf 120960239255644) (lf 1597603)) (node (lf 1035923583015338118) (lf 1144009971320078382) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 124808529625110) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 1153006177068728342) (lf 1728691) (lf 1728691))) (node (node (lf 1187981) (lf 117656670355510) (lf 1187981) (lf 1187981)) (node (lf 11142328842871013457958) (lf 1035930175722176566) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 135804653068439) (lf 15235416254) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445881521099734106334) (lf 936845489851465754) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1677910037) (lf 1144031961552699399) (lf 1677910037) (lf 1677910037)) (node (lf 11437512781245968695318) (lf 1035930176393625658) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 827491) (lf 1153024868095590412) (lf 827491) (lf 827491)) (node (lf 3260721) (lf 972891879459455008) (lf 3260721) (lf 3260721))) (node (node (lf 105014166282391) (lf 9297996769550045495326) (lf 105014166282391) (lf 105014166282391)) (node (lf 11953832472922519257092) (lf 1135032458745348196) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941707) (lf 140751448162318) (lf 1941707) (lf 1941707)) (node (lf 3514795) (lf 140750240481328) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 1134993976576671774) (lf 990906280519106630) (lf 1368199)) (node (lf 11879653541) (lf 981883680853508148) (lf 11879653541) (lf 11879653541)) (node (lf 14027423888) (lf 124807321747488) (lf 14027423888) (lf 14027423888)) (node (lf 16577781975) (lf 999890386807996438) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 1026922978548154426) (lf 1187857) (lf 1187857)) (node (lf 8781442908838841073806) (lf 981902372551442486) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777817) (lf 140752723689542) (lf 1777817) (lf 1777817)) (node (lf 3227913) (lf 140751448260634) (lf 3227913) (lf 3227913))) (node (node (lf 972878685320454294) (lf 1135032459483644004) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 11585104749883086422042) (lf 9371909871923351961676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076771388835266596) (lf 114358738911246) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391803) (lf 1153018272636338212) (lf 3391803) (lf 3391803))) (node (node (lf 8191210140627843104910) (lf 9371909846634584522782) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127008023060679) (lf 124807321583628) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501029) (lf 747685501624123412) (lf 8389501029) (lf 8389501029)) (node (lf 3285391) (lf 855787295641927736) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1384581) (lf 963865986829303854) (lf 140753059315816) (lf 1384581)) (node (lf 1400971) (lf 7896125296833490157620) (lf 1400971) (lf 1400971)) (node (lf 14698569923) (lf 114360215953444) (lf 14698569923) (lf 14698569923)) (node (lf 1024123) (lf 8560117995003019984918) (lf 1024123) (lf 1024123))) (node (node (lf 14027202705) (lf 981896877879017548) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 138546787516470) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 792710503452540940) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227925) (lf 1153012774809681952) (lf 3227925) (lf 3227925))) (node (node (lf 14698111115) (lf 6641611579735509680158) (lf 14698111115) (lf 14698111115)) (node (lf 12685107381) (lf 119854284357710) (lf 12685107381) (lf 12685107381)) (node (lf 9076870068535266394310) (lf 936838891976294414) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342661) (lf 8560081975002093977638) (lf 3342661) (lf 3342661))) (node (node (lf 11476967587) (lf 7896017207143898185774) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 114358739558414) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 882802288551657492) (lf 7449927727) (lf 7449927727)) (node (lf 3187075) (lf 990906279579582520) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 810734803271188510) (lf 140751448539196) (lf 1204357)) (node (lf 30239724199971) (lf 9371783754641110941742) (lf 30239724199971) (lf 30239724199971)) (node (lf 12249124504285601153092) (lf 15235416084) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 811091) (lf 118761215164436) (lf 811091) (lf 811091))) (node (node (lf 13624270987) (lf 1026919677798285317) (lf 13624270987) (lf 13624270987)) (node (lf 15906152589) (lf 8486529193584326639668) (lf 15906152589) (lf 15906152589)) (node (lf 119311441748167) (lf 124808529903672) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884832141422) (lf 8560262110191096102934) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 47832447049751) (lf 139647037456462) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447603) (lf 963872582355566650) (lf 103916265447603) (lf 103916265447603)) (node (lf 140202699579551) (lf 855780695619272716) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260709) (lf 1153024869437767712) (lf 3260709) (lf 3260709))) (node (node (lf 1302559) (lf 837756396002263070) (lf 1302559) (lf 1302559)) (node (lf 3825606689) (lf 1144031961552912470) (lf 3825606689) (lf 3825606689)) (node (lf 893003) (lf 1153024868229808142) (lf 893003) (lf 893003)) (node (lf 3359067) (lf 936849889374437424) (lf 3359067) (lf 3359067)))) (node (node (node (lf 303109) (lf 963857190736281630) (lf 122060287754328) (lf 303109)) (node (lf 3825541159) (lf 981880383795314734) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132620) (lf 1022424877887946778) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852564533) (lf 6789122477532624715798) (lf 7852564533) (lf 7852564533))) (node (node (lf 43432789811215) (lf 126452897726518) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524510351) (lf 963882476215304246) (lf 97318524510351) (lf 97318524510351)) (node (lf 9076798002144061571222) (lf 17181425763) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249067261) (lf 8560117997202043240474) (lf 17249067261) (lf 17249067261))) (node (node (lf 2214797333) (lf 1035947770123173978) (lf 2214797333) (lf 2214797333)) (node (lf 3825655849) (lf 1144016568390123578) (lf 3825655849) (lf 3825655849)) (node (lf 1876195) (lf 936856484028383244) (lf 1876195) (lf 1876195)) (node (lf 3473717) (lf 8560262115688654241824) (lf 3473717) (lf 3473717))) (node (node (lf 122608365609119) (lf 8043699237328807100446) (lf 122608365609119) (lf 122608365609119)) (node (lf 125907840311491) (lf 9372081023002843512934) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958091) (lf 140752387686414) (lf 1958091) (lf 1958091)) (node (lf 3457381) (lf 1153029268558086192) (lf 3457381) (lf 3457381)))) (node (node (node (lf 335889) (lf 1144001175831429150) (lf 8117540278809540624454) (lf 335889)) (node (lf 15637815465) (lf 1135006070465806388) (lf 15637815465) (lf 15637815465)) (node (lf 6107619411) (lf 138002669240352) (lf 6107619411) (lf 6107619411)) (node (lf 16577798361) (lf 6936768487716607623190) (lf 16577798361) (lf 16577798361))) (node (node (lf 2214731789) (lf 102263507779642) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1135024762163740726) (lf 1450033) (lf 1450033)) (node (lf 12765696388745191374874) (lf 127558584238184) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3178765) (lf 6125057710773940551712) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 1135033558995271782) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911211163) (lf 9298140910026889052236) (lf 105015911211163) (lf 105015911211163)) (node (lf 1062977070778040484) (lf 855766402102116366) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3522875) (lf 114361961316388) (lf 3522875) (lf 3522875))) (node (node (lf 2214846489) (lf 1026907583976079390) (lf 2214846489) (lf 2214846489)) (node (lf 8486466154191170060422) (lf 1022435872064864268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676941) (lf 891800691847462932) (lf 15906676941) (lf 15906676941)) (node (lf 3457393) (lf 114361961480248) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1646737) (lf 95666438012974) (lf 1646737) (lf 1646737)) (node (lf 12550758563) (lf 918833287546896436) (lf 12550758563) (lf 12550758563)) (node (lf 14832787653) (lf 1022424878693253158) (lf 14832787653) (lf 14832787653)) (node (lf 2072827) (lf 999902481436082198) (lf 2072827) (lf 2072827))) (node (node (lf 1812111379) (lf 112159246647372) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 7896125300132025040954) (lf 12148170899) (lf 12148170899)) (node (lf 8389369947) (lf 6493929530858903093260) (lf 8389369947) (lf 8389369947)) (node (lf 3162391) (lf 936845490254118944) (lf 3162391) (lf 3162391))) (node (node (lf 10805797005) (lf 783713201815928862) (lf 10805797005) (lf 10805797005)) (node (lf 1548469) (lf 126451354222670) (lf 1548469) (lf 1548469)) (node (lf 1908841) (lf 999890386271125518) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 936852087726637094) (lf 3375437) (lf 3375437))) (node (node (lf 8338730055520019054755) (lf 810743597954924590) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 1044959917650018318) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 140749299908628) (lf 17114718439) (lf 17114718439)) (node (lf 3416479) (lf 8560280143281303289912) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 86870478733342) (lf 140752388063292) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 918829989012013102) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 138004279394324) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 17181573140) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 1035926879402246196) (lf 1155085) (lf 1155085)) (node (lf 1062946280492531852) (lf 9298194940028278063156) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 122610110881943) (lf 1022424880169648188) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884832141422) (lf 1153049058022850582) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 118208171548823) (lf 117656670568534) (lf 118208171548823) (lf 118208171548823)) (node (lf 846777897163571364) (lf 8486484160886587736122) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 139652943790238) (lf 7231952416195958210572) (lf 139652943790238) (lf 139652943790238)) (node (lf 3260711) (lf 122058542678048) (lf 3260711) (lf 3260711))) (node (node (lf 17044242358287) (lf 86868935229470) (lf 17044242358287) (lf 17044242358287)) (node (lf 175925618933792) (lf 9371972930014716657754) (lf 175925618933792) (lf 175925618933792)) (node (lf 909355) (lf 936856484162600974) (lf 909355) (lf 909355)) (node (lf 3490139) (lf 936852088397725744) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1613957) (lf 1035914784774340638) (lf 17181687998) (lf 1613957)) (node (lf 7046766629) (lf 1035923579323858990) (lf 7046766629) (lf 7046766629)) (node (lf 1504245711217672206) (lf 1130531060154433562) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 7986798679) (lf 936836693489877014) (lf 7986798679) (lf 7986798679))) (node (node (lf 81605370651179753903570950) (lf 139646903238710) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015240155279) (lf 1144026463994478646) (lf 105015240155279) (lf 105015240155279)) (node (lf 1777753) (lf 124808530001988) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 114361961234458) (lf 3260675) (lf 3260675))) (node (node (lf 5972959257) (lf 1135026961791287386) (lf 5972959257) (lf 5972959257)) (node (lf 12416622745) (lf 112157702864972) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 122059750473740) (lf 1876069) (lf 1876069)) (node (lf 3473719) (lf 1044957170078908448) (lf 3473719) (lf 3473719))) (node (node (lf 122606218076303) (lf 963857187447881758) (lf 122606218076303) (lf 122606218076303)) (node (lf 15369609413) (lf 1022399588180606988) (lf 15369609413) (lf 15369609413)) (node (lf 2056395) (lf 828744798566531092) (lf 2056395) (lf 2056395)) (node (lf 3457383) (lf 990906279042711600) (lf 3457383) (lf 3457383)))) (node (node (node (lf 79791760605869320014184452) (lf 837765197262700590) (lf 140752388145222) (lf 79791760605869320014184452)) (node (lf 3154468899) (lf 7896044232040197341236) (lf 3154468899) (lf 3154468899)) (node (lf 6107586579) (lf 140754333990944) (lf 6107586579) (lf 6107586579)) (node (lf 17248886969) (lf 999895884366217238) (lf 17248886969) (lf 17248886969))) (node (node (lf 10805715087) (lf 1135009369739460666) (lf 10805715087) (lf 10805715087)) (node (lf 7583703057) (lf 1135026961187029046) (lf 7583703057) (lf 7583703057)) (node (lf 122610379350227) (lf 17181925584) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293453) (lf 8560027928508030550048) (lf 3293453) (lf 3293453))) (node (node (lf 10404369013426299748362) (lf 138546787516423) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9224218816401005428890) (lf 9371972922318135263308) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892455) (lf 1153003977508569102) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 972891879727890468) (lf 3408193) (lf 3408193))) (node (node (lf 270361) (lf 9298194927933650157598) (lf 270361) (lf 270361)) (node (lf 4899528773) (lf 140754333827084) (lf 4899528773) (lf 4899528773)) (node (lf 1941709) (lf 1044923081459761172) (lf 1941709) (lf 1941709)) (node (lf 3359091) (lf 1044939579503476792) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7379454317793767374980) (lf 1135002772669693998) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879669901) (lf 1026919677798498356) (lf 11879669901) (lf 11879669901)) (node (lf 14497235140) (lf 124809469280294) (lf 14497235140) (lf 14497235140)) (node (lf 2072701) (lf 990896381693231126) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 1144026463994478597) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 918836586081779770) (lf 1482805) (lf 1482805)) (node (lf 16980353243) (lf 6789122472035066576908) (lf 16980353243) (lf 16980353243)) (node (lf 3326231) (lf 855785095008026656) (lf 3326231) (lf 3326231))) (node (node (lf 14832328845) (lf 9297942726354516951070) (lf 14832328845) (lf 14832328845)) (node (lf 105015911243935) (lf 1144052852273938510) (lf 105015911243935) (lf 105015911243935)) (node (lf 62129454227529) (lf 936845489046159374) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359055) (lf 114361961332774) (lf 3359055) (lf 3359055))) (node (node (lf 88255274414891845003001860) (lf 95662746550318) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 140754333843470) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171752) (lf 140749836845076) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3539325) (lf 114361961513020) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p34315 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc437651e780be02848f2c6d90d99478e07a811aa3c3051c09151df8c72190457951dd85da0bbc52b51db865e201c8ecc7ed0e79475e31b87e38fda1f8c30e46e38fde1b8a88bc63f091e445c2b146d98fe21b628eac14b23a703ac03f51d187f219928e7c36b06ce298a8e6c4cf0cd1472e49a893300fd472602f81fd238f1c4c36646d18da204243e786f08e2b1fac38a51c581c601fa8e1d087073147060a6807ea3670d2c8d984dca37f08ec0fd4471a32a13bc2e2847108de09bc8dec26b006146ee1d583a508f546e607681e700f611428dbc16521070dcc84151b585f60be420351518cf217ec8a851b38eae1d9c3d051b18cf2192c2fb86b0a35f19d48b150b98a561e5e85c8796a327190c8c951ad8cf613fc34651ab84ca07ea849c67721251a76339869ca0ef03ac0f3478d8fda1e323e5c46320ed169e2f385a70f9610f28d4c7af0f0d469e077807ea34b1d9c3ab48018e7e1efe3ec87be8d3320043a686710d3218541a351a3a1761fca886c6752219431633a815521120d242d290c4a343115c26a519f8cea055426c519d8ef2466e3fb87a6a3331fcc3bfc8030efd44662989118a32f038406351958b7618ac2775193822e0cc28c8c3c90ac544ee3d6913aa31f0ed4018518d8af218028c5c3f700fd4626204846309fa13ba83fc67d20fa0d7c83f82f905f64502380c7ef0e0143f687e805ea0fb19f42e1827704f241f23e5c7cb0fee1e023a5c7a30e95124622b8490a2e717948b947cd8f9a169a8c3c64d0d5d46161e4905ea30719bc31d869aa27f19f431782f905f644fc27851818cfa13ac31783608d871b0c3fa512b8ce6100c2e9912a8d931b243f98684a2ff09cc2e2517d877e10c28b9c6730f5a45cc89d517b8c5e11f28bcc67d04e60e042fd83590c461ad28bac5df22e945de136837322eb02cc15051738f2e1a5c36486090fe61a0a8b8c8030f2d44ee33984d909ae167489d516f8ce21a728b6c1dd0a5545ae2868690a2d317c434e51678fea1fdc3af51658a5642e43bf4e81822e3a028b1c63d0d351eb63378801100a1b2436187f30f32458a362c6c50f59458e26c84d70b2e1834341516181f604aa8afc5e521853e0610d8f80a2bb11942338030a2b719f41c186b4a2b31e5c36484bb8fa2180a25ac4bb0c4212d28abc5f32185455639691538ce218e42f586988acf14c42b3515187021ac28a7c24d048e155a8a6c5390a7a08a23e4c6c90f92169a3cfc6c50f3d452e2e984f9229319c48a28683228f1fcc3648797100242b28a2c4050be219c4304860d0d2e113c26a51438fee1e628a0c40f227f103401844078816101c018444f889e1e6289ed11d100d44ee3098696a27314ec29e8030a26f11a428984f0a26b18ec34b477b8fb21dea899c7f50fee1f4a898d0850fa144be23084b8a25b177c874512b900a1b0c3cc88010d921fcc27c86830c1a1352894c5e50d2d449e0f9822ea24b09cc16851238a6e1764874512181660a7a396d10310011b1e363872ca23f0e4419647278e4e44763f687bca2370984157508ba116169a88cc3c90acd445e3df87d90f1d4456151911381ce0b9a888c5a70f3a1f643e6510f81660a8a886c2ef068d442e2d284428d2f19c434b510989aa106c3cb88030eed441e13082db055d44163cb910390061fca394c7d90e51440611385f9045543fe02782270bf2433287ec7cf0da115a61d283d4857b013c2b482bd045143ee01e824703da084287cc46909d543de1798358893b188c31784b2892b125424e86309de343dc77882451df543de12082431e1543d679783e91e6543b602890eca1e743a42e2867b02e943c68758f32a1df43bc79583df1e4d43be1f183e71e4543b61d483d2a1d70f9c7925079a0f20f641f583ed086143a633e826d0b89436613490d89daf3b5c77682331dbd3b5e11c823f1dad439e11a82431dd9437602790dca1cb013c125807ea1c70e1c2fd838aa1c3139c2e250df84d2177c20485c4a1bb08ac01783d6a1b70fb422850d98bf20b3a86bc05107e201fa86ac5390cf2192c31850d382f20c92868c5df05391c4e3f88712a19b091c86650cf8292079a866c04f03da08aa865c0e701d23bda864c04f049208b23b8c7ef0ee1431e337874d0eaa1b2436287f30f3e135c26c860d0b2e1a2a862c61b09b5430e338863d0d3d43061fd807ea17f1fcc364874d0fbe0d1c2d1861c8b27164c2cc861d068e42f63f187ed0ea142ee401874ca14f429c29250b990061e92227c6c3100911262248077089d42de200841aa0f741ec27850b5866a0e6a859c2f3064942462ee867706fa4242858c5370aa942be33d840909dd42b633885f1080a1a5c30984d48ecb1b1c3b250ab87ea1992854c155069d429e84287a4a14b045c0d050a38d1216641a350a1841e427e29b83bf0ab9427633e826d06bd425e338909c8e9f19c484b86c90fe6423c3a786c3100a427634d869d0c121644342508f8692183c847509b900a42663fb874ea12f19c43a688010692185434d509585da0d1a849c50d0d1942462868692a11f0d2c2cc8684a11b19c43cb87990d921b0c3f988050d06164434b508b8fee1f2a844c67302aa0d2a843c75d210b200c400508384da0d72840c6c5101541fe277862f06bd41f6277907b88de11c4018507987520f6a83bc4ff09d141d620083c90879) (ReplayFast.packedGroup 6 0x33406f802501263d0409191e39da6066474e51d38b8e175c3418abb0ff61e1491c51bf83ba14a28d9c2570b1d46ae20284d4a34303ec0915191880613628b1c3bf2161445e130834e8f071e0c3c6848ea21f0e941eb51098bba424a854c0332401152e337854a88e319ec23850a38cea46ca2d3c4010b4d42563399108a11f19bc851507b8a62445a2cac67b20f5164e2ca8592a0f319bc84745558a6e155283ac63f2321200e02890788fef19d485447f18bda41d22f5c5310bd51fbe33d92268fdb19d484a47eb808a478a3f4c04f23dd1f9e12a91d28fcb00dc8d547d98ce646823ebc037237d1f3e0a283408f9b177c88747c58ce2458a3dcc3f90895152629785488ac714c42b14201806e08020fec03703f907fe01b81fe83f700dc0fd43af80720eba1d8c0390761028601980a0814700cc05140a58066029208ec0450239046e022811a8233011408c410b806a042a05ec043017902fe02180be843f011c10f4221808e088210ec0470439043e01a810e840700dc101410d806a0432084c03502110f2e02483ca8d3719c434d45658a6215923bcc7f70ef11ece3fb87b28da7200c36947af90061ee2383c8030e0d1afe3e786be8edb1f3c3b6471f8f9e1c7a38bc7cf0e2d1b763e786dc8ee71f3c3e2472f8f9e1cba374c7cf0dd11dae3e787728d7b1fac35e47678fd61daa38ec7eb0e391bee3f586fa8ddf1fac37747438ece1d0a39cc7670e711c3e3b3870e8efb1ebc3be470d8f5e1c323e3c7d90f991ed63ec87d68e6b1fb439a476f8fda1ed23adc75b0edd1e563ad87948eeb1d6c3ba47a38f461f1a398c7a30e611c863d187208e331e8c38c47698fe21da235dc7ef0d751c6e3f7871a8c3b1fa430e47df8fce187236ac7e50c391b4e3ef861c80bf1b5402f46cd8da6017a365c6cd00bd1b06365805e80271b0400946bf8d7e004a35ec6bd00251d5e3ab8767101a1a5a1a5c1550692186c338834b0b4a18542cf86970f3320143fb879909b945a63389168868f19d41a3434f8cea0d3a1a4c67506910d3633a834c8d0719bc341468b8cde1a2a344c66f0d11136633984d889bb19cc26e44d58ce6135226bc67309ad136e33984da8a9b14bc2a6454f8a5e153a8f0c04b248946de02691e0a32f012c8cb51778bbe45da841c67d2105461e33e91b6a2d719e48c35127809e449a15ec249057943fe12390fea203013c88046778cee45aa8a7c537229d15a60288568a2c301348b0524f8be244d289bc67b226d43e633d90f8a1ef19f487b50cb81ca432a113c04f044d08a602782288457013c115422f809e08ba1ebc05107ad0f6e02883da87ab01441ea43d380a20f4a1ecc05107b11ace33c86b28d6319e435846af8cf21aba35ac6790d6908b6027822c89db19ec27644eb8cf613aa1b0c67d06c113c633d84f089d319ec27444ef8cf613ba3e5c67b0f951a4633b869083ef14f40fb40c980960322066c04b019915d629c8574824b01340924127809a049a095c04d025504a602681288197012c06540c580960312063c04b018d048e02681228aaf14dc2ab455b8a6e156a2b9c5390ae515c629c85708adf14e42b74211807a08421e0c03f07810d6633e835886b719f41ad435d8cfa0d721afc67d06bd156629b85588abb14dc2ae46938cee1a4a347c6770d1d1a3633b868ca493012c92452418cde490291ec66f2479462633d9188a44b00f491251958cf646528a6c04f22991aee35d8012a49b036c7824097812e1712083c05f020e1bb4366524b87ae14ec1d586309ed718c40828f6aa10316f413c82770c623e4e235846d00613dae2de85bb013a44e272bcf6b1f260ca472b47879e2e3f541cb8fa28bd717ac2b2469f8ce217c4221869f21021e1a924c0e32489491e316862f0b8a12e41d483d4a48b025c06352438096013c16752418ce619d4591523f8a6e155c3338251245548f63398671175148ee2978531175948e620084429ffb3ff41cb8f40a46f18e431d8b90a46b36741568f84a15718f42f98671043648243a18767101a1a7a2aad0ab0aa948ce32484c70cd148c6230847ea45f051c0a28668a45b188c915c6650cce05341a0522988ee18c2913c4630c61489603380210421488e26686648d9319bc36452218a6217bc3209222a337098491047f5a3361fd2911c21b0ac948862f986998cde1a6290fc6330b9e1a1633786848e7b190c08b87ed0e7a0cba90ec64522a1486e01d83630315482e01e920b1151421e843839a8d0f19bc343509584c24252881c27d0b891a6634291030d311e163ec8784a43307741cd474d89c605d2364c6c90e99485e3ff87650731455633791550d09125e24b8630a42b198c23f52138b8610e2908c2fd0c61483e0c38438a41b00f4905c2f306e20c92904c2eb066a0cb2903c62f08fd48163948752a17b42f430e472390061c8a901c233190147968f2805ea403017c8f280a4a3ff42ec3ae51fd807e11fc24084bf09e614928fdc93f23f3118c2808480a3ef098488647bd8f7a1fb43c151f5898e12ca3dbc7d90f6d1b3e3f586cf00bd471e02f91c703f5152e31985cf0a5e0c8c19081f906c6152c34291f38f6a1fb43fc51f1828a01fa8f7c2b9045147b68ea91d30cd11bde3f786f6a3a705248e947e18fee1f8430e51eb89ee45228f4c489120d1b46368805e90df0ab4244886e8ddb)) (q (ReplayFast.packedGroup 6 0x4b262d284dca52b441426c4a55876a11ea253caef24be2954253846309d210242248abb09f6419a253ca5515de2b7427b899f094e4bfc56a92c909ee4c049669294a603077427b92e0a5ff1184263847c94ab140452a52fd80e6114a963c2f3064129564cf8add09e62bbc0ee850b1576100c2e992fd0c1a18d431984d514aa2b943cf87fd258d4bf693292e1a5c21ff284ec37321394bee103826b0f994be614a85c4a5ef050c09152f58dda1b2a979c20f25e317642ae52ef82e241fa973c4092581497e92f8aef25ce13cc2ee92ed86fa1a4a973d2e725d72bc44cf81dd159245a4974d2e110154b9e92f8aef24e31adc253525fa4e2129c4cf867f24be1ae2972c26d06b14b8e204850509dd4b5e1798630a4bf19ec45d88b90d424b8c27984fb15761024231918925ae05c40b7816b156244e431882e923120544966925f25614b8e0ee925f25c21ff434386890c6a18cc2e385d314aa2b948508abaa5c31b1429552df8fea14a296ec35f04e60e3a938d2710a3d4b6e2e786330d054b662ed815515620dd42878692a4e3129c93886b715dd4b5e28585c70b9e2b941df80b308714b5604a80cca4e3129c3549270a5a709b487b52d184ee4b3e13c915ca59b18cc57292cba2c60efc32e8482a5932aec93b925b0ba61e7c31a86330ffa295457292c78d120d8c1b3820f21662ac2938c99f03ba2b7427b8ac9080a42e426c919f02a2420c558514f840e0a72281c647229d129e28184a724e249d620492748a072b7428184a725862bc45649271248a2bbc27b91490b9e2b94962c58522c54b0e32585f70d5d4b062ef80b3086d423684684d50b2e1674341872d0d2d4afe84284d50b3a1a5a95dc5770cc94ade2bb83c30add453e2c2856f0ae616a42fc8f2da29e4adc11344fd88c611ea253c5030c8e2b2427e8af1094e19ec29c852108d218c495d92bf15de49842638f2ca57f2b942e7863324be45a495ec72d0d094aee32385850cca126c2b785730b5217e48a7929e9e5b3cb491952b98bf215ba95bc1ed0aad4ad62478213078615d2955c2ed06d24ac2928c3a507a5141e27d926524a21ff227ec4a70a22140c8d8864b0a724aac572850715de173c31987ef09fa2aec22492b389f6140483544fd85d2118c45d88b909fa46240a8835502022ac4958836914aa05bc8c7c2f5231e1202958c685255f468c1a452ab8c9616149558665255b17dc32583ef07fa15ba955c5f70c961614333856f0ae2092c1e983ab074a43542ad831924594a9e230847aa54706647424f398786044425c44a78a06147c28d864b0bee129c03b807b079e15bc1fd8f39133d129e564851f094e146a950c4610c614a6e1268226894f140c325867915ba101429c92a1094e2bbc33286690b0a1184796cf2d07a24a6a253c50309ee4a8c25392a6a5531ff434152a789ee192c33285770b0a2b942e786330d061fec3db8549254b0eb423f52a38a0617dc32586790a7215bc2c28ae50b9e18cc34187f322e2135422a8f2d24654a8628185f70c96126c2b7866324654a7e0f98226a53749141e0850d08f53cb631884b901fa19da575d14309a9140e5758ac91e5a140c94d8ad50792417c1f6906ca53b0ebc3ad805ea1af1e143f8468d8baa1a32796cf2d15de140c03d8077133e49142248f3983ce077479a4f2d8a0601ec575929b15aa04a42668f2d15e214748a988050d863ce455d84fb0ba6497c3444f3988c60eec27e847a9e5b133403e807b00ee22e44cf86452446435c0f381dd1e723cb42448e46a537498428145558b161552930c6490992118491183f708fd47be3f088048fbf1e7c3ef518581260312348c0fb0cef051409145038d2246144cf869124c22bac8f78af122a619dc4068add0eca4a6c577850324e3112483651ef933e49c45648a0523de02ec03980cb1b6d1f3e12c858e8d2349844cf87cf0d222bc294dc33303ba497c1cd469195d6454c406876510161b14199867715ba07741cd836324be2bbc348929989e614aa92fc36306d60d9c52a8ab102e20bcc84e467795d6454c4068765066607741cf839b05ae0d8c92f867715dd497e8958367157645dc55847cf8f9e497a94bc4d10a351f3e930899f0a222b743e78aef248a2aec27a8449248f143483551d386e20d7a3e7c51115ba13dc564840515d617b432686791176077485c919f09aa136455884550c1a054490e84c7140a199405d82590b1e14dc8e9863104da420c17986ad0f9e491a94ac5df0d0e1a0c1b1836706d6173c5588a5515ca02cc136820f05454a4e12a8340a523123c3c6879aa51f09cc1ac528d812603327fecffd1f994a2e742848920714a26882868aa50f118c27e83bf08f54a1632484cb0cd145f62eb917ca507024c8cb52818126031a93fc5fb24fb1914357527b897e19b293cc40909fa13a293bc4f508061f6293ac4fd24e7118c27452718bf645aa8c2cac915d62b541ec9184a4df13d490045078a0e49b62ee868ca4d714dc13492698bb21712933c2690b89499627d92638ba61a0a8b1c5d722c5140e2ed85030d194986919925f95d62b2456a83c907b2267c0ee8f2d2372415292ed1050d0d496e2e984f9244e49668828682a4af038c06552558f0a1e72929c19b0a5549463628524a48b176c287868ca44f115c27c9201880613528f7ca05133e2b2405d8db70196) (ReplayFast.packedGroup 6 0x4249ed83ae843f158410f5401805e0f0410493ff8bb2155a9fec00101454fee06b8033008a03d436853f98b62170c21b46ff8eea1bfa9eac5f70d691cc6366873105c1483e907864523a241b22bec047006e07ac2be821f0e361c44360857f03f9483e9078f4103c2077493f906d08a211249e78fcd05b64f529fbc75b0dc14fd60778452a7e710ac22953f181d211429a6c07926994fbe08c800f04394fb607793eb87f211429f4c0e308a14f9e12b86668dcb1b9436c80a0a7cb0b9c12a82570cd9483e907906ca7c7118c280816709d54b9e28292e6a7c30fc41ec53df8c4211f29eec5a90b6e10da933c5df24cd4f6e3ad86f4a7b304ec9d4520fa64e46e41c2927d089203b422883f3279e16dc2dc85a90166483c15051c9a1761d741cd457d806e15f42bc91c8a7af01f403a8450a3a30fec8e853d581d24f5c9ea80831a914f5e0718db6a7ab03a420980bd0dca1b640528d48a7a7086c7c753d187c61b3a9e7c0ef08a24f3603e82e6a7973ce48b393c98b9618d41b58684a78f1ed43b153c5847a00dc022813321f94f0e02a80570e960cea9e0c4750c614efe2ef8438a77b03a4213844aa7771bbc3734101820218c29dcc0f502114ede0f882108e33131c1eb46df80b6016402e81fb0e321bcc36f93b58216002405053af80b60164005800f275d4ece2518126a7631b6c05053af81424eb69b08108a75707ac0fe53a981ee04229d3c4ad07a54e960398450a7471fac9d0c6f9273f1bb4084539d8e321bca9cdc6d90dc94e66085936d02354e5e17b8030a72b03e40ae811b0df61c0a9c9c0850142057438086d6a723022c06e80c68c23184430c938f8d2e4e3684d8346a717093c108538985d60cd4188538789ee4c4a9c2c0eb219d462e01f918aa7072c541b38b90a703457423f537fa3e6152230ac615068d4df607c8118a6f703540698ef69bc700d401c80371bc51e8e38c86cc8b071b343d18582a6f30414018510f87d6443a9bbc1eb03f54dd6285847c8e0f14043835373a5d245ba9b8c26d06b94d960a18128a69f037c6c84c4f81be032a383c707189e14345d24c4f8e0e313c9b286c5269d4dbe085936d8dda1be29b5c5f30d2d459639a8312989f14342808707174a077462791650d522e140cb8375022e420c0bd91611c7145965c2819706ea045c8b2826d06e60d7c17982fb152204ac1b58e7aa2cb05ec8b08e46989f1c1c5d2819706ea1c1c3268b6f22ca1aa40ee934f21064d6c3d8817b0c5e1d94627536984e64c528b2c1dd09e6454451b80bb26d22d548b292d8a6d30dcc13691770f9a093c17380eb01c235b29b3c23f21f9313e33e8f39189e4b5c548536589e64d642808ba6a6c70d6c1ae86230b721ac29b0c6dd0de14d46176836506914d3603982e6a68b09cc1b05323a1fa4c8a9a1c1170c864d72991c79309891c1e2868706a61b05549a852618ba61a228cfc0fb02491c1e27992610e0e4c3459a9343233d4c3698684d1032e147a986c70703ba4984279934502a2142c224852b0f561e149a6838104e63c640c3835c8e0f1c1c93084f30a164c8c986860d02aa2bfc93287f5269d4d7e309859d09a91c1e26881970e0e147a9aec33505d60cba9adc26d06e60d629acc80b0ffa45bc34d85910c121a0a9abc15520f14d5608b832ea6a70774852535186ce267a9a7c4f322d94d365bd8a4325b2142c5b2507986ce41e295dc4bf25754d2e2d2834ea6930da43f653478be645ba9a2c4f3261a13642849343880a2dea988d31106994d0613482a0a67f09a4168533981ae029299ac5fb07021ad2990c20f06494b761b882f325ba420298ac37121ed1c1e38386a90a1613cc930930d02a242040ee84f3264218349709340a61b4c3426c526183ba42d627990b8a1030dc498a4a8185e6420487b4707a66a054428d864d22a2142c27981dd0e0e287c29587a722861b0c99c93208e0f0774285837509e64cfc990860d0e0e49843ff837304da1d941af82f315023ce61b590b48e0f02ec0ee864d08c20dcc136835f05e6131c9a087fb0fe61e143838f38a6834994343836b14ed4cfe230864d0f3a1e843cf91710f0a1c3c3fe87a524c214a405d84bf1e73068c79c933aa67b093c173533b880a17d422353398c1a499299bc5f70ae94cd6279850b261a13648b887a522d9498633e8b3f24ca18d454082f324c14cce1a98630a4c3191423092612466131c31890d50cca14dc3e753318806467a997c683265b1cb434d532ba1020d7a994c5a109a94c9e32286b2a64b022c018532389e6135426b840302aa142c57f532189e61354285930ca63f191c2ba531d8786111a98dc20f064d4a262e99288a633083c2ab480190020cb298bc5310c821f8a98ac2f306b54c4e3d6869aa623169426c530f8aee15c2986c40508062cfa985c0b505a14c2631a8686856302ec2fa82b0a60f04ac8b080fd06b54c1636987f2a6070bbc8c95301874a11fa975c21b1f094b6605d85f52471124608b8490a4e3170c150525f880a02ec2fa84429d830bbc1a4499fa18e0d223e5c1470251176e39c861c894f092c1164375894e497c4cf837508c61f2c27f84eb0b5e10243498179089207747984375933e49c49808add094e497c0ee92eb09ea2aec2ed92d90d260dd41c58ec102f23c7a975d2eb24e349c425353018a1a129a966c6c30e11))) (q (q (ReplayFast.packedGroup 6 0x43a4aacc16d02d244e2aabc401082d55568998602aaa70b6c30055518c4219a2169c3ed07a90b2e16985b90595553e29885e30f915536406916eaa97201484c8ec0aa9313b427784690a41551e852870f101a430aaa2d139074a18c417c8030a83b1724a0e554388d2144427455418b96506aa9fc4ef035613a2a9ec5150d6554ee38086eaa74303d49d053b9825e4ee2a96c2972a5954e603c807503cd040e3738c928203040c0805537810654da84fc5d7213d54de06880a2aa6b0e8c1ef83aeaa670fbc03f55318362079aa97c1c52721031e07180c6aa570fe4a9542a587fa549214dc29b0b620a92a96c2830b8954ae0a580ed29f14e06012801f002e00ac9c055298cb218c2a93c6ff079554960a594daa85b198ca168210a73f13149cf8790aa474374108552181060282a8fc6ef021154762fd91b128fa0b32a8dc1a50245546604280a2aa2f096403f55158a02544e23184eeaa23052ca87c0df03cd4a5e94b815ca963052c0f353a1825e4e84a58550d84960d028cfc1a5233d542e06f81a7250154260d581e6aa0f052c076819703cd5416a038124a45b18c4a7a922caa07196c31855018ca6501aa7dc3ef07a51da636c876929f553fe23184eaa9fb215c429807ea9f710541d7800d01454f4602493d0a9f3005c00f807ea9ef07c417e54f5863218c2a6fc1bb29bd53ce20a80a2a9e301cc03a8317068153be1d383c0a9db0fe424d83d2a9d701241d1929ca9d30fec22941fd80ba4ebc0fe87150e2e1b6c37880a100120422a73c3190421024609b93a8811f023c04885c4a9bf127ca6f54e58aa60f02a71c19f055a02f2368c0350da153860de9184a9bf051c8cf54dd88c212f2a6dc03b01ca01faa6cc3650fd9470e1c28226858718f419a91c30d2d0ade15b82c30b89535e07b93daa9ab06ec8cf47218912046a366c0f70612042a110c04707c6158436687210441534e01b8135008a0fa49b354d187b20f6c03b80290191533e11981eb03fd533623084c708fd025604a82b70191532e1f59250a18303bc86054c9857608a401380c89927021c05e4c87a992321c1cb8c92a9930e4c1ca8c84a98f024c89c54c18b7a5302a62c04b00c60b541734c6583ba260a607cc0f18ca324c1868c0ca987034c5f854c1854652d415054b181ea0462a57d4af19ad480ea58920318e552fe1869376a97b1bc408440c581ba022c06254bb807a00ec15154b981ae52de04280a0a96b14dc29e938aa96703545f84c67836a0b52607cc67181e0c0c6034c67860a0c2463354b1847e08e463054af87ce32fa8e3c1eb238d1d663778758a95752ac36554ad81ae2f529dac6cf0d961b6c37693b4a9571bb408754a9806a00e46094c8f8116032263acc75191e08d46404c75848608e463a549987de5262a53c0d121f9523629b853d291952962a38c52a94704c408d54a18c3e18ac29c853b07aa12e2a4fc5390a7a08aaa4ec5370a7a094c108549b88ae135aa4cc5390a76126c1eb5497a1320d1aa4ac42307e60f02a49cc73183a0c2464c53bd87e64ef2a48c80521320d22a47c5370a7201a4033858ea7e703a49f9444b81d2112aa46c2510421522e62e8c9d072e3242a44c2590681521e03d80790b1d52163d091a50691502e1fd879381de11423b5c16f02d600c2255c0450956357a2b6c5a90b620b422b5c4c50ed61e4a255cbff17f601240238da51af212ac2b5856d0cca199c251940aa90707cc17e527ba1f643762ec90b08957011c6bc80491b4a2ffc5fd927b045600ac0f984ab21ba049a9d9c147276549ee0248da500fa01e493d8db109460f5c0168126a4f7011c6bc824b049a49eaa40c46108ce049a258c76d0f2512ae25584b10c6151fe6c183971b1d437603d807921b951f6125822aa8f718d431989f2a8f3084487d82530ae151de17c827706b151d62ba929b0add51ce2ef82a2a8e3039421b546f82e2141483f546d81be4612a35c04d0096074a89fc62f227d16562e1827704f21652a34c45709b9519e08b8e98a8cb1ba438254638c76115ca305289a44e13e494452bda57a1a5aa2fc45728bd518627b908ca0eb14c483a44df8c5e137c272907d06c1517e27b91058d0644148d5545d85d6190c3695253880a179c2e584f70d061fec3f987fd0f0a45c4362844324a613622bec23f0af9516e28886b4a8b30774a2bc1171c8551560a28128a8a71fec3da85fea27f13c4207913ea8a311a4259544f8bb20a82a26c4010879512e2bb85fea72f09ac1379396a8931a5c2cf8346a88f193c2b745dba7120bac2ed54458c421194332944387ee0f02a20c5850cd550fe1e4924f101250f63c2843ca87713dc8d594398f3e1ff4344543782aa4d4283dc3c920f550d68ff8398a86715dc8b1543183da089a967c62f28064b3c1af50a18bbe4282a17c409081a0f02a16c55308fd50ae10785d905391ece3d987d2a8530fec22854278296509607681e6a8470bdc1905421854a0a84103826f0061507e231850108f950762bc8548a83718d41b48684a83305c48c4541789f6149298cc5d926312a0633e8a80a82b44c42ff54138f821d0c198529f8b124a7c2ba5411835e46daa07c6570c61503618481faa817051432d9409824e501e07f80fd0c6150162fc82cca63f03d4085443ba63e163a219c43b0b5e10caa01c2f904ee0d7a9edc3df0746) (ReplayFast.packedGroup 6 0x168485e87f6abbb0bbc0aa95dcacd70bb418a538f8be609849c75669889e135ab33c0b505a9550ea2d85b72a8559962fa84010f9158062029600acc7146c35956618b720a82b2fc7f32893421485d9448acbb16e48ba565b8a0a567aac2c3692b09596617693052835595e2e487c6acab063c0ca808d02e9532612494c8aacf0354ab3565383e218c2b28c1672c955936b26916b02ce16dcb24564f8c9a18c2b26d63f21c645aab25c51321f10c6e18d8630ac9311a428884f0ac8f00f4192545b8c9a516ab22cef31cb206746be56438c461ad2b20d57f2b1918463a888072891168e2d18610ab0b56143f655e38a621014af1517f8cf217ec8bf563f8c9a144435953cd80ee4f32b1ec6790bf6437ab1dc5170d6558e60b2851aa2d714448b5442f8a2a0e0c0b9842eac6f14540b3868ea51f0bcc1b8928eac6b09a48ba50e986ee0bcc13690e90f9a081c28755f381ea04bcaf95633ab6a51d2947c381251d58c62fb856eab770b6cadd561f8c9a17ecb0f562f8f6a1eaab16c2db2c59587e28b961eac5b17a4301562b807e00f42ae562983ba0e7ab13c3832101589632684b2ac470e0c8c356218bf6587e1c286b4ac3b02bc0ca515985b617a48ac561b82e209cc8e95619813e0642b0bc7390ffd42fe0b2838ea1030594840459386ce19bc17786430b2642fc3424619a1761862b0ad1410b7618c28a0c2f52281584ea25866aac2346d431846198b4618641a3560f8d761b5ab06c5df0166582e9c4839903f20b5c14f56098aee0ccc3355607807606328e9c2f323a54d563219354ac0b15dc1d690b0ac070dfc1ae472f8c4619aa170c2e10e5e1bf2b00c5f50f8d57fe19a8312958f179c56355fd809e01442ba55fb8b860a7aafcc55b10e11c7e10e871f0df957de0cc9394abeb100c20d55f3a6de04622acc5d70ab157c62bb866aa42300b40179210abdf1efc83a55ed86ee02cc9fc9174abd71afc37e55e988221712af3c5310bda1f1aaf2c4690c61578e2f687c8abc31664a4b530f8bce17fa78ac391072e3c528cbc25d22191c9e1c591968acb0abc39385648e531d4c39487b5055e1804109930eab330bd4acc55df8bee192c2b855dd8cea1e6c3d087e3234a168c1a7559984d65662aedc5af0b860a8aaecd1c91d81575e01e803b053557562e685c916b9574e0808174aba30dfc9b455cf840e0a8aae6c3a70821572e57782db140d57264f082db12fd485e73b8f09833a364a736cf09242e39b2ae3c75906d94b4e1b792d2ab8b179c30155c3870244fe139835c8b2b165489f835e885f0d842dc85c30d6a18842784421884210bc2e2534587024d12ae0c649096d3e567e78f95072a3bfaadfc677064156f62d485b7086156ee2f48600ab731614adbc6470ae156d602883d1006156ce1258228ab6316dc27851818af22eda3d7c7af0fa113b68c085c309d9465e166919705a9127624e91b7097956be2ca913f06c144d63df856695d744d422b8aeb100956b63e487d0ab570984177821b2b530cb415795a78e521cfa8a7c26b229d56960a28124ab4718f484290bb0d2e167c88655a18b3e1a5a8a0c62f05ee450427855538bd2554a274c46f081a13a2acfc40901664efaacec40922594a5620184f9252a4b6aacdc03100a2557aaccc20703ed565e0b2959585e64272ac7d58f0d09564e136829cab230d9c130921f2b1f468c886558d86ce1a143f990bb0c7a44342cf92bcab031fcc2cf9580a14705548b7869b0b3e167430990a287e30fc41e9518d85b64632a39c5ef0af2554a9c5c5df28e64e2c1505349a836468c9a4558b8af24882a16c25928594cae33e932a813716fc04d539f82764e7aa75c3df29d5088611c8220a98b019ca62544588ea511294fc623253d492e028924a8b4f17342d3509588064252ac3c63d2b0d50d61b2943489630f8425855538b96554a3b4c0d70ed1538e04394e2a7f704c49fd543f8be250fa308c59b0c21557e2fb955e8933051c24c5569827255a2366c1390d991c8609a8720a97f08cca5f54c981c25322ac4c1370211087e11c821ea81b08f4a0644718bae11c29eac64b27a912960a384a4aae3094cab854e784a2539aa72c3f729c94dde1199376a98316aca6050758bda41d2a08c0fd28214e9e1f693a68bd718e42f547eb825e1faa3f4c2490fd150c612394308957010c2554c8f81ba323a87fc1ed21fd15a61f58568ab0f1d5c886555f8c9651d204dc101013605d2976c36505b650d290bc19d1b1546f61b582db242e4f228dac2f72abd143e20391b502d20d7a238c50f25d90ede0598537081211c421c85c502d605bc1db91bca86b50d4a6c5585a34a1ffc343558383ca078c03f5581a1760d1a347c4090a0a13b21bcc3790d1d55fe2c88599271d4f5628b93d4a38309548e044b1826a0e8c24483b109621312252c4a5024d55f63f0873b0659126624c8126a7ef4fdc052557b838a495aabcc02b024d4eae02281350d9d025e11c85472755025607080c9012a025aabbc6470add55d60719573837e4a02ab8c553042155be01c87670d9e001c1d7556d81c24612ab5d3af0dbd55a6184810eaacf0ab464955658336324a0fec5a90b720a7202dc05b00b207f2ab1c0230781430612b90c0aac3026c04c85c4aabf0bd4018555d8ba6100c27c8416a5af19f496b555b8bf60e1435850e9a13a)) (q (ReplayFast.packedGroup 6 0x11c62388afd21222cc427d926514222c7c2808db488e33e448569259077e2c9c4698a11163e462446883b50ed605ac0b7913924ea1404231867b08e22994a0f918f092a18c44d5921f06c64bea4d5cb150fe642148c18645166511c61df8b2708e226ac0ee836b243e4b2e3fe92a98d8a14b292cca11163e494e28091bf88c612fc23e4f919422596c58f4ed1876a596a74dc5e5282a44a26dac7fd0d8a118c23e84bf0a492cbe2e984f50c26182492c926e94232cbc5998a1115fa13d423889ab03ba36d42954e7f89ea44ac9ac869b0f3e184c9374db58f4e1e948a1908524de184c34d4b2f94222bf427a8471135636d435b8b311cfe2cba6dacb2f1d36284457e84f508e226ac0ee852b0f4e1b0cb258db49d37284457e8b2f09ea11c44d585dd166239fe0ee92e12c95388631a92529b6b424c5984d458c664b843414b09898e146a557d5612ba5284650884f7215928465848a1108e226ac2858aaf0d6e2cc496587fd0d8a46fc25f847d08c2119c58a812b022e3a643548e7e96132ccc23889ab161245a420285f110162bac3628b15237e118425f93749423142c238907314220e2c81e4a1188e226ac0ee850b1e7a104c95484610c9a28442fd8aaf0d62351474d849f08f935167c88db5033e3b440bb8d451c4254dc7fcd36127713e4606f82c7219e3e441948ff894232c2423889ab142202ec6278db4a55311c44d58b1525523a6c08b8aaea55311c44d581dd26ca3cf289dc7ad22764e1c8b7879f0c12164495456e7812605d2965c50b25b64b2c593551787f6545ab3fcdb7033a3a72943c5cd261d1ace31d912888e34244598928708e21fccb258b2e88e31acc5998471162a42149278b08a50f13ec27b8afd163e44160b391888d672cc459792870b9644143598385142259fc584564b91a2234c9e492db2c9559fe2e5962d0fa61de4361967ea50f13ec27b928715f959fe2e596ef2dce59fc57e46b38b96191435986b50bf62c24508962d2dea1f4c57e87790d8613ecb759556a20b11c458a88d111a614545848b1f09ee115ca1d910506d65b8e319964b94ca4e5c5935287ac6e2c7a238c471215b4244598447196125be457e84711666592c94387f322e242148568b1f08d2144c93c5287898e4b6cb7d8b27228a4a1c58f564bac9613dcb7156fb8d06172c59756f9adf211c459956f99612452c8518b1eadef13dc96d41f583ea0bf2b72c6c30d1111c6b728b2f08e2112428b903088e35bdc2e485cb164e11c459856f78a2e587c508864d0d665bd635b8b312dee58b2b72c5172dca06e4b7a56f78fa61b0cb7784f724ea2c7ab7ac64d2de7118426384b6add70eb4b7351bd866a46f2b72d61f14222cbc28b96e515fa5bac59885cb2c965bbcb78c7fb0f6a58b2b77d2db2dce0efc59356ed8c1a1a0ab25c4f309ee592c58f56eb965e5ba635b920eadcb2cbc28b920f2c3e284416d96e50b9a180c3e987790d865ba4b24964b07fe13cc20b83ad2dce13fc59856e9965e173458f840309ea105c1d696e70d6e2cc2b73d2db27922c9c9798a64adcb2cbc2f285e91666587c50856e382ce2c7ab70c4f509b2113e22787c4adbf191435a51c78f0a111a119c233238d4fbe37d871d27dd5b7604180bcadb704a40918649280d5b661fa803f009603848e0422183d60882b6bc3732c055b5617d8360ada704ec07b81068fbf19cc93b84570fbd5b4635f870502b5580e13981652c05143e2ef826d06e61f3405983bf0412143c21c50bfa6b642fc84e56cf86e24b1ab66c45723555b2e1f2955cad871ed43a9539786ee4bccb61932107724e5ab64c0f50da158ee1b3963aad8f100c3e356c588ae164ab1dd0990d8644342cc8684abc719ccaf150df8cf6437aa71c0d529c55756326963a8933172caea40ff81fe1262a73c1f129cd55160289544ad8717641bb92f3041e0a8c99083b9015246d2398c1e10e615b0620184f508355afe291839aad7b04dc36856bb8f0a4b62b5cd1a90ea958c63259630a1c71abc87186b2ad6f09c41c345d58baa58aa1dbd5d70cf614141db56b58f6a4c3a8cec525233a555ab59c7a70a49468e8d191f6ad63178c2ff56afa3521caa9cac08727294e6607a9398ad5b4bcc5cf56ab84c20d1ab54c5cd2b894abe1b392af0d0d47ce8f98682ad4f0d9418856a5874a0f029a5d09922864d2a633c1b718cd4e560cf9394ad47185c93756a18b9a180ab4fc5e50bfd57ae33d85390bf2437a10cc2192bd5567e1df959ea427484c8ba569d8a0253fab4dc4f7265d58162ff960508314d2e9a584dcad330f0424056978b6e10e2b4ac6750be609843e3569387ea1202b48c9d3022e2e1a1bcc5dd06f1428e280965086970d2c84d90a2ad1f469440687550f3e115c34b859d09b95a362b4847ead1717c434b564185de5902b44c269059d5a1e32785f90ae112ce32783cf09651b4e13d828b0b8914d61e1843c85e314d417886d2ad0b02ac2058436a89f09b4a275683aafe4af2b40c2612cb9511e2fc9446acff0eb4aab567d81fa04aab2ec34723461a2a1dbd65d076d59ee1359570acf3172c341567787e61142b3ac52f260a4b6ab39c04d0096072a8b2d1650ff159c68ec832cacdf100495bc5ff256e10f2994c7f90fe61f8c8b89328acdb501c0955135a26a1e3aa15c2612cc942f6134942a8fef093411645a18b4a) (q (ReplayFast.packedGroup 6 0x24de49b84f712ad31de025932498d714e429d970298a71b64a5b421d843a32fa61bc53d0a7600ecb7c4beb84920aec8a6421d998e18b410e8bd186ee0c8210eccc7192a0874629976f17d630dc07b8cc7192a04e465e810b0de21c5cbb98c6b0a7214f465587e926ee31da10eccc7192a04e45e8821d2ec631da5e8cbeb186e03dc6638c95027232f408586f10dba322464f8cc317a1327e6448cc7192a060c1c88c9e9987021406c80a0997b2fac61b8cc7192a5d6409c80350a6e14e429e853b06120c146358c9f2ee60844a4e8293191201f46628bd101b252dc36d93d107aa32f25f5cbeb2e6e314a5f5d77901a62facaba8cc2aef3331c64a8139006a14e429e8393072e327c6558c89050e05f43f48c6b17a231dc18481eb0dbe5bd2bacc5370a7208c41228cc507f6163a663d759198d5dde12193d0ae6f18acb9b54e1857e5382bbac6ed01215dc60c28480ae8703dcbb8573782f61202008c21f0ac200441e554a9833a5b72615c1ad03cd1d2602382390d950876075821d065230ac3a28caa843b087463581eb046e5d0c19d874903f533060a5866a843b0874153824f0e2303ac17342338016028210ec3332ee608741948c2b182631ac18481392952011c38882330a6e14e41ee8cc123663312660c3dd19820f8cba28cbc8e8b050cb9b421d982604e411b8c6b03d60c2410e871b0e8a0cea083c0f5020d5d0e17f94b518d60c246094711aeea31ac0f5977719125de43888c530e365db461581432e8632aa388c7112eea31ac0f5940d18255de61c980d7193e0a345e85775aeea3224bbbc0db01b20e446298bd10306327abbac3332ee718b4143832129695dc609b810aaedf0e5c644576d846e0ca410e576b82c644e25f4c0d301b62fa2bb4c04b009e0b52bb3c4c70cd55d968488af2ae53187c29b85392e52199abb1c5390a7a09241155761821e4bd602483e325e91c661f78718984f309c619856118595d7e8488bb6ab5719042f795aaa60b115c3219304aebb01ec03e8340aeb718ac23e549599ae0fa46684ce78a6e14eca4a4c839906339a660c3e707d23302667c5390a7a51f2636ccbd0a8e31b2641cc830ac2333abacc6612ea15d5e20a90a8a94b18cc92d4c5ba94a316ab9fc5bd0c5a5cfabaac1b3219d5d4e1b28b3894d70dac1b38a6aaea318ac23f574f863a0a82ba6c2ad03455d2e20284d8ae93109c1e057478c561202ba2c5390a76128c1eb574381d65cda630cc610a8e31daba0c5d309f61a22b9fd55906bd5296a528c44ae7b13d45d45181a3022ecab9dc4f709f62d628f9d1f30a915ce603880690c3e18ac316862502f63daab9bc1af03cd5cd629b85392e6701dc03a858eae630cec3a49376ae5f321c6268c4b0722312264ecca7193a0e4c62e572d87ea11f2b95c0092b115ca633483fd2365531e07d94c6ae4f19a4b92c3fd0b1d2a06b238a80a38b0fe48e257238b964522b90c2db1f5d5c7e2ec85850aad45968b2868aae3b131c332571b86ce1a22b8cc7f10f7a41d2985c7d30f02179cb54923905ae4c2ab8bc3c920a112f6326846909795c56326846109795c4e27b96b32e0b450c361926f0c1a5c12b0bc5f70c9657f235ec2db0d7a58b218ad61706295c4631e9208897b013402884bcab6324444878030893b188c24e4f2dab7217642c28f2ca26f059c89b442f82e610bc311862f2b6154ce1ca9004a23f0144a9947c18bea0bbc321821b22321eec3e090990d8e1d0c8fb911f2235569e0b890828567464cad382b2ae1f59242db945aae1b13ec83556678426599ab85c1dd1e715c26339943b0c2e5802abec50b0329504e19a957c8acf504c2b342af8bde0abab83c5f30d315c1627c9262ad1f1014b669255088d568622b968f26960d3c40295a0ae070fb41eb565d85da18d4b2e51198c7e4462b80c6a91cf9584633d85bb081e5842b0ac67b08d2144432696152c91595e29796568d9302ac21c46198cea1a143fd87f30c324d5a1a6c6c906995bfe2a7876f0ff2487aafad4d92d8656eaac6c5d309f257d2aa9d5530fe54e36319958c8d331a64b7f860f27195bfe34b86090d315bf62e58684a40b1e7c40587a1234a18521d4c5750ae20ea41f842afa3ee086c90282ae84ef0be413b8360adf739ec0ce8d96a23317b488c508d88ae18ec84656f9811a00c2af2c67b2bc91d5e30d86130eae445ab41c61b0c1a167c2c886c9068d560630d86130c1a0d9cabf96832b021a129e3c16523a51af69e3839c80a71bbc35e805302154346136836f21a15bd602382329a8b173c27d8d44ab6356c435a473187360e6411a8730addf459c90c531da63a15d2899d133261d5bae0cc839aadc7115c0aa84dca243177c89056bb8c36137278ecf1d1e7b3cf43548f3aa85719d4a15564b8d8a0774296564185be1b2a3fac7f50a5557be7db85471e9d574e1e196308feb1fd496d5553a10a455a95fd171257d4e1e396916e8c2b45bc34d859f0c294dbe28a9620a6af0984b0052fb81ea04bc9b747498e2e1d2289ad135092549662f2916ea15b15e483a4f918d8a45b26dad34d20ed2cceb789262966315e4b584b27abde1e7258fc63d2c812c563fe935695fb5aec3d54a658bce17a45174a118ff61ed4aa949ab80f601e42c7866c91a70fbc1eb48d185b65aa224ac6490cd511c646888d308e2424459886352dc5) (ReplayFast.packedGroup 6 0x44e40798beb11220c341468ca29123015408586f10e2e533c63f471f83b2022c025803b227203cc5f586d7051201546408c73183a1c7c08586f10e2e4dda38fcc1d051231cc186828d19491b5e1fd9324843f1c7c08c41d981b618ac3168be926f2322c025808b007644e40ec8111043e32340bf8104843f13cc10ec05f075a5d1a0ecc05f075a18ac6148481009600ec045913900be0eb42de85ab0312321c14e814504a247149c0405f843a24dc448805f26f232ac10f405f926e087402f84790dae331c0ec81371122104c29b853d17ea30541188c011942301c60486db0dde043c9dc82ff1816084432e9203199e524a603c243048a08fc6318c849803017c4488bc90486301a5fac6d703b2087402f8479198e104c49b8bf519422f64a4c8bd297eb24dc10e805f08f21b5c60086f90b56331c2dd843703b2104c29c8bf5185a03d49dc819d0de2528c36e84852a6e443c5e94c2d843a017c1fa8c2d19965d146184c2da93230b4a6f8c38982b24dc10e805f08f21b5c6008cc703b204dc01a841300920f0c36583e3180e328460486db0dde4ee4605865d187a338ca6f8c329817339461a94df1881302649b821d00be11e466384132672301e5ee865d17b51b5e49b81d91122087402f83f51956301cba28c37199230ec02480910de2322c36b8cdc980f08746558c070de224dc448805f191630bc66a8cdd008a526466486d7a32a24dc0ec8137006a197c66b86d729a9301e0ec93b9185d300610e805f03b224dc376809108f2331c2098be1277230046558c3b186e30ba600c05f17822efca6f8bd897c31b64376953e8daf224429c853d046208ac63a421f912224dc06d8c8a83b3017c0ec94991835076660a8c17126e224402f8c0b03b2307433183971819076610e805f19562ef4019893708f201244488c0b01b6331c209824307c630046068ccf043e30240718be12a6e0ab436d86d70d9e1b8c0ec96dc980322446058397126d087e1f18891043a017c605824319562ef449b84790092036c663841303aa00fc10f8be1009642a40c68131298e300210fc21d00be0fd40a6803f21ca30242b08bbd08f222446058cc7082616cc2de8539016a54dc15682cf0db621d438e807f043e09440f58c0697eb017c10e853917ea15a46738c3897eb2fb4a4c8bf499cf14e42b495751995328606b809126c25462448c5ab043a017c23c8cc70b76224421b80ef07ea1142448c21d1956305c49b821d19563284a618137112205f4144805f07ea31c45f88c3b00863354a4c93251992335c11f83e328e1328649b8137112205f4073821d1956017c1fa803f0c5618b4025808b17d644e40798105028e5d1403f8c79199208c412b948d0da20f8c66b489181ce0a2410e8cab00be0fd401f8ce729c25b648e08051009a24dc09b862d064a14e46648c7119422fc4617830d033a4e6444f83c91121538649b821d19564552a6ac3e321f952360f08936a2ab325c1c98ca099cf08746558c1680bf5d6c10e919f00be455411c821d2eb6339c63e8ccf2e6d318e2de85ab18c65d3ca465155843a5d6c6738cd699a30384a70405f843a5d6c6738cd1126e078449b9737043a5d6c673949522aa54c409f9703006a017c3ca94d509895c0e10e975b19ce305aa9fd72b014554c66678c78a9ab121449b813f043a339c664804909123354617814529aa30eca388c16a2ab08748aa975aa8e303dc36851558a6e14ec1f59154a7a309648c5537981b6035c5e44c798092011c63c514d846245349015195872e325a49bc21d2f0624dc8ca975b01be052c9bc81e6986730cc1f18c2ca6f300fc06f83f5198e16ec2d5973908a210da8cad783043a339c23c893727a201ec06f8c5983ce06d466a4937a6f25e0c62c821d126e339c5f84937a8e24654ba48936a8e318acb814937a8e2424449b5471a8e2079c01f861f0c5618b4312976f2a62060c7b581b117e954c60c98cab17e14656a38803f0b7618ac29e853b232a54fc3b5806503cd51c629b853b00ee51c29bcc21d26f21974a98578398b208745f18c552f030fcc9f4577f8b7a16ac14f537998b24de462e5471878216ec2d580ed28e15ce629e853b0096022cb9c5379a6f20872b9cc0310c5618b40d681a7020954c61fb93d18c5614dc29d937507814de6bbe937897e7470433349378a72012c0278bed17ee2fcc5f38561126d4de601f85bb0c5618b42d5853d0a764f4423c8cc7086e2fec0259391011606b40d39378a7a314dc29d93d1078218ac9ba53d180ee01ec5fd81e7036a339262cc21d18b20874bbf8cd5016a18ac29b853b27a211f4285818507825ce403b807b2a614f4629b853b07ea11e49e883c0aeff0874bbec3f32ef703b42285779825e4e62bb7d76b03cd316662a8c590a6e14ec1f983c1082632ac5e195370db61bbc673862b180611f40c693b929be3092bb5c1612ed55d6636e80a0ae9314e42b457378c3e19aab64c12f2d915cb6076819f179e1d145df5703829611f2b7cc1790541527686791cd03cd4f462dd92c0a64b14dc29c91b2a3e703b4867519f8a6e14ec1fb91558a160f02663c62b0a6e14ecb9683c0998b42445b84cbf8d52147a65ec5cf0c664552655c5370a760fccba44c9f8c66173c8f94c958286467a61bc04d01f630da644c3ef2e89304e5ab8b0102aa26ea10ec21d1825))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed4b4f40618bca180200bc06d00d600fc03780710922533444788530baa135c48e91cb00c223cc22b8017089e49ba447c03f299a005c01e88b5177622bc2ad8577117220742f294150d65214e2488853007a00fc44792f11299223e00b806d00d600fc03780710b96221c8af88050d864f2444c920d119e5c6c279848108c613dc8e54887807e00f49784853807a00fc978894a90530114b6444919052005c01f94cd092222bc31d88530902115423188b311721acc402914324de22ac03088bd0c665182429c49109e64b6c28688bc9073202c3e24491802e18f43388839100e2014405878d0d8a214c4a4803f23f600fca6689252286005c93b88fb0a16115c31e803f090612fc248852d10960754b03815102ca2374177934a90a714bc01f863325b6487c27984f706c6120422a862f08c61f84b2382eb112920f6319926490731f1400b4829807e53343f99085002e20a445786b3117120a600b863d2659208e20184f915d51f7e27984828a1317c495e44d788c600fc26b4017807e47e400b406180d600ec01f80710a11005e030894500d600ec01f8071117e005c48087df12d21426284881788a210ca3efc061007a427c4a8803f299a24b432184570ce613dc31996752d8a0bac90588e0802f01844a28061002e25244b4401780c200fca66892d24ee1e7c3fe84f5002e174c930971b10522382092c52f23ad005e030803f299a24b4429801700da049403581e703ba2f3428e9457117d135e27f848080c317ec035803f00e253343228bcd09ae0e14aad86b708a2208c0ea883900c2249449f88fb0e3f13d485c927680c301ac0388451007e208c41c81d500da018401e806f103a1f7c484893911de35141348933102e156c38f8894904701ac0388451007e53344118925127e244c4ae883911f649dc8a18269261520e601d803f17a5208e035807108a2006c01f94cd07a620743ef890904d2208c1b388291199208e49c806d002e00fc0938f191c1239f4811902503be03d49ed930b09f65b9240bc5e7007600f49e487fb0d861ed4985860311de0b5c5df47df903a00fca668817104620a490687de903b171c2e785cb2c56252a3efc017002a006400d88390c6a1f7cad8945f123d1f7e31a93c90ffa1b1440e89050fbe50ea40ec06b00e2114401d803f2512207241cc88f112620d622b943a90530d8cb014823807e231c46b88cb0b96517c31a8633110e4bcc467481780d601c4228803b007e0d9c40b881d97a6238c47488f508ae172ca1d48178ba613e4201971b0fe61ff48b886c509aa1f7e22a91fc89af2f345e58839007e533441a806d00d6079c26b884b0baa1adc41e921d248a14bc40e882310520bbc32187df0c6e0de440b44d7979600f401f84f709ae4b6c978883c89af13dc22b8bcb0fe645c491384d710520544285960697cb172c3444be3833e390a5ecc62f09012f3e3108480979701b403581971796079c01d8bcf06e606525e7cbcb070201ac038850b08a60774036806b032e079c78c4bcb807e065c036806b03ce2f2c35b8bcf11ba235c0ee85cb23f2005c00a8175119a486c5ebc4f717ab4b843444bd38a1610ca5e7cbcb00da01ac0cb81e7007e533400b8015179a05d40ee8bcf02aa3a843548ea2979f005c0368197024a2464459811728ae1aa471c4bcd807e47e25e5c03f24fe47e401f94cd032e146a5e4c23f178f0f9c9fd4bc382aa2f06a4284d6977f177c14f4bbd827a37ea5ddc8b50baa22f2372c08301a21b94b6e494986fa09a42ee94ba8f87013c02585c30b6e0b5238fd18b25e51c661f596a48daf00cc02194a68d9b50349ce86cc80b3440499f822680ab076402f83ad0c56016402a97711849042ea598c8a80ab016402f83ad0c5601540bf848080ab01640ec805500be0eb4315862d020a1c6438f8c0317c603d406a8c5518920a2436b9763188a316c623821d03123134186810b273a533a38fc62b00b2017c1d697708e3300ec29e853b18ed1c4e640832919310166169871300b203445f881d918aa052c0678c588e270fe42a1c0cf08a1016602c8bd30a8652645ea8c6b07da52822a1c05917a6187c31585390a76150c6358bd48a871c6425b42d380be0eb4ba8405983b22f0c5ec8059177606d4169805f075a18ac0a5847e85a707645e180cf03cd016602f8bbf075a18ac02c848103b22f0c5ea80d517922ef402a817b030e2f045e6972d27320bfc18694b5178901665ea80d517921b5c5ed81d917862ef407a805f0746015402c83ad0c56122c24084f302f62f04b96808727724f6c37586f10e021db40ae83b10a8642520ecc71301ae1c7c5df8059295a034c5dd81d917d62f1c36b8bdb05a62f4c2b08bcf178206643e1805f0746012c067862d0a722ef44a4848917ae0fe48e0977317960c8c5e283090652294a5e7d57517b12526a9387ea8f87017c29b8539007a25242a38bc48e3f1c4c06b81d901a62eeca568bcf057e55ec5ec47138e260764a618caf057e323a389c1d92ec6034c38f82d317da017c0ec86d717ee0a245f2854700b2015c5f385610b021f0c38980968e3f1c7c0bf821c926f017c1d68c6d0ac23182448c63d05de568238fc04b0076022c89c81d90512033c06482bf11221c7c63448918c5618b408242d38a7214ec169471f8e3e0764a978c1b0116017c2a3804b0076) (ReplayFast.packedGroup 6 0x567a479c01507fa095c8ea48e98d864264176941b0b320d1a470c0152b2a0dbc0b690b3040e457246ed55324c51b262ec83bf213e08242408015077e119c8ae84070d91231e028804d0c92131c897482d918e23844748463105a2374833482d905a13ec848884e91df148493a48e9918e118c93c88dd91ba1482471c12f27b5232e032806311952386463806500c6079c0ee8f310a4211a446e48cb9196079c79848dd80a2013426388d78c9212e205bc401016e110a467c48920c1231e28f88c6919b019403181e6918f0194031909103ce419c79888c71197012c0268dab033a3a42463c83b09ee213a366d27724aa1fc20f5c1eb0d9922fe24f87ca917b037c86748b9828a048c09484af280d22d669d83e11a7122ce8d487da915f10e4bc08436915717c4202843c91530054a8b48a587c61102450c199023522662e485cb15cd223e1d183df0761221e230864923e9158e2b187bd087921f60ee92e924b121de1fc93f490e700d40198cec90e3179c3da87852cdd21ae20085e70879219684886b890c34244522485b8c925c72425cf2110870e5c7f048178bbe09bc056829e8ab30514b6d444d83721a42220c03726cd0f5e17b83248553050c038c0fb2a3501be2cb868880db0a6c15081ef042101ae8b890bb218900fe00a807f23824f9a01ec01501de43045f9403b802a01348f8401989464ecc01683d6802f16a42dc82a2802b005c035806f05ce00541bb95d6802b21ac00b801900de205c00a803d0aee00ec4ae88fb0ab225342bc888f12a900ee00a803b11ea005c43085cb10b65bc49e4403d802a00f401d88f4807b01b400a885b10d60aa447d803b802e01ac03782e7007600f401f80710bbe0a7c2e1845108690aa650893c880db005c42d886b10fa21dc43285cb22664f2200dc63506d25a0200ac017002a219448785e910d6244c2e9885b27920b6caaa4015802e005443b85e710d621f42e9840100d601c4209844d102e216c00c803d00de01b400d84410ff61e143da843d0bfe0f0c2bb88432c6208a443985611e89006e40b885b007a00fc03780711eb638441848fe50552006c32f91b1110e163a00dc817002e00fc00c806f2092223c00b8019003600fc037807104520f544398f870ac2410a154c03f0d52412a036c06b00e2104c226885b00da00f401f806f05523d6c708830906823f92154c8170552005c00a88770bce21ac43e85d300d601c4209844d10b6006403784410ff61ed42ff8577111d11062e986350d0a1a0c20a84409087005c01e803f0aee151cafc42a9802e005443b85e710d621f42e9885b0c6a01ac0388413089a00ec00c801b007a00fc037822907aa21cc82382a91a7e386c7b08f8b082a0c34345856128a50aa6435801710fa174c31a803b007a34e47098f5d082a0c3434587fb0f6a221c2ff854710e10056154885b00d601c4209844d002a005c064806d00de212c4218d4f06120d046c44843855202ec421886b12ba174c40b885b2692588c46b484b90d625742e9885b0c6a01ac0388413089a205c00a8017019200ec01e803f18de3d6c6b78d0f0176105442192630fe650ac46b83831ead0aa603580710826113440b8015002e03244358019007a01bc15488991ade02ec4258f5723863d1417382ad1e95226644c801700d601bc17382db1be1226642d801700d601bc184889905ce0b6c7cb4899913221ac00b806b00de0b9c16d88871f8a253432f85471f85226600b806b007e01bc17382db1f650aa62e6806b00e2104c226885b007a00fc337863505521a143418441082a3d6c1868e10888300ec01e8cf1061a343a154c5cd0bea100403580710826113440b8015002e032400c806f0ff61fcc3c287b50c0617fc2bb889908822fbc1e196652c620aa41148d749133173400b801900de0aac1569665044e31ea440c6352cf1205e40b8963002e216c035806f05ce205c00b888110d625a49e487f321765364470803b007a0dcc14d485b9142005c42d82db00d601bc1738817115201c42288fc5112b3f043548fa8911f089caef42af84c20aba394c5e90e5121ae00b806b00de0df417395d69047086c88c4817802e01ac03782e71046225400b806b007a01bc40b82e7111e3d3a40bc81712ba0b6c4354895902e257443582db111e205c4ae801700d600f401f806f05ce37dc44a88a5061a0c241cc88870ec625343da85c92bde018244ac01700d601bc173886b102e2574b908695241a0e22447c6950d71222e176938e90d7005c40b909110f9208e1be95d68ab300f401f8558903b0d9c4474817903a179440b84f310461acc00b803f299a21ac8ab88ae9047172c40488050f6a1b0c301868905ae0d8caeb4817902e00fc24184bf103a5334240846310461accb8989189047202c3629416902f20742e5803f102e533424088e90c5e118c35988ef100a518c27b86c30c6a1a2444583632c8d205e01f806b007601c440b481d802e21dc2f9881d007e533448f8823179a24e2449c63b2579207640e803d007e23d4450909f0bbe252c2e788930c76533448f48938c6a005c43b85f326924af446b836304da52ea447c2612e0d207600b806b00de23d4173803d213e252c319881d002e21dc01d829b21a20d8c8cd88d690a7086cb88472d85d604922ead12909af1cb4b3c4491a176421430a444f9012)) (q (ReplayFast.packedGroup 6 0xd9c341468b85e2004c359859b0a02143423b845509e62ea4592868b152a2b8417789192d591a2e22a86350b262b82299c9130d0d0ec62e696b085e3004c359859b08e6118423386210c5e1154285850d0a020bc44b68b6918160ec45d492770f3a1ed43cd8af3247a136c5528371278e56fc4f2851d28b1136e1758125176624d45db8bb90d72178c2e68c8c85e3166c285850109e6136c5ac8ae10ba60bc434487ff0eca251c31788e1213a2a540b2833524322752178c94706d60bc226dc59b0c5e136c299868b10ad14ce31785330d17059484e46838ba650e493b453389b6004c2cd850b137a496c31a88e11329136e009859b08c21434280819703ba147454084db07621ae47a044db832e018c03288c103ce515a1d8c18702f63022178c8e11529004e2cd846115b214042cd84611712142c5a78403126224ac497850d17321acc91e847308ee1154279868b151a1eb43fc87f322e2136c0a8907f16361a0c17882ef02ae05643f1852f0a661afc00986f10eb604346088c1907ca0ec2341c6330d051eb62e9846112625c6c4708b1a8d17100c2e984611262115431a82eb0f5a2e4c98b879b0ff2136c345815106c60da46048b1a8f5b0bac48c8b8f03c7161486e41cf839e074c0f181268d67166c230850d0a021eb43598b890c862b823d6cb990c862bca359c50b08c2166c5978b4f0c862afa341d2f3171d166e230850b0a021a0c3d6859b0d6618ec5378b2f150d1ace2cd86830f5a1184285850109e622345438a710ba62a442f286b31012201440587b50d861b143018689072a14aa446c6830f5a166c567845509e64afc3f9850b111a29dc2e5868906c62f2c63d4acf8d0644ac34d459b8d061404286923d08e6118431084550a162b3c2cd86390c762bec5978b49126a2d1a57dcb83126a2e022cdc63509e6518457d84d716aa49943fc87f3210a1a5c2cd87e305d62b7226bc4d70d652bee31a9461168a49943f98b85210a44a2567c68309e6140423084550a162bec31e863b159e4b6c3f9917124de2ada57dc4f30b9e18d499749358b0a413a3d6c68308c21154285850109e61eb4304863d0c762adc93187f322e249bc56747ad8d061eb4996862f06ee4c84285850109e64b6c49a8b5111c2174cb8d8b1c8f5b18bc22a850b09e651843198377043e201489587ad2286054426a859d264242746438afa8d071434285850108c21a0c5ab8b4d09e63e4c3cf96cd168141fe1b88c08a0fb0bb409246838a02143422a862108c211cc83e926f0f3e1a0a83ecb87174a18ec2e6912910121ed4b4f8577209f1ae43325023840e0c927c9c4610a1a202c7c9880b0f8a2b5a7c9c63b0d35014e0298f8b17ce058c05481929f175a4c23e4053989a587403f40078d2e426c9a8400584aa094414d4003800e0014001800100a64ec27b5c0d1296d3d5e01980d921f93d3e84387c48b4f14c41e485a682a71e143bd944d2aae42dc91c83a301a21b94a5b81532c1d23a61b488e89c9703e40cf815c988f05c46234dfb8a6e18c26bac18125fd087e672869b22de1e7c9af40bd81b61b02004c23527de1b9c05e80090016087a673c1b720ed22ae67291a9079222aa672c80b0d36202c8b785f10c7a202c92c8ac899c7191c2c392229997191c26383d1097206ec44348398c360d22341c50d09e6202c3fe883922d21a6c8b786090b221a0c5654cc78c1e5bf230cc3670c3132be27b8cab86ce32aa3f6c39d23fe1fb21b7c36f05e64c82655c5cb2de21a22652c6732d8d328e05995db258132867948523209d31fe31a8c7e991b512c3324c8b84a20d02643c3670d2e201484c86c3190b1a1c307908e99031664a0d4c7f806e00d41b4966a98f70dac1b38a5a98ef0ca4af94c73835e5b6a637c0d9046a31b68f28cc298d752fc18687170de224ca3c1c63f079217b420284570f0610f200ac0152ed531a600a91c498c70054aac4c61802a5cfa62dc0152c29316600a9610989b0054ac14c49802a447a623c0152b5d311600a92ee8a1f00542874c3d802a4e5a61cc0152c65165600a8594986f00548744c35802a56d2619c015228130c600a959a985f00548da4c2d802a4702614c0152a89309600a946e8ed700543b54c1b802a430226fc01509bd305600a9420981700549684c09802a4b3a603c0152655300600a8f9297ef00548c74bf5802a3daa5f9c01523d92fc600a91d48fcf00543f34bef802a41f25f4c01520fd101e00a840697cf00548ae4be1802a4392018c015006101fe00a807e979b086c5e64bd38cf2593a5e6d119227a493a5e5c015259e05449894bbb8a5e18dc17587e09667393c3548e4a950318ac31086272cd9299600a836f2e7e0bcc33e88e12d9e540c23e4a11a70e5bf24b4c5fb0bee08a24b1c01507f2469a029c03500a525762e98b3292ab035c5f0401b85da006a4a8c2f3150125361b4965c929718ecad0449d8c5e12724a4c0372de925163399356923318cc48c490f8b92243a452c049114924fe2e7938c9273037cbaa43a98b6e0ea23abc5f30ead24ce097931e80330fbc00c492d81a65592217c383085d24962f28a64923f0344b6e491d834e51b225ec51109790ede2eb83b6923319bcb3a49138ce64ca2487c5e32319242617696a6920b18d4ac245bb8ce6580204dc5bb0135240601c94ea91f7013ca6248f58a0a) (q (ReplayFast.packedGroup 6 0x15bc60f84a5058e30ac9dc86f10dba0b7c1c88d2d2a423652615c3911c09129616b84a5183b38349dc86f10dba307260fc1851f16307a252c17b094a12041d28030983b34cc6618ec28e3b003cb6782ff0e3a307409c810f0de21b74615837b030605e40c3821d18e619e464d8cb302865b6a659ccfd198638b264dc1af036633f47168f6b1ab931ce1c581af0d723a7a615c3cf072239e260fd52508f9307660e8c1f241a371a38ec00f05fe1c7409c810f0dd61b8c16d82df07223a0c65a8cb32006050c61581792db6366c761819719251c766e38377079f050c0279423064e048c0938247219a50c40f29447079e01fa007cc73001e37f47b993b90dd61bc437186dd1fbe1c7464d818302f2349c6618eb699370c843118c9b01da3fca64dccc103cd1c760d481b31d6e538c6c6400f98e60b5c7b482ff0266003c9dc86f30e960b7c1c8871d19330ca419d471d9ef6060c0bc8d131d561bee0428ff8801f31ccb678de905be0e447068e051c4e060c0bc8cf31b96021405086db0df61c7400786a91c45003e194813307160e240cb82a70232003cbb64c739932307460f8dc7028631cc7064c99ad9e326416f82ff02720e4408786eb0de21b8c36e8e51193639e40c1817919fa52dc7164c9b8286326c0d786452ece04a2728d6cf1f063944741921b07153e0e7c181af07153e0e0a18f83196a32cc90a96da9857050c06f8c2aa437065c0d481b31c5a559c6ae4c9b828619e47c18cb3193648560cb81ad034a366cab38ec2993704a4091864d05ee4a8264ccc9919363f7c737920d828606bc1c5812902461934a03520ba96e03dc36d86ef02193dbe6ef88291c891fae3f5936d2771358e02380431ac53da67b78f69048608d47b94f699ede3da411c8f989edf08dc12282411edd3b8e11c82451dc547fe77682371e1547f62e284e7155d47ee2548a80a3f30bec24e4ea38c9e12e2004c2ad00110b1616292d497c73a8c5f18d689613544c5844ff99ff202828fac1390da147c66918d891d6a067c37251ed9d1239a46e08e8719f638ac7478139082a535a8f2cd6f18d636428ebc5a9238d475603a8340a39707dc5f351c9a096350c20a906aa38f1abc0db86b0a2131adc88451c596d60b6c51251c38b9a09842f482db18d1470627a9330a36b19d413085e92b5a58b23d6c2610f5946b61da80308567086c1e482b2a333179c20284f7087a4664b3c51a78faa4c3a83dc5ed20f5466e1b3943aa32b0fcc229518f88ae4a44b66508982aa45c485d92c9211146363e2863d17762012896d2c3236207041c34fa7880e44b2448c155112122a60a480ed11513e9629b926898d319cc20186030fa6450cb51908a856702ec2fa919305661cfc2d291c68467012c63442018cb6539c9e0405792661bc436e87170406080402b82329bdb0fcc9fa4141827604fc0a08dd2894b024c04c82d08457051c1258c4904564404252856e8eeb1dd41f183e71f4e3e947d483a529da3eaa3bad3fb1bd91dc601a93b48e37013c0f9911f044e0b942c3807e80231c6c3b880108dc31dd4370515d81de53a215ec1ed057a013c1fb85530da6101ca77514181f6569289ec3d32996119423f513b891244e607a939ea26719bcb2c47ed86ca1fb2895c5f92b712f8e0cd8be2804b009c012511f83e608aa874c139027a36ea872ce5d1d123a1c6e080db00920f7ca3844ff89fe46b42d79512a1a3554423f4ad38c7a18e431d8ad2a183038403f509f81b2036c06a8d05036a33a284dccf101b237c2847ccf101ae3762843c1c5089203c20e6d46b03a6073406f807e804b009417e424d809e093403f507f8c0644c4894504f889238027c9d0a724b128a62f485e70bc628a2714d4cd0e32221a686c6492de532362d885a92ed1321e01c80370066343262cc63d0659306607b80f51c513046016802f05f9160e2a383e70b052f2e53082eb15552e4e16292490b892e3e20184f509b11a062cb860d0d0213525c1c63506d22c7a5c0c15522752d46206840f00612d268e49350965f0f0c25f912e965b3a549b28f3496370334065802700ea089a57dc51527c52b660b39512959f0544a894a8785da0d941a3496d881a31623adc4fb0d1513e627c875a928f173435e49358ad25892497c3ad00bd24aea1e879c9233552c8af49138c8a4dba460c07306812236175867308ae045c3f0873b26b9215e2e686068f9351d42b8871924291ace35982268f5b17a43e446b384960934333468b8c7a0d9c177859bab4655fc299c7f32e35136e20196e085e319148d897270ccd054e03d92fc8113094c12c83228027142c28684f30b36004c345853316d249dc8b887a5011245b44f240898b360bc4286853300261a2c2858b69167202244b68365154a0d8c3178325040e2f9c054927722e21e94279816303160754295408980261a2c286859b0a66142c5b492770f361e743da86b30a0248f423984770c421154044815325e62a920a9c4db15e50226286859b0a1614cc5b48bb30ba2004c34592770f4246943ce82f11672259c4b584f315e647dc8868ec10b3e0224132815316fd14ce34582f100261acc2cd847708aa142c279853310ae0d9c3418b5f0b9e1eb242bcb03294a2cb23d6c4f30a16166c009868b08aa1a0ca1d8b428a674bcc2998a6b0d0514ce5818c7b14f618d417685328eb7) (ReplayFast.packedGroup 6 0x2f9c86a4e0d85fe3aac1218ec31a3a0fa41ca900e9a3b04dc08786f1006a036c41490fd000633ea000c53f0a1a029c074800f05fe1dcc79a80db1a3a3b3c0008dfd9a96389cba186f10dba52e268ec0e9001e029c29f850d0ee63cd406d82ff1a3a00061218e1f1a86419409b80009a3b003c29f8181014e14341bd8773828a1ae433c877303160c5c3228935024e3286950892f299924d69c0892f280d1dce0a28c3f089a03ec230812308fe06ec9ea89348a7f14fc00780a7032a0c7423e8461090603a417f94cb0ee643d47948e3f1bb244ec797477381b63cac7c181371e6e043c3788e89209a534c7ae453f814e11f4230818d1c1a003a053c0e9014e3cd429f81890b030e5480b453f81d2029c0ffcf3520ca148c83540a781d2003c7b98243014e06240ff853f1c7e43d47a18dd88a7f37f476141ff8a1a1ae433c804d028a3fdc7bd40a79ee63474074800f08fa120c232846708c20cfc0938fd3014e38fc87a8f2f2276532c79440a7831e0c7419f8fd3067a090c17f81371e6e043c37887730e2e328402883eb221e01fc2af80b1014e1c64018853f03d216040ff83e91ebd3f4e6ec8f839c32148c70b4f7381d2003c7b9850d03121ae433c8fd3009a05147c18ff788c2193423f83ad00be2f4ca0381230a2e58941f583a5185e029c5f095df0ad13f4e74f8eab21ea0b747b74f838a1a3dee0a2812705ee4e041d6805f1ca13dce0748f159e563cca68ec17f02fa023423e846508ce3aa468e824308fa118424194cb01d2003c17f8e0d1e2a32841f18f371c7e3d0e16f88289e6f00d412180db026e5d82650cca1209934760748e9f08fa118424194cb001e383468e4f2ba0d2148c8314dfd8486036c1ca900f1bfa39d278acdd91d870e547004eb7837e5b9a68ecd1d1d570e5480a4ea9809e372a74fc0db1e653a5e087893302763a5a741c57f0ee139e619e807e9ca31ae432a86792451342668480d91c81047607a811c81d30ddc0744e419dbe3914684823b2ad620a2716c3e31051388ea6583d30756120270ad621019138360a28c3e81d334cc0744d6b9c8a35ac6848e0581aa37a26fec3e9105137a60418ff89b9730bc01881ed064937160ce8dc49b8704ec0978e409b0b04c409f8dc29a5b0fa41f18e149a3b439c79b8f2b07c23dba65ad59901522f9a074c0e9180b3014615c0ed27d53016076967709050c6e07696770cc2120a074c19501d20c6c1fc84278166114a1bdcf43072a408218dc19508fa120c317846507e6109c99083c0801f0bfc602800f0a160c6c0bd8185030e0c8431784a506f637e218dc00f180a0bfc18d8df91e0a04dc08786f10dba30ac0c081891d6a52e46914c2b9e0a0e547e8431b86ee301418d8f0d072a3f5218dc3210c46003c69694230a16301428686b90cd60f3c3dc80e306361aa473682db18560e5467f86e51ac930ae68e86e51b090c6e16b8f94801f301417f8c2b1bf20c6c007818302f20dee6918eb501b2482a007cc05185632d418d814b06420c9c3178f8b001e035406c8d891a46012c10594da801f30ac602800f064232d418d814b1bf2090c1bd8d2303263f5c0d4941103ce39a406f8ff9010636221bdc3210c5e120431194231bf200d417f81771d6a03dc97f83cf021a39a4378812f1b36532c7f4431b801e30146158df9006a3fd412182ff1e0a493409b810f0de2366c7f4831b06f61ae46e3cfd70d523fc218dc31b0641366e02494d4985730ac07693eb196936567808cfd1c6d344e09d800187d2043c3b886f100025d6262bc0db01b233fa602c2ff180a04e408786f10dba315c689850b02f606140c383210c5e12941c88d2b19863aea6a3cd4319863b3a689cc57180a04e417f810f0de21b7437586e31a2632d40a582db05be0e446a3837703263ffc69581a90142079c041934e9a8f060c0bb80e51ffe3aec0f381b3032e324c6c84d1398ae0ddc6394c57980a0e5c00782431a2614346a38c551e6a315c35c86450cd611e423982df21d618c441482f7079e38fa6aed501079d351e6898d338a161122696c1890e3a18bc1904d13872e30ac1bb8cb299fb0f9c4144cf3905233062bf8202996b4f7c3354cb387223c4261fc0fb024d30161cb800f187e14342858c05030e0c843178c9b094b03b42524c05848637646f08c0518061ae4322866b099a11e423987b927e6375431880cf01c633b443983e705ee35341e78043010636ec09991e6987f0ddc61f8c7319370e447004c73864218bc7c5977a987f0e5c6ec8c2b86ee0c843178c2a894b114c8ca84a4985706549de8480801f0ddc0074c1daa02049a007c00f183a3c2c1ca8fd2983b003c78a471da7e64ef4252c3f908fd0f3e33584cf098e049a18dc051032a063c317817f011a12041d28c2e801f0bfc007831b1bfa0f3c0c18179030e349c75b8ff701b203dc042810d0de21b74a8c94f308263f9c7f980ed23290f3e6fe804f06420c9c3178247079e307c7378d2701b23fe404180851b1a542c75b431b8e3a090400782ff094a0dec0c18179030e087460e8c2b27721bc436e82df10520f74639847d19364ebc66186df1d5230fc76a86530635326e0c1837b1a961ae43548d4698e718bc310846508c20c8c87f90cd07a615ba615ce271c461aa435c44a58e3a003c027832128460c9c311862f05ea43fc12390cd2862)))) (q (q (ReplayFast.packedGroup 6 0x5fc05793d12ce61474836400f85fe0c5c0c481812452308c62f8bdf1886036c0079742858f1964331847d08fe467c96b83f726ea507c19f825905ae42f43e79443045600b4163807e825b04b43178bd0811f023cab0818c825b0ddc0964c6da43e18cc9bf492f8b6a10ea2c0cdd91b8206746a742a58456163a096c001025a0ff400582d70642508c193862304a6133c91981270b024c6c2c78c1f00fe0a94067892e983f008cafe85a90b720a848ba81852d3124d628d90e2925f037c3b848bd9bf2348c6c48de91cd11dc63a283911c0e34bc73d8de91b2d1d166ff8e711a5237a46c745818016053e16b814e858f02bc1349175031611240788093018205d2115c5f92bf9053e3c3839507223c32096c00b01ff19a43118bd081d33fd41cb8f348017000432f800a80b755845f3400b86ee000432e8001064e0c84317800b0a161404286825305ea18b4311862928465b3c02d82d705fe11fc1fb855329ca1c642c78023005203a403986b92abe17dc21d805902ea5b6c0c584b901da069407f813b02723fb202cc0c1070a0162074c3f70b1e1c64a74807f025a1ae4aaf85f7087603a4626817b028612e407fc2a70a365b7c16381a5021e1bc436e80ff23e209040a741a5993637e20a7c2df105222d46618ebb07223ad207fce2b198633ea074c18b029e05d40dd962080b7000432f805a814f081c5f340a581aa359a038c8291c7e38ac09b90e480b70ddc000865d00020c9c190862f0016142c286862904a618b423f855307ee53bc2c78283052e17142fb86b88017197423e400185fe03a4005805b1d9e000470f80f7021a1bc436e8d46801f1bc436e94b6800303a4005805b1d9e003c000814905fe06140c180e5014a090c70f803501ee0434378871700e23a5409780a701fe09446248cd920a903fe80b8e1f064a06947b240a7814a016c0748e1f00e23a5402280350486002c76782ff20ca0fa416f96d280e30bfc02d80e91c3e002c76780f7021a1bc438b800103060614072800f009a01c4053825101fe307a053d0171c3e0c941eb80a71ec9069631794bf1f162f847c740a785ea52fc1158f8e814b03a4837805b80160004074800f05fe0694052805b0ee2198405388bd27721bc436e85811a76330c7644581a7721bc4097804504860fa44148f57019e34fc84f90ce80b702940d28001001e002c07482ff03260c743a285810cc2090c05388bd1e860fa42bf8d3b00b63d7a45ec04504860b5c84d8dc919e2385c01983e9026a31b2053c2431b8233ec06c80a6814b003c3308001030a003c05280e503060694121814901d211f4241862f064a094425188bd125e00d409793b90de224d48268cd985be366a49ac24307d220a406a90cf2276368c0da9050925f06140c180e508fa18bc19282512122052424184a308c2380470b8e130912433c70986b92c62589c86693830ac2379a45ec00f0002052407281850906060c23e862f064a09442518243001603a46e08e2b1d1a3a2401a813b07d24f6402486ed2c811f5e23f892f0c611dc628686b90cf2191419e86610292160449a847f0246049c0f281b10946221a3a2c66108f916060a49480894701441f5807e814b198405241a5801603a417f8ecd1c3a03dc08686f10dba06946618d40834b0b7c074800f000206947498183030a198470e847d0906418c232846708c2128c41482351f1a02a475444a387c2532c82941a581ca1d1481940a5830a01c60a4948108f9002e0078001029203a40bb800b20de090c70f8d4301b201c474a88291ff20f741f1857f0106415402d8daf00a23d9406f825100fd002e0078661014a002c00082a902ee05ec074847d0906118416f824305fe029c41483e907c6532c82640a79d1a344c67d40a58016090c000800f055203a416b866102ee33c40198dc12136385c1f493ab0db602840418d4f034e22f2005c00f01d2000470e817702f205ec0a482ff19b2350483480a701b23a4c9dc8ff90de2020400580830dba1c5c3eb8dad014a3d8c02580df082a094403f904907ba3e2c1d9882908ce372c11a8f8c814f05ec10e81a52db5000607480a70ee23b3c79a80db0002003c17f906f0486387c79b974320aa1bac37886e30e2e160418e8f65094633cc74a44a389460b6c49690351b5e070ca2a458181d2029c2c0477181d2029c79a80db0002003c17f8d4b1a3a090c70f8d43026e043c37887170ee20c747b2820300063a0a3b8ce1f026e350c12180db05fe065423c904b00060f9c3b84d1d9e6a0bfc2c0831d1a39352e07480a702fa160268ec0db1a96389c09b82dd00061dc4ab58f668b03160479a4d09a23e4334192453f8cf2049c351940686f7094419240a780021984007400181d20bfc053853f0002342479a837b03023b3c6fe82431c3e350c74a906507d24fea1bdcf3506f6090c70f906507d23472684c0010a7e143405380e9001e0bfc684818b063a0c5c70690f51ad63a7c7208dde9c1b0bfc06d8e0d04863a5c09b810f0de21b74755882907d252541f38e5120893aae67d94b91c553a5e12180db1b9233c470b8dc100660fa49d586db2971383670e8e970de21b7476694b91a813426007853f0a1a1ae400080a701d2060470690f51a1235ae1218e3f1a0a376406c88289a130bfc74f8ddf1ad63dbc684804b0126439c18c90cd03da) (ReplayFast.packedGroup 6 0xa960a580cf03ce01fc0cb82a5009e33ca220c32702960bfc03a824703ce065c6658df0854b33a40d98fa88417014c0de81870642188c23c80eb19360b9c979820b07fa0a94479420b80a614340de8187064e0c843118c9b0cce1ae42668d6a837b00040de86611f8a0ddc105818b193606f4330814d098e133461f87750dae0dec70f82ff026e043c37886dd06ee326c0a687750cc2350ca908dae84170ddc64d805308f206f43318661029a0bfc0bf80af0512444c62483251bc60f5c15386232572447c26384cd007e049c3ba80410416387c62f8137021e1bac37886ed0dc63a543a2844101a647947c747459b7224b476a444188821d247a3420b9bc23b847778f1718d6391a0dec37700020c84a1183270c46082c0de83fd0cba131c8e681271f8a0a243ba86d70e8a0dec6118be31d2a37a46d74c238726381a1bdcd6d1a16020c611433b97a244b20dec37b06ee0c9c10583210c46508cb67805308f2140400082ff099a133c1e7833b037a062a19dc0af00fe3bdc0278f691be20cec7cb437b86ee0c9c10583210c46508c029847905fe0a2426684cf079e1b5c3ba88bd196a0dec68bc13d021e1bc436e8d130142020c6d68d9f1ab209145e34d139a8234dc18d8cfa996b37646828d671bd238fa3bac04b21811b5e0678c31009601fa19dc137021e1bcc3a5833b0726395a0decef71be2131c2678c3f0dae024c0ba81bd1cb23eb43ba8f968daf03c426684cf0dae08c47b48c95809e01fa36bc2ff026e043c3788d191afe1b5c639cfc307ce3eca13dc27b123d2f8e69783931a512f46aad85fb155d0dee1c98e008637091467e427b832e067428d8e90811307745f1405381120ddc68b805318e60c6c61593df0cc9014e68b808926320ddc5e8847d090632d4317846506f60c941908149040e0ddc13d95ed078201a403b805303cd09ee1038377032641dc13d81a900a623ec03493dd07812f460008bd11f8a32545e88d170296022498c837701d641dc6898193035641b2689c37701660a2468e4c9586ee082c19e832697a3345c0a5808926320ddc848800105fe1ae43308d1325fe13343298321064e064c64a862f041612046b595ed0e320f04b188023223e01fc7b480df17a234626b5c14b01d60b9c5f8907704f617ec0278c672c41345e044931906ee065405980af196a1ee468b4cb5815202cc1bb847d090611942338ea9078201a465a4d1786ee065405780b301124c640008d131a2e34741448fc49a973bf47d18d4787263e6a68ec325064e18bc0a68d1189023e2c6884d1799363f12689c0af01660ddc33084cd099e0c84193862f04161204688d56300fd332e7cb8e5d18ee3db262fd06f07c641525e8cdf119d200cc62f86f11afe332c20987191f2e04e45e84cf399de346c67b8d110cc231dc68a4ce981a235fa66cc2451051332ea9b86db0dde317c6f84c9b849e09541934c5fa772043c09c8e5498873bdc06b8d18986330c468280d11acd30c606b80d319d1307e5f38481020a46b2008c3e300212fce7528d6d033e391a5e8cfc31b363ee249ac19d1b011dd612287751a2d229612283e30da121fe6d7819d1d291f2609e81311b7d19660698dae8c0b4dec6bf437b86f60c82096c10f114a1bc2044c00125fe0ddc302819503263254044866307fa1974267865726360c9c19082530c5e163c09688f300fe033c06f86079bee398c68d8ff90106360a096c37700c6307c11582e681130ddc302819508fa120c9ef812d0c5e0fdc1df808906421f3c3e4865f17e603ac11593e48c0b0ddc05980af025a198c1fe84cf26360c9c19082530c5e01fc2408023288504b623e84830c5e1194a728324811f148c7e5400f8c0e1644302400bac2e17dc047803080030b5c000800b025a096432c8663001e0ddc3e4850b030a0a6c18c820f040e21fca18892f08ca119c2308013126a01a403b8c1523ae527249ac58f227a557a497c47f0fae0fdc38c892e90ff05ec0c28269054216a42d585ad0b5e490c3188be70026027449c951c8f930ddc23e84830c5e119423383f7064a4c84a72858f016645d42ef85b92bfa3052007c12d0002198ca0f865900160de4007862f08ca119c5e8887f0a1611dc1bb92f3064a081c6218c5f03161f240b688e1186201a43e747c988c21f245f381631269317e096800f0c5e0ddc192800100160de4331941f17a221fc2858c43286205fc65a95950f91310e23086592ab6146c93f4c239a1637847fc8e4690ff003c317812d0002198c005887e97a3003c317812d0002198c005801310ff120c1bb9321032a02cca2242c78a3241b2007c12d0002198c32c833f26ea11fc23e919f001e19e491482f7058e217cb1284b90a2e048a42fc3f7074a1c642c283d4858f000409686590cc611f423f919f26ea003c33c922905ea0c5c96b83f704b2002c1bc82d7058e44f4aaf858f187a1f2622482db10fe217c1b39016858f1964331847d08fe467c33c9229062e53d419f85fb053609a4057924327a1003e000812d0cb2198c23e847f233e0fdc9ba941f0016003c16388c70f92062c61e87cf1c52510c665851e8f9304b419f800104b2198c23f83f7015e01fa163c00b025a000432c866308fe11f48cf800f25ae0fdc9ba833f05ae0b1c1c48bd10536154ca7a820728621f3c2da87c897a311f423f941f0e3a)) (q (ReplayFast.packedGroup 6 0x3ddc784830918ed00ee35b86530cc2197433c84bf000200ec280850b08e611e443b82a30ab637647828f331dba3c94184854714e62a6cb898a8e86330ca4b98403b800200ec0ca818d050e13341d3865d06320d321d3c6610f263c121a6c21d0d6e133c32984cd098e19741a684810ab611941d3804f0492082c4b180cf1bb20ece87888291c7d0e9eaef83d307650d360a88363099a131c33c93c105d20d4c3c98dd91e663b7468292511c7e58c402bc3092772015c37885c90a8a15e438b8a9f08e21f941a6403b899e133432e867901ce0a2410595df099a133c073820b0cba198401d8653098e0e9c240855b0c5e492c1d98f051c6e374c7808f0310ee0a9407a847687670ecc7228dbb1c6238ec7198e3d0a8e0c242b08a96876704cc1d9843b1b9a3b7476d80f510ee11de20993da887710ec6ef8dcf1bae151c194856115c510ee099830927721bc4379876d0e9632647768ee70a8e223a1d9cdd51e4e3b647728f2306120ca42b08a52874f532c9de8f291c7e37647828f331dba3ba41f193b910520c2419493c30de50cee02480471c990c6611e82451dbd0a8ea5a824f2ca6548a13dc04504f5082e027824900fd026e02290a880a70a24073821d0cf2444c03f827f052202cc9ff85fb11f6171468883850702118c04d403b8462325410540018002014c01d82a31a663f12151c0530a1a1ae4029850b089200ec000889481ff03fc75641ad9b063acc0cf8e62820b143435c40ff833e3962053cce91a31016e6ce8f21033a3a1201dc0ff04aa06f4029803b02f603ac0a4938505ce34cc02d804b0eea06b406182bb2b322f9c23f83b3006230bc082405b81fe095401d80eb05ce0a9c0299385032e06140de805b08fe004c1c28d310dca366202ecd370dca367a02dc0ff04aa00ec07582e704d20a9c0299385032e05240c28187037a142c280850d075a11dc251805f00b60c6402e918b0046510ca7285510545017602e80a68633095407582e7054e4e140cb86490c8a14646db86e51a91029e3188bdf0dca2ffa02dc6b90cbe17ecb1883851a120b5201dc0530a16112401d805b01fe09540de80530a1614040538319074e0b9c9e683772642018cb9a832503161f3c14582070c8e1acc49786270026238419d43a78632029c01d805b01fe06f4029850119be0e9c23f86210c56004c8a88581063a0a2c5e8818a874f11dc8cf95288633014c02d81bd0a02216c3328645058d07ee3108664814f00ec02d80ff04aa06f4029850b0c4618bc18b82f5063211fc33280a705ce089c00b8063187a024a053c319062e18a412a833f002e576c38d82691f4a024e1fb8719087500ee02d80ff04aa06f4029850b0a02039c88981fb015209fc14886290c4618b4317847f0e3a01741fb803b067e128c25c95cd058e17ec2e2405d8c46199202dc0ff037a014c285850d0d72195433c805d0fae07ec3a4831d0316112402d804b0126029a02dc05300ba07ec07f8749063a062c28686b90cf219540de87d704aa14041d386d305ce018c02d86a71c111b4e0c5862b0d7219e494785fb04d21b4c47d805a8da717ec33c86d2874f014c02e81fb186203fc3a4831d0316143435c86790caa06f43eb8467067e118409384650cbe095417f887305ce4f34a18820700c60f4c5f3805b01021a941d38137021e1bc436e80a1116a34e467d913b1a750e9e61890f51b861dcc1d3487380a601740fd80ff0e920c740c5850d0d7219e432a81bd0fae18ac32f82550a024a3c2fd887304d217ec33c96311a120b54369c38501361b4a439c05100b718ac145820700b51dce79f82391dd51d2602e858186ee0c921d3c829057a09ee0218d5483f70624144832480bb03fc029850d0cbe195435c8255037a142c280862f05ee0c5c179831908fe0e9c0c5805d19a23adc00b86b480bb014c28680ff037a142c12a86b90cbe18bc23f83a70ee637b418c82f5186201740fd8d8504f60bfc11393190e3238746f28de71a5a252213dc1bd01fe014c286865f0a1618bc23f8ded04aa1ae41d3877300ba0a9c6788d4f0b021b920fdcc3110e643d46e68ced1a9a376c6ef8dbb010608fc9d593b080bb014c28580ff04aa143435c865f037a18bc23f83a71bda30c43b9831905ea0bfc13d822726321d2438c81fb00ba2f8c8318c231d2507ee09b810f0de21c5c36e8bbd116a4ebc05081fb010635ba13dc0530a1603fc12a850d0d72197c0de862f08fe0e9c6f68c310ee60c6418b86550a020bfc1538c3f0e3258c425c8d090e9204dc08786eb0dc609ec5f18dad1d2652a46a04c3f81fe197c98c4c23a276414a5f1c23f04723d1213dc137021e1bac37186f1006a2ef445a827b1b5a366c6d14bbd90520af40218d588e9343d476b8d631b860af21d3c62d0cf2444c98c80a904fe0a442fd85c5074e53bc0348c2e857b00d4a5540ff837a0af407f47458c4619a2193d3bb12590af60de80530a16143435c86790c8a19ac1bb832128460c9c316862f08fe0fdc2a982bd23661c6499b444182822ef2152c139026e04bc71b420b9dc647fa0dec0531a6606f4105866100023f120dec053041606f40c38501029619840758c9b05ce41dc263865b2ab60b1a105c00104163f141058053037a061c19086232846061423c800105fe197426683cf08820a9418dcdf11f863ecc7cb831b1cb9) (q (ReplayFast.packedGroup 6 0x5d2101c46708c65952096c4f509f6274a06ec53b2421029606e808b1c2a4e4204bc0971fa20e547cb40a39dee32cc782409b808a0cea029c0db0c0900ee0528604801b0eb402f829305320a142ab94ef0b89000e000865d098e1334330800300a600ec096822103d208f4285800d072e080c04d83e71fbe1aa47fd409b882609ec04d8e6b01460c6609b87c884f700e467c804502624a7448083a107a63482101c50b08263f9c68f8e6701360f8c1018fe2813704c404d400d844200347858d951ba50036209822104f60c640068cf527ee0ebc1d083a307a638f2051d56f06a65d5a006c039008a04cc480929d2ade0e8400686db01460f4c681427b882638ec13d8319840643ba13dc133008a42a4680423d800219743308003007604b40f484cd00a6088413d823c83d3090c11d824103d109ee330865d063209ec1f383a70f72038c1cb8d271cde0d346c643a7872e3fca13dc27b072e399a13dc27b0f72038c1cb8d1f1b0e0d360ce82db0dc90c6618c8449072e39a218cc44910520e5c6fc427b872e3f9211ec03b0cba08f422490f0847b19743308053025a133411080031de20c641a68e371c7e1ee4071827b1aaa43a411e434d9de20d3409984491e090d3641480451bb21ee4071823d1a990c662248d04847b020c01991e68443033c06d80d908a23412101d0ed277d04b601d80530006198426684c70cba000409684130a160d341108deb1caa3e6418c823f0405088602b823d027a0e9c6fa8dbd1be633bc6f7804500660f9c11043a7806a0c6467b8e611cb625541f3956f0d960d4e36d93fc863320a47118318869b150c219420384063d22096c00300a600ec096431986323ed41ef8fba86330f9c1f18fb0847b374477a8e3519fa3bea096c65d0cc213340968449063504b606784531885015e101812c8077014c00186530cc2197433c8001075a11e402f8195031a4f041a981010632015c01d8c57047a0d34a7b93fe869b1c642248d231cd23fcc6fc8fe9006604c49dc824325e908f66e98cff1e0a38dc7fc91950106038c6b2403b800206540c6835329ee11241cb803a80af0004330800300a611e40c686530cf20eb402f93c1032a0d4c0808319047a015c68a8deb1caa3e5c7fc91950106038c6bd4319a9ee177c0fa829e80af1974329800300a611e40c68679075a017c9e0819506a60004174810106c653dc0a886b700024ffc38c9631089204b46f88fc31cba346402b8f4a847b033c8ca8c42845314f43184203a4f63da2096c23d048a3d32029c0030cc2133432e812d0406014c11493f11bf108a61cb93f11be1014e029822901b64fc47f28e691fe60f9c121882884534fc47cb4053a7e2014a101c12d00061984266865d04064fc46ec420384063bc416f93f10765080e77b90cb084d07a67b4927b1ea504b600186610cba4ef46e393bd025a07a4149809683d33bdc1498cb2825b4ef4029803a812f0e4c1cb8f9e80a70e5c44a403b9dee3bc471f8dd91e663b7418495690de20b7c38b8cc12789000e329865d000200ec04a800300a619742668653012a198404b87931cd237e47f98fe51ea22f246914097899a025426392510f263fa47348df91fe63d4469183e3047e4fea029c65d099a194c26780950cc2039c105809701ce082c146805327e639a46fc8ff31fca2f8c1f381e11051014e073820b0902063c317808d00a6019c1d34097a77a0a347348df91fa23dc46358f50812b19e41448097054611cc04a4097851211e404ac2870329000e01d84cf0ca61334263865d0cf2000c285847308f221dc6f18319025a0254124820b293e1dd436b8631012e07a41018e1c812f09240f989690cf209f414782e50b8a08a48769630812b04f404b809503d308f41c98e011cea34ac5e39006812f060404b412d827a07a204bc13d012e387476681eb1f19025e11e812d1b82423c7088de7008a0f9c3d18096863306240bf80e704160d347248de51e8a3d54753830506310d361c98e011cea3ddc75d83090633066463b42218ed21b2a04ace93047a40547c683030631000e01d813d099e1334263865d069a02542408de308ca1e4c00181e99c9237946878f5b1ec6011407a80d707ce09143684003847a04f40f48e8f1d0e37047498cfb07ce105418480d7000642a20f4c23d027a01140f482490eea1b5c1018cf11c32384420a90a907ce3872101c3091a2d07a61e981e920d238746a0904920a603d420a88e283d304b48478de71c260ca4110412d847a0c24ab486f10e2e080c9bb85471f0d0256329821d0cf20d340c68101032a00ec09e86b7099e1334263865d00024f04174835327fe1e4c928843b012a39246f28d0f1ec63d7402280f501ae229204ad631032a0004147818d02a20d8c20993dd25ce4b04b428175012a018c067812c812b104cb18867908ee0b9c04a8067186204b620381e90a1a3a246e08e93061204b2286c23d0a1a38746a083090dbe20a2286c045047a128c02b90a907c6384a251ccf11c5a34e223bc2e3070a1f0c03f443b98220f021a6c4cf0ca6133432e80e704160a340c7808d00a6019c1a684810c5e0e9e5f3826b03ed0d3632e80e7051a4ffc2668653099e063c029821d0cf2082c01d93bd016653bc13f82910b8a1a947b0834d072639d21a6c67929de09fc14882e30b8a1a9464783931c02) (ReplayFast.packedGroup 6 0xc404c82a0812b29e427b8a7080af1974001814b0032079c06f80ed019e01d403b8187043a41dc0bc818306c603cc0ea8679097e00048488373098e194c0539631024e1aa435394ff074e22f404a8269059e447c86693c1190e47b402b8133034a189c21d41a58d9e20a436d8cf11b923dac6a74095812a1bcc2e586bd014b27d44f889ed0f0627ba04ac0a50d7a02542e5855a814b029436f4127a122000481886a50a364cfc23192e3045a08f409389e7128e2922093c0a52b963ea2052d2cb0c09006633c800100321a8428b865d014a4ab4b1883d30756588c06e40a7830e388a052c0030296006428b865d0a2a1a9435086a9036a06ac0f2819701e6075433c84bf00024244b1184cd08a206940538127030a02a4059821d039a0d4c2408465082211d4a9680a4814f060c05341a5836a4cfc134820b18cd049e00094c1099a114433c81cd024e064c23c81a500b9049e5148451212212fc16b82e7049e14fc24c8126814f145c26683d903ca11440da81ab0366029c1d3909f117a09047049033204a30641f191f4839b133486e93ff041208349e094f905f9029e0538fb91be23f0c72e8f9707c633620d9c4cd08a242440a581d5097e0b5c105828704fa0b549ff8a29047a2264093c60325521f6a04dc5af2bf5006632984cd098e197433c8001003217dcb18915b07a60eac06e405d814e0c6a00cc05d099a131c00181e508a200643299621221219740cb80f303aa12fc000962301361a9c0d981270a02142c23c818521ba11d40d2c2db05be069445e8d1307221b946c84127813606a4a7f8193016608740548679024e0a5c14185c52b9a10442328480824f588c26681e508a2588488484c70cf212fc00093ff05460d4c052c3030de60b6c4f989e906ce151204dc6b50b5216e405282a080bb000c0c3821d02f253fc0c184cd098e0f640f280192212194c32e80f3029619e40009623039a1a9c02e90dd22c64ffc2ec93c107720a042e2802508210176000814b03ca0f640c3818302f253fcb1181cd03660d8cb108451032e075433c84bf03a607e487d8295244a3da4626820500ba10ccb428c1f075a0ba404d82db0dbe172ca3d96fd0ff61fe43db87350a86153c9c48a0281370eb4093405d87b2026ca7f84bf06a6126402e847483a7074c9fc8bbe83a753fc1ec84bf06a6126423a81e9074e01768f68ff1026628a41ec84bf05b60b7c02e86df28f65bf43fd87b50bfe189c25188292eae38620e6c4512c42065c35a81cd03a616a42dc93dd01920a7c0148247041a0f0411e91ed2742386a00cc6532c42000c88484cd098e19740f280f3029612fc16b820b05ce577c12793ff00320a8eb11962103ca07540008451054606a429f969d08eb28a424c86030fba1d943e986c30faa447423a45459eaa40542a3900688eb0e7423a93c906ca1d2a23ac6f318f620f48e7435388ea0d4a29fc50b19450a8e35a8017014b05dc05281d28033194cb1080030cba0794173824f27fe052c266820b2bbe442426380f30006061c10e817929fe0794b108183051e0d8cb1182d703aa19e425f800108a2006435382a308660eb49e082e9024d0066b108a2902f2060c0c381d30d6a00642db88ae824f0e743b1875f0f6e1efc3da90990d86049c36993c90a89049eb55874b27921d22079c0f30006131c9b240f38cba000c0d881af0cf2194cb6f85b31ab9025616d87ec803312640ea83630c061f4c36187170c0a156c3f686de800719840018019117e00040018019093e049c0a3865d0d4203cc3549579012a065c0e280010cba548c9eb853e8c4f0f9c1f190428a7f3c642138fa91b320a4c16d86e51a6111deb178602884f109c7eb42a394520b5c24c86030fa61b0c9208363051e09f438b85c50c0a0ffc91d855b0dbe098484541278006006435080f3093e537c0a38679024e119ca0384810b5616f428584490c52062414f9763187631f460b8c9703d631c2085c0af031903ce33c83ad00be501c32e83ce803319742638003028e049c3e5800308ce03cc01580010c4e1db429f927b2bbe1a8c33c81c3003211dc26695012a460a8c63a807508a252bc0858c1723ea325a29fc147075a017c263853e8ee73c64368c6d11f511db600181470cf2131cb6f85b318391b461cb8fd68a1b31cc6f88fb90da23aba155c2ab0dc90c0e181850d1c020c247aa4769831a0a340c743038a1a0c141818de48e9711c458c8b2b215a2c323a4c47128e6298a38dc5cb28a61812313c003028e19e426386530c4e5b7c2d994088e2f1b4c379921f14c632bc54744318a1610e421880b108a11bce5418a9f15261e0c54546df945a28d4520878314711b4e4f9921f13f1189e32e8627098e000c0a3853f024e18ac64480fb0902142c22494af18e2315461d8c1719ae332411f81d90da3012432ac13728e118a68aa8c548c4f194c2638003028e19e41d6805f2811181631a96fc8ab711c458c8b0d0f062c8a2a2ca3d148218dca0e454393e627e4a3d941d13e914367a88df9061a3f4223bc049008e010c6b94221804e0882114d523276e08a221dd05307be4122213c3931ffd0ece0ce8d98854b0a946dd81331ba50ebe75681991cb10e9e02480451d110d4e06e83c0869b145c288817480af07a402b433b86aa18c213dd5df2906435211ecfd71cfa0ca47bf42218056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11243c9829f077e539a01dc6450cce0704224879327ae1ac42ef81a50b720a7c18e922a80130034038817f000600340468071001200ec35684cf07fa191433c821d016200fc148827f243a47f2058c08d001a01c40be81770cc6025a01dc4cf0cc60ff432296630d62139427185fb007e12040be81fd04a602c2004c4cf0c8a000c00681c1011a198ca6f81ab024e06fcaad819700e20ff401f803b0c8a1ac40be81fd04a60a54274800880e30a742d7800d053a01c4271851a80e319e4006808d040609c418c81bd07fa191417e84e509020d4c322808d07fa0bf410186ad001a19e410e82710632139424084cf053a537c001858d0aa21b5c8fe82c500e10c661aa8351032a11cca07948f18c509c614e85af011a09c42c485850c8a003433c820302f6087408086ad037a0bf427287ef02e21204a41809285fb0a7428d42718c8a003433c820302f6087408084cf19ce1ab414e800305fa4874a8882a300ea06f428d82710fdd0bf6006820302f60a7428d8645043a1fbc1aa83868407133c14e864500061ac42d485b90bf6000c00694df05fa4a3410142fda0ee5be2004cefd1ada150c72380091ddd0a76001800d035606fc2a74203986201c2046c319001a05fc00186450636003418c808d0aa6151c33c821d02020a74356817d06ae05d410181bd0fde120417e96b708410a76322800d0cf208740018667099e0c6c8b1922306321ac425285a90b7217ec100803f02fa0a7218dc319001a05fc0018645244600342a9831902fa02342a38679043a040418d835702ea06f410187ef0c4e12021abc6450cf2199c1aa83570c6206f4915806704a2092c8e5431b8c8a003433c821d0202000c2a992232cc613943f78481063606f4313d40105f916be29f84348633151c00683190b5e138c0ca460790fe3cd22d7c5530a350c6600186450cce133c2d78553001a19e41a88181037a0874080851b0fde53c4a41838725260bf494083188b5f000c322800d0aa61ac42a385fb251a153e618854e8aa700342a980030c8a070435885a90b72556c91184cf0cce00fc0de817d0ab7322c14e4553801a06fc2a38c31000600342a7d4df00e336bc6a1808300e1151e00680030c8a06f4151854580ea48aa2a1cf0d1c8e0ca4777453f8812146a286d7292c7a146a274c84b1a8e1e1a058c55305e1003600691890162146a21ac5df00ba11e421a44a5ab7a2f3c35844a38bbe0a82058c00d0a16000c05884278166064a058c4cf099a191405884510a16087421381b7087702cc0c644278a16556c33c86b127ba060c64784268163142c05881e503190c0e2ef826b053d014e2d496968077014c01d42859f7e0a1406a8da883230ca47f0400d8322140428d84cd0322003421d818b27e6133c32280032ab600fc1814475866a50d221dc191030a11cc25284cf0c8a06f40068003087652c4a88907700ea033c3e5922b0cc61dc47e2443b832211cc2528003036e40d20c8c00d031e064400694b101ca064a18bc8fd09ea250a147ca2109ee28720c8c4cf099a191400680032ab60a3c0db8191062e00fe073911300ce00fa18bc4490607000c79a9017072a3f1214ccdaf1d9e067c74a414f829e352a142c3031f7d093679092a31d8904b65f9812d1ac2067471742318c62199c18b922a825b066c0cc8d5e81e304b44dd84f7136d03a622b8bc280e33a5470f8ff91a85003603884cf099a191433c851b08c614042408b09043a4f04206800d20ee1da2006c645000616dc224867901e20634006866301d23f12078c1832962026ca7894e50ccd02969b093a880e306f428a86450006556c1b186792c460df4078828f036e07240e386ad00e206240548299050a08742e2841108ca0372038c1bd0892133c2668645000619e425f818d09e611cc23c80dd29f601c4331824d0aea029412b8c3101d2181a052c07f29f2163c01082fd1bf501c62248c310c8a19e4333837b24564374b1883332526019c118849917ea0ba428682db0dbe0294a3d916518be01c2147c0030217112481a40f1ac4606f400184490a2a133c322867900ea018c0f280af021611cc21d81c9038e1ab40788bf5004a0d0406e828f04fa5ca4af4443b80ea112400186790d6216cc21380e106821dca21bc58900fd109ea0481ca80af500c02b43ef89ee1a0a1d3c52f0c664b6c339930486073a3c7f78f891b5204cc181427185fa447c13882ce863705c4b1c409d8816027218cc27100310c0e1948008854b0ae417342a38296542214bc2f506450a560f689688507397c0cc8eb085030a3c88142419a7a1b946d4422da1de312c8fa8c028147095c3ba4097812e028a104c4271e3107be9eb845108924fc403185df053606cc150843903de4f041da821105ee3052102c249223d07a623184e924ea5a620e9c27f052217120e6c5ab0b7a0a820d9c5af24e106962d49660824f0c6415240f387de0f62053c28125f10266a178480801b0a14210800c80bb177c21b40038cc2131c0014057ab86089a00cc5fb059d000e001814b0032543c001814b0cba015c00c8679000201742398479030a4374a60865303ce41dc3188075276e0a6a02ec21d0006052c32e8057003203cc33c80010ca6079c83b91b900ea018c06780e50326040404c8bd90fde146c02e88bd0722404a04cc29b27824edc0f885d90772) (ReplayFast.packedGroup 6 0x16ae2d581890b7a0a7a18ec137027a303202ac2d30cba337201ec18105a6198c18e814d0cc2187c29c853b17da333c263920311a654c43b881892efe00f4026805518ba308432a8c4097db0b4c3308cdc97d72fb45f58c78863b017c1d6861f0c56189429b8251063a08a2648cc91072a329a64ad4b7187532260ec8c54990f071ca2a4bed8092010c5f64c7d84a65c9263bc5231fd912a625784a925ad0a5ea188297253531ce5f3847c98e319ec87045478a3e151c2904c6d834a0a6c0d9912304210ebe1d78ef298d703b486d4c6387da4fca0c8cf8503223a1262fc4c70011316e14d967b054112de23094dd189212da11cc2391b3515b67e78e7306523dd2250c56d0941315e91a8fae9897450c8d54c43ad120e22250c26908820a7a08fc11f0681125e250849688834cfc87f82ca828311040a08f07027204f46ed4c3f886e56da264c4cb099201fa61cc585216130de31e91db218510de2c3843698671184b469624985f53342b48886918301d4460406d8bbe01b2400c2eb066a2002614c5a50fb111de23b852a984744742cb91a6983f0cd4aec4c1d8892404a60dc7692d55306605a844496130b5c5844c0381e6300a60ac5890cd5162e2c583bd21b930461d583da8e5b190c3964c03a3760f6a44ac22511292ffe2f6844787921e143df84472cce44625a8c6730bda2d42156c2ad26752fde2fc9576843f14c410f4bcf880a2f3a5fad6c32c590a9615282572bbd2fce9a68c1a97c7477c91b8bb697bf188423f422384461624adb4bd1867e19a25c0c14528112d461e4853108ae46acb478b810f3a02d412e87bf16a20b525e7d2052d7627d25e5c7532d552a5e2c28a970a052f262bb90dc978f17e411285749787083cb8f40c18bf203025dec7d52b752006321821b100244625c0c40522225b3252ac46514a921c62e6887088430f242104b5184264462584c0b505952b1e31a9132952f532c86e4a298c8e5102508c64305de1f8a4fad49122dd07ce0f986b293df314c36544df89be13ba4f3c1532849114ebae815323aa114a4b4c07b274925563f2800113c20d9c4d647e58fca0d9c1b5898284eb02140438cea813b09d404e49479f42364c1568f788d271a4c35c47b78f6e3c3a49ad5331f5d24be80f83951f99247e6e28d50920330cc19046cf8d9e2f2a225c3fb0895238e2e786332dfd22f62ef81b322ea10e4137826b235922d62918d04915f0fcc21c48a588121122328c6510c612286231847c889f113c92c48958c8e0ea2447d02d205e148c78c47a38f46419a0b9c17317d121fe3e28ab090e719d483e484b82ce13ba2c1c583202120f678f90370a4640ea3f6d73329d11f964d7836513251dd63ba9072867f0cfc73c47d7a8ca0b122c1cf110a46403a11fc23f0b051f3e135803089d7118c29084ea8f9340e42918f208f6f3e541c88ef28f473cc429190608f334d349494787880a1e64b4547759e82148c83843f5a4ee1e7c672428f8f3e1372006c00d051d02361fa808c8ee3017c1f383df19991db6474875f1e711da68d2954c80df13dc037474b87065752272c16709c91d265908a3723ee2b7238bc5d309f62f52379c6890d021a1a36fc4f70dbd087e338863923de454a060c0c1267d01beac0821f240a201426a86c300dd1b7e8a291470d0d1b5e19a8f4e8da7201410f46cf85de0bb452746aba3c20ada341d5372736247a0f5ce0f1f0a3f847ac81eb1d8909c628082708c53052c83b46278bc62b1a2dfc5cb22e50ad615a82c10b8916c679d8e99033a36ca2d7c5cb2aaa2f922d6d2df0d1116366ce8e85033e3b1207fc0ff1af9158e28b92c28aa70e8c1ef83ca8aa30ddc87d44e781f2139a157c2db055d153eb3f8f408a8f11a485745458bca2842287c50b0a1d150e90b8f12845f129c11742a584920a92220c137088114362e78c6c89d313dc5c044e782622282097c5cb261d0476097811c89cb12f462d420d8b1a0832217c515085d12962e69604807b0fe401e44318c5e2fda210c5ed0ac510563278c3886af19f461443538bbe30da19dc4710af22caa18fceef1ca606746bc431b8b5a16fc21c431990963eba13dc27b07a90bf633e933285e3177c04d8438858b021c72542918522419a14ecd8b0dca349214ad12922620182148cd3f082a411a141c5a90b620b3213fc2e505c601fa117d431045e0bd418f427196a2544a106c20d27fd08c68f18f4081c7038c8c24203961a0d9454140098012000c90741ef96f210145d141bd8b965554b7e417d9df224d472f40b185063be2046c3f9086501c6b7d8f16807f12047c5835280171aac19d40098016002401dc3f927e1003627d84f51471002e01d866300120fe40068003007e002c9fa80ef04ae1434173400b8006003400483f90076198c01f86450cf201c427284e309ce120422493d72372087421283bf076a040417881ef0b1e1ab40538303001501c6001800d00120fe401d86630a3600fe32281c108924f5c35882f10bbe16dc1df8430807700241fc8793001a00ec10e8181039900ee001800d0c8a00241fc8667007619e401f829b000a01c4272851a80e348b4333403f8006003432280090cf200fc27293d7046100fe00483f9001a000c3228667007600fc1a886790d5a2abc0de85df0a8a1ee201fc6792cc61ac427284e30b5216e42d986310902)) (q (ReplayFast.packedGroup 6 0x17d455b80f71dfa04dc01a808701a6010c0cb84e715ee190c17784752e861bc410a911b2b521c941c99496842b121410a821721fa1afc1ee83c507420f4c7de46ef956e3bf449686e70dde2b1a59dc6ef156e2b1c77e4af782624df2563c0911bed2ade7e681b71f5d286e50d814314df50947e24a1b83623f323e6c1c11f5d1c4601795708d470f941f08fb71f7a0e949d3453f826e37da287c17f1f9511362268934801711cc005408da1220dcc28794770a7e02341c086b8811b0dcc612850f28ee500c0b2853f197e45dc13687cd016607c4285824f011a10cc35187110f451a8e848867d0c5a1a8c35c453f86e6143ca0185df02ca009c33e8a1b04da1f340f8808d136a187c8368beb0a7d02362858a1b06e609b43e69177049e02cc33e841d0906142c0468bf12af9286e2db83730a1e51dc50d850b2581286e8bb82c106e609b43e6824f01de0b9a4dac2fb02d24272287c26d06e602cc287938a927f18f4b4d491994ae294452c8cbd14a509c60b8827091db17ec35841eda19a07b488095768acb17bc10d8564896f048c25b4315806a00dc4248315102923ae6bc83291abd06760ce8eea910b48bc46948398cee1cba349c46111191a3e349926c8a8f1a3c28285468c331924442460ba176055441c90888b770d9c13086190c16183c2dd8bca893719242c28503093619922d1c6332df913be069844289230bb41b285e5066a568c48c8c370eba5baa1b4c369092223a43f98805212d02f62779091169a168c5a780bd11d6588c4da48eb94de077455b93cb169502f65378b4d0c6a0dac57b8ab7017a5bf45a545a391d6168c57b48eb94de42445a6836b11d626d40ee86d7156d23aeb6b8a1b169617a416d836b0c6a06f2473d0990d86331cb5544ef80022d2a05ec4ef168a13dc05e44ef8fe642ec8fb8a1b1d8205443ff87650c8a13ba05ec7f32176443413382650b3e166476087fd0d8a45c43fd87b511d6239c0ab8b3b23562d2c22e930f0a4a16bc5ea86bb07d204fc12180bc89df23b4231850126de13bc4da896d24320cd453745a3956e168c1b390911699168e31e82ef11da168cabf9091169a560449f8ac7168e30f45374beb8c923282593c207164d1f3e27b836724ba135218ac63506d2550417683148b8b46240b58ed1084b09bc3e7441d884a10742e24bdd826a03d49d14bdb8ba6173c5ad4bd38792463a1e5c3cb130d0766297863703b12f46a86866c978b0dac5384b93a2be2aaa5c0c36706d6299a593c64918021c4a557c61326b9227e31f84208593495c164889e926f03ec8d086772509005600a8c70895300542544497802a125a48fc015170123ee00a966c8ca3005432841d3802a074a15ac01505690bf600a82fc91a70054a824281802a0a02053c015014d22e600a8fa6913f00545c94201802a08022acc0150ab1227600a88b8911b00545e94885802a579243bc015155d1fbe00a917e8fd3005486f4771802a58f23a7c0152b391c4e00a92d6856f005415b4101802a040236cc01529e91aae00a94068c630054933462d802a4f02315c0150fdd189600a92288c3f005487945c5802a17122f9c0150c6116f63248bd0879726244c78981104625ba1d1c3a3079516ce38389e080d70d9c03545ab8e8a0d820e6c61b039914f659396cc8017005433c800a8a7718d43198a728a730b6c1cf45338bca4e1c5f2406b80d614ca29bc0b5267d13b648f8ddc81c3005407086aa89bf56543cc42a580ea0a92218c365183d0d3e2f98c1a864b137c2764323a53e55da0a6c50b0299030617280c0863b0bbc1a7431786ce1d3a037c36700dd017e099805e85a717a488342238bf2088a11fc1b1210d08b6339918c80b30b9402c42298b9a31a210ec03318dd0766321888c839b18fc89a414d85ee10c202fc237193101561f0913a807b03bc1fc8c2c80730c5c27b84fb11e1005610e82d3007a0144027804d002a18b429b85390072198432e818706424894607889d113e221449b8713184d00e601c862d002a01540c2814d007a018c0258067002a4e140cb82e717ba2fec15386e4807b087401e801505a618b40c2805500be053619094c080bf005426687e680ab00540c281cc807b087401cc187002b087402a8015007a00e4bb985bd0f99015684882d300aa017c1d68015007a00e4a6685012ee6303c31683230a6e1ae40048a9115422a6454494a514ed015600a8039193900561698055007200f4330862d064a0a240ec814d05ca018c0c58c61002a0e1c65c414d85a6198c33085390a7a51f401e8255029a312419f80011906254a0ecc4cd05a5015601e82d3029a4a4a01ec2d3007a00e4330972e807b00e46488c5c807308741698039007a142c43b403d85a600e401e865d0b56015403a850b0f71015602f83ad0c3e18ac312853706ee08a201ec03d291500e601e82d30c3e16cc29c853d0a76015426388d3045a5dcc5f58771001206040c4823f0d6a31543f481d9063a480c01c423f80aa0b4c30f803d0cce08b4bb98771098e00240c481810a7214ec4698beb0b6616f435488fb099a133c13f914d18aa076418e803980be0eb4a5780390d961b6464a8bc5047e2f6a3b8c2d3098e33542808518845b14e429d82d3007a015426388d300be0eb4a578537191206042d5855118ea31e460b8c3b00be0eb407b86550459) (q (ReplayFast.packedGroup 6 0x20cc466808902ea23240b8890b09ee16c40c088ad22f2219c10d8d77033a393a0bac04d009620cc044801f003a0d0c0ba84bd120e22b408b8e90839f12d4848891510ca5c5448381cf11921f3427b87e302a2526c3d0879f234a1ff483c47e3803e0074010802328d60e144338caf2b61073e00f804b070605940e747cd95f6242a25ac8650f9a1f8c4448c5f00a241440258dab009a3a4425a9061026a122448d939502ce3b2a444cafb12751f8eb0b8051119620ec41f84bd2e2e20da3e6c86521221f8c44490610006014402687cd12412226028804d1d22414402a8e1a8fc701440268e91090a1f8c00488cf20a11f8e3f184f712c11f8eb0b906712a61b3428588f68f9b1934a6e422b8c8e08aa047c06300ce0a9c16d808e8f5f071c44e47a982e25a723cac51124ea193433d84c70c56343444386ab1072217c28084fc8e8f172cb8288350e3e1f4c1ca95c48e0b1014307861b0f9d1c0e32286b70cc914fe05d853e8e03468c34346fd91b60fbc92d8b810c6630f459445678bde159a2b2c2db0aca5824ad542a5854a0b9a374c5cd080646d22b2c64105b648842b2911d0b322ef232cd58b0f5e243a2b3c6410436159a2fac5cd06132fd4a6c42c58a1e17d41b288a706c619641628309089119662fa850f0cb21ba437e851109c6002445046fd8a1e17d432c920f0ddf1404231800308f91ba6b4e85f50a1e196428886148cb30d9455042c589a21bbc0cb81670d723b3c8369035038e07240db8e951b5e3cd4162865907121c1415386e919251bbe35c86f88beb143c53485f50fca2c340ee86ef089a17c49b9916f09e6202c362852da37e14b237cc38b20691bbe28785f50fca077437784690a2249e4224851114d23cc4a9c8ab3066a3fc437ac14906811bbe28786a3966a1856004941e8c171e1443887f108e117d628788df06c62c341848b010bea2bec59c45f58a0210040b39651163250fc92784711012544c2db864710e22cd2287c36306d60d9c444850f14d617d40b3860b0ba613ec52e85f1091a18243198697239e2024280858b041a1dec6269619216d182e1b3836b11120d8c30545f586ce0dac44483630bea182e1848a5a8beb143c53587e509f63e449ac450f86ce0dac52e85f518f6143c30587e50ba613ec8b687ab0ef6555c1d68501098e13f2305d0a30a1f17d463d836706d6143c4f4891306d60d9c2fa8c7b14be29742e9836706d613ec632852b0fea1eac8e7877b0f0a1764aab87f1075a30e423845f586ce0dac4448363061114fe46888b3096d143e1b5836714ba13ec25d8afb0fc912ee57e916c896f179c91c448da4ca1fcc8429168889b29acba943df94d62a921dbcc7b14f10ece2808ace874329a44fc8a5715162a0c3e08a9e861703cc9f08664851f17341474309a5ce596c1f980b327ae1e4c1db806c86030f24815428f8bd20b6c23b42398bc6578c25d42378ea6202430a4215a18e08520e8c40503a10856862879f162907461b381550c161fcc83c96fd0eaa183414741b39e320ecc73e407d80ee01ec03e84b6835b3c643548f3482bb063c0c9815b81ca079a099cef31afa066c756411ba5ee4d9432686aa8213144400440ab8bf60e04b6f409d830a06ca040c0ab0139017e6a9805f1ada077402f8d6d03c2020202fc05f1b1e018c6db90cf036e3672040c04d1abe04c401a805f1b1e01446d2804f1af201346af806500ce0d0417f89332ef21bc424482391b62198c6dc405f809e01346af88eb00be04240408d52821304246b8811b05260a246cb811d872200ea08dc2ff004204246b8805f009e01344758d79046e357c09980511b4a12ac67580331aa6047418286fd1b2e0a1c01d80d91eae366c1ef8db92ae23682084c3091aa5017e6a9804d1abe01446d2848900be122c246833317f22ff4184830506160c046b88d970fc61ea4143947f0a59017e027804d1abe35e402f87470dda24cc6a940bf836e2332047c2e70075020697d811c80870c34499403b80763bf450d8081011e06b406f804303ce01ec9f48fc4811f3f3401d8efd1436398c0bb8df71a36023c6c1808301a23fe2047d5751f8902060408fc7017e023c7e240c782ba54ec08440bf9bee00ec77e80811f8e286c5ee8e62811f00ec77e80ed1436398c24490db1f79020601d8efd0296010c537403b9f8a02047e383f90076346c06b80871d663f34a6f93e91cc6360c0418ff91bed00ee0408fc700763f12043cdf701ee024437586e30e0202047e381dd00863f141fc93e91b06021c496815b054e0d0c1c38fae810302fc04781d51f8a02049de818a810302fc7598df701ee010c7db83e5273e121408d8081010e031c6c140bf817e148c28740bf817e023c0ea81951f9a138c6fb81dd03a208543f58e62842b023c22641d18086074205fc08f03aa053a047c0bf0312023a08dcfcd03ba010c07b80910dd61c0494b40bf9a3602fc75980851f9a07740218df701ee3f1404886eb0dea1bdc380879502ba134408d81d1890a146a08dcfcd0a7e0774262811b0d46398a05fc181011d010e7d780431b0607247e6404380863acc05f81c11f9902fe0218eb3017e398c0dd8fcc817f010c7598ab7016a04443e681d08087010c7318fcd038e3eba021cdf701ee2adc77e808701a6065c59d86e70e0602fc0ad80432eea1be2021c6ef04c2) (ReplayFast.packedGroup 6 0x2bec27d883b108e269442e80011615217633f8a5d0a1e1a243fc91d926862aa2423c4fb0ba6118c280941f090212fc1d6919c90772bec3ca86f3934e13ec2e9867f03ba35145ea85d596260c7c162438d89ee1bca1beca13000227a442e883b142e0df431a85d50c7a27ea1bec38d141a0df42799651141e13dc42e438d9076285c8488a150c76284c89488050d86218a1bec9731076285c505838d22d2202c362916d09e60df21c6c83b12e628541c688471412219c290851f10df131ca0f48678a1649d481d84f7141d218e9e4886290bb424450a48479076285c27d887d142520ee505883b141e284c42e8973108e3884431c00113d1217650985e71076283c202885d0a2e221cb7483c3142a10f427b91990f021834625485d942620ec5078a0d08ae00044f4883f108f442450a483f8b960daca1d483b942620de30a8afb0f29087e22b821e8f2f09acae7479190e21eaa3bed16d0f2e4702114c5cd2c5a1f6c36287d322860b6c2f484030452480426c916d04be098c22e845f2da113162e685e515d633947c99373089e1e7c3be813f07d213140f084d92d82314c3c8468f85ae58d22eec6e524710df61be85dd0d1d20ce0a19424905b07741cd88e90ebd209e474873a903f172c40f87d32c59207e1b388e690275b4426c480f810e18c23f3c2db0075023609f9322803b00740464271803a09c22e2c01d0b89109600e84248fc7007459347cd803a240201ec01d007916f600e85bc8f870074454476b803a31ca3a6c01d187d10de00e84368993007426446c9803a2fca192c01d064905ce00e8172867f007419f4697803a22f213fc01d04fd16c600e88b88b2b00746234573803a4f422a7c01d11c114a600e8a6489ff00744b144e1803a1b2225ec01d11e512d600e896c880f007462643c7803a31121a9c01d0b290d3600e8352863f007461e42e7803a30b211ec01d0ed508ae00e89508433007460541ff803a30220e5c01d2315067600e8c06829b00740a64175803a2fc2098c01d0fcd02fe00e8bee811f00745f44087803a101a03fc01d17cd00c600e803080d3007403f40678a46359a032c8b51a75018ea4d84d9080602f202fc4c303be14a2028c5e520fd013e2e48b308097429c34b4041925e3d0201cc151062d008e8a1946880434414477401d803a018c0348450803b0194031806700d205d4020801d011e0084441891720da008c01c85130fc500e6028905512620f241158958804705d4020906d1026147c28c8197090a1fac70f4021804202cc02580210826008c0ba8041003a023c02f906d1a86147c0cb8682804305d4020801d011e00e4027802111fa177484988fc807305d4020801d011e00e4027c08711c900e6011867f007205d4020801d2e460084478402382ea010400e808f017e008c97388628047010411e81750082007405f906d0046140456c882c80471794025804f0b6e1384b44926d05ae23f42e580230c0502fe0ba8041003a023c01080878b9a1794028804f10ce3e3c82a808705ae180c3e8908522be22b2043c5e5009e012c86c890d22a61584a0a402182ea010400e85cd011e014402785b120aa008cb54930f004215dc2b08875009b191c2b940238fa2421492c402182ea0104025906d003a16c440985cd011e017c02782d705be0b2c05f9259033a3cd440486e502620e543da8d43202e4c3c149801f8afa3d9200ec01d12c2013400f893b248a23dc27a9246803f059c27f401d92ca007c00e8021004656c4026808712764acc88288f6810f01bc36f88db06d60594aca88a2809b0194031874d108d01060ba8041063e021c488920f03fe01340e541ff8a2e20ca026c06500c6079c28b800900a2013405f8e85205647a481c41cb801207fc419804b009a072c1c287cc83ff41b40ff84b5038240d2043c31f00ca018c00f801d009601340cb81e71222153c09684b5069a00240ff404182ea01040ce906d017e40d2020c175063e40d483696170082254c46d88470a2e0e143e189208083014483680bf1e6a204c2d896170082007c00e9055010e203c41f882707920f1c41b84bd069a20ec767881f02b2055c10c84e6810f014482a804b00be018c03381c10a2e0e14767800905ce021c43790648f9b023c43347c390f21f0445d431fa06a1f0cb0b838307021f344a988790436211c0328063009e012c026831e8f9b018c1c0838300ca023c3e647c391761f0c1c0808f10b91f0e3e1885d0096461c456881f017636623f7c6450d611f0e3e18c8d0fdd213e2c6817b2079204e0268e94891f115c24747e38e9a53f23e6c8130e9b079c0ce431f83ce0c7a2d8c04f1f1d0676025804d0c0d05d60ce867f02ea1ae211ec505220a20b20bac1750d5208f428a85110c2a019403181e7108e077478c423d82ea08f4463851a847b05d43549617033a01940338517047a0d043a6800112a624ec2d889208e9b000448845b1879217b420284f712565b3211ed61700a208f445888ad116e0f24812423d809e013411e44b5803e00743a6419da12206720e7c7d12d4106760ba89610d72585c3548957039e250c25a884f0a2e245449484050d9a18fc210819d11f912d60328063009601340cb81e70365073e03280630096013428a81e70366213a0cec5792866253a0bac8652c2e4244025804f009a12d448a890d039e)))) (q (q (ReplayFast.packedGroup 6 0x51c73d80f5126639ec78b8fd5027a053c19a9005023233440384419a99640321d1d3bd27e611ea15fc24301b620a20e9c7210dfe074a15cc07f0be5074e2448552828b05148d0818a82eb09240ba40e18892495c21480e0838322749194063880a115c3e7401f88924244b6b80630d72007c0e981c1166e2c2c59a914b2e1a140459041c1a122065c153841917722dec2f8906d206a45bc15c82bf036e07044028f8f1b5e141c79a8ecf21320a2449683a31eca1b9c543871526ed10660cb841916fa1d6c564441988321fec3bd85d309f60a9c85b809f0a0e0afc81a44198ba6111a0e9d09116ca2d9c59f8aff06ce17c48b788050d8623a490f8a77063e2d6a00fd09105ae074c00f87fb0fe61ed484284190b9657145a185e50c0510661de916f16d1007e0e996d72122065c15382d7083213e41de8b69206a45bc83682b9057e06dc4048f8f0a0e3cd43da828903be078400f800e89f3172caa0800118f629b453d86852b8a182430794490fa1106658093c9051b000452d41d3adae424420c87d30fa21b0c3bf81d3051a2c349e4868c851b1de42e696d72122065c153828d09f236bc37290b72d8213ec591800105890a361539017051a141c27cc0b5096d111e27d971a88335b5c16b96a92d42179458781d3a06a337c8488197054e0b5c15f82c11b5e141c372828d03a6405c1ff84190fa65a841b383bc8833336c2e686750ef2106c27d83bd21160d1476781c120d90ef62f285e716fd0e8e1538345202e40d414682bf0a0d018eb6b90910892065c13482e305ae17ecb0f83851226490403183a316ae2c045b28b4d1682101422b80090bce1064ae2800f0b8e12642bb831f14f20d941de91ab0f3a111c32290b116c6532c95c43bd89e6155c8588287077a101c2c1441996ca179c5ab8457080a1f543e8877f087a0f0c1e4800116c629e4b188585157a1cb45ae43a38bf60a9c16b83a316da2dec5b885cd09ea49dc22b90950f3a1b943da96a110ae178c2bb8b7909f256da1d1c5fb054e0b5c20083a3172a2e9436684f524ee115c5da879d0c961dec3c284190b224254372843f078615d427cc2bb1b31106620082a7247210f437283c30836140c2e88bae87471734ae287d30fa21de43bf85e70012173420092390dca106420d83ad0fbd018e489961f2dae065c03183a309f600fc27c85e706ce16ba27cc4fb0dc213e41b38be50b5e1fcc2cf90bb221a2b0a370c4fb06ce2f942d787f30b3e42ec8868ac08747587cb6b80bd07462cf457a84f708ae0d9c5f287f322e242ec26a86bf8b4a443455a43a38b9657143e986c3000231ec41a860514e1018e0318aff16962cfc5aa845706ce10143e7943b0c6a2f6c18f8a7680c700fc0318b6f09f22daa031c5d300c64994a0d86be80c710042e984fb054e1fec3f987fd0ef61e148b890bb0d8a42dc372806306ce110c2cf910d15b9018e27d85d32aae42dc20097130fb2018cb6584430a5610fca5c85ed0dc20e8a35fc60d0d7e0c7c8cd8a908d7f18cc306919b1735141e6a186e51b5d0ace9a387572cd1012e27d804b0c12141a0e6c2b3022e0f240e646a38f2245b2350d2a70ad244ba289c46928a212e4289889c855710042f385cd0ef61e143da87c7083648e415595c4884315e421043398672077c1cd460b89ea1df2226c0bb05b6179cae287d10e461dfc88582b087bf11341ef45d5866a582a29bc6bf2979131647d87cb27bd019e0338da68937119c17d85f28763100c262415f84f205b41ae40858c723a6a01fc4130cf202140af849b156600fc58c86452c4223ec4d7811703ba390c4f38e90807f126c0428b0d0c9a587c4d785fb166a00fc59184f5076245b43c884708763173420184f522da1eac3bd87b5082e2cc41d883ad17922caa24dc6b70935057e24d808502be1adc59a415f807e126c35b85cd09361aa404285fb164613d40af8b192c3e26bc58681dd22da179c3d584770f0a0b5c29b923882bf021427a85cd09361aa435085fb24ee1e74586887116a211c2042c6450c16104c22485d52c4202140ee86a3134d021627d90670ba62f542958f3106d61e9c0bd81852e0a3b2c70d8d3f010a03dc0af953b02191a8e4d689a50f2a26a4443970507861e0443545d58c16175458b961f0a221a8c4d645d589361aa42ea961f0a221a8c2fd89a51352179c37e45d58c1617ec58285e70baa269c4898b110dfb5c143c087d324725a8405a82d7267d175627d860b0cfe077435187170fea1752379d16d2e0a1e9a305c60b09f6174c01f86fd0de626a41b581dd17a91bf633f83ef12aa077438f460b8bf61914489860b16162c1c1f7836b0d1b000452e460b8d1a13ec1f792611642182c3fd468d86d61a34379cb2100022982346c7470df9126e01f868d08e217ec32286b12ab649f433c84130a36126c2309233098e1ebc751871929991a362fd927d0c8a1ac4aad86790abe1a3428d84612466131c3d786ef897215a4a6646a389f607748b687171a8a1e9c1b5970514c20c7c58e468d8d1a17ec8b586a322122c62351c6452ab617ec8b586f28d1b104c24286452ab6157c33c88fb0616112474a90550792269408b8aa886f31ef43f8403f88c6140433c84130c8a1a8c35b83790d1a00fc45046a390761bbc28886a28ddf17ec93e86b70dde2cd2423c5ed2bce0974223483b8ba6) (ReplayFast.packedGroup 6 0x57ac04c406b958a1344025899d00722ba404c85f700d6146c8848ae7113207441a6844d155a1aa490e8a028097012c035803915d2145c5688ac50a2a2b6c22b883f08590266035803915d22b8c2f180df0a2a145c5628adb15a200241e48405087a227c3c0857722861c0c04c96cc81bf267422380df03ba0384b9994291e69038642d803915d21914004866481bf111c070803915d2056c83b81e700765ccc06f82db140617ecb4490cd0536317c1bb8bd0888f267401c8ae90d6e2b9c03586a50d5222641a68009088e13cc27b88a115b50d3601c8ae928b62b1456d844d069a38845018aad251e2942223c99d00722ba40ee86b711322b9c0008a5106d62f52035c03915d2483c03586b715cd10b60008a5080d72b1401c8ae90c8a01ac4ce96211406207cb118aac80d710b456d84f700722ba432285cb00d611345569335140510b601c8ae90c8a172c216899d03ba11345019335155a0d9c38b8771157110b601c8ae9122610bc501881f1559026627b8ae6807300e4025d09115cd00e6562803915b613dcb918ae4807300e45568171013100e601c8ab909f610b456291450be22b6c929804a807300e4882806f15b500e634a899d09d22b6c01c8546885b12345624099a83e118c2809515099a026204dd2c10166026a215c2890315041e32d85f2806b011401a8106861b383c1868f588487142c350408d8b9610142f3812f2b8a5b34221843d0a4a14ac12180d507c60232214c3ad193d108e38894e4859751dc63642b9a7220b2a148c097084642441488383057202cc07286b90f7241b215cc097057209b41af818522f5108e15c826d06be025c0c28423029645ea211c15b012d107e0a48c8a857305dc04b4291812e05dc9b84097812e0154103d0910d7241b204bc26d0946112202ac64504da0a6ca2781a50946107c211835f012e45e4a1886af0cbe56dc1c1867d0ab2198415c820717d6114cbae924b1c363a44830805520a1025ea2781a5053645e4a18841f0d5e108c04b95b70cfa19442ba83ab0cfa0a165f58328812f069414d944f083e108c19081a504da0a6ca2790910946107c211835f070645e4a18867d012e0aa448e89e72a7205c40bd82850d5e2fac214866b0c5a317c1ba829116b629dc5aa81d901790a160788284885319740498482812f0694136829b289e128c20f842308521fb404b4429832a19f42f984730cd50ae633e816d0571108e1c1835505e64edca9c818a883f590c9724419ae765cf45b443e18a5e18dc1759412877f458c1df85d722fa10e41fd93f080cf019c6d443b185de18f42cd42a18c76115c95f87f30d1216442cb8aea815b177c8a780ad04de1daa056c5df229e0a84056876a869b13dc382930c865315d41f88570864f13d41d842bf8c662372151c30b1d1503860a480e081a302cc06842478cf6144a122c3651059087633a8a10841719d43d64075816601d20f6c67f0a1d051e12381ec823719e408d41458cfa126a08cc5cb17b503f61a6801c80eb142c34b405980ea0162023c047043903d626684cf00d103be0b6803081c3052c4d540d18bbe021c45792c0819f1d1431184bd0ccd0326091812908da03f4446408b812203240458f16819300f480c80cf1cf60324244900d18d6405a064c091019e39ec06480e11b2e03440cf81451a5d0386a8580c9032e4e440488ca91a5e064c06c901701c23e8a064c0cf028e39ea048d017019240340488d97007a40640678e7b1c0e03d40778f170a46562480e86f118c61b74a908d2e81df0324635900c819300f480c80cf1cf612241f091391c0d024680f8091201a405c01e9019019e39ec24495751d7a03bc0da939127d234bc1f983fb019103be70380cf1cf63c5c0cc87ea8123405c1f693e8807b00f480b4071864e024201ec3f9007a03bc03881d527e6062a038c0711e2d03be01e818f00e3509c80281b7203d00f6038803d090a033c73d8e072a0e1faa038c03d090a381c0678e7b0fd6033c0389575203d00f680f803d01da0a8a01ec0cf1cf6381c78b80ef007a00ec3319021057e0f9c20c40ef9c0e55d406780711cf64e841fc8fd5029e091419480ef20423df408c820a848b502c0a741199faa3c5c0458e07019e39ec0228245083e046420cd00907c6106220fcfd51c0e033c73d804507ce091408c41478fd6381a0a2c1771d79022e06b808b1a5d034e16e89ee819f407c0679017036220ca067c145083e108c75e8fd51e2e051c80b90190a46407406780d31c0e062ca97842b09560e5c7d1915d2042091432a4423828a06ec8b0441f990e40120a3d005038e22fa0a2cf1701a6121424f84ad201a05140a3841f1a5e40641f080491e2e04fc65490170a4640740a780e10852365c20984232a6e402436d87672a6910a67ea8e07006a40648ae9021048a4c8a0a2c145083f127c80c8f17095e148c80e901723a24fca0a2ce07093e4064256900d07c212140a281bb1d7a03dc9cf40d381ae034c697952f1b2d051e0e39004819f0f9480484230891032680484b1008a40848048489026a0f8c2b580c91f460f8c01985530abe15842bd8f7d264653240688d9681930f8c01980d904864c8a045c0db01a63e8c6cb808b2722007c647408b81a6365c04580db1f46405c0678ca9083e10b415b80c882333c5c7ea813d006a1b2c37686c10dee)) (q (ReplayFast.packedGroup 6 0x3f6a140d2ff0a3508ae42b84f30a02142c28d8461098e0a041b1891506d608ac4c8428190ae26e44e892610ff61dec952955c814f20dc62f96df0a3611849ba96df0a36118433c8beb18be19143f7844900020d5c3f2802501ba10447ff85130502029c23f87732eba197c1e043578cf25b7c28d8beb0c8a051462f87ef12be20e41b9912f028a118423f856906ae05b413b495f8892191432f895f225e217ca66495f82360dcc104495ba31205bc0a646178c2e0aaa4acc001130d0a4e149818c92af00043f245078a0e0692165c6912daa19da002c37325a60014165495580021c8a0e6c82306ea215c3db87b9039a1d9a4a9c501078d25460f68a60929f07742e984fb06ce2f521bcc3792231152e903854a92870a3455346e18aee10522f7d2ff10961482146c8c516062bfc8af88050d860a34370894315fd0a3637086050519073610d85ef0399230e4618afb15f123164628afe9187230c57f48c58002230c57c86e10b96296c9e487fb0f6a23144d18913128358b41be48c58dc2296c9e487ff0eca2502461c0010dc213dc46188c514b64f243fd87f30ffa1e143da91710d8a023457a4943800231ea4a0d70b154d1056335868d0cc90d6e4cb91bd13050416a1986968207041408142c181fa0b048bb41058efa0dac1ad8373174e4f2404587f9020a47644a08a3b2dae2b844ea9343082925063be91bd15c10d6e570877d164a0bb41ad85990c6a0dac9588ba727921ffc3b287f923b21cd413382610b3e0cd49c4827927960e6409b82df0e3615f4196832b0c8657da20ad2ff17110d6e592877d06d618d454391a50ffe1a1490f86870ba62e7c27984e116b109e617595fe84ef09dc89f835d06b616e413c82fb082924f61e382c492770fe4836459b9066166c3d7493185d659c2497c3d11d451f0e33487c30cc9159645d885d107e159443a492b8f222c2c58b8b210c66173ca2f49298f220bbc3f649278c5e408c03f49238ef21c0c41187b90d9a1d9a490c03f15fd086610c90f6923712e428d43b7a1220eda1ded09107790f7e84883de874342441d042c5a1220b1218ad091062924668488be2922f424448c45b3a12216ca48ad09112a9244684891808fcb42443f2433ba1220cea0f7d09103dd080e8488202801b42440064419a122106204ad091012903c684880f09133424444c490fa122304a486d0912d211266848849892174244ae44907a122572a480d091247523f6848923691f3424492048f7a1224772426d09110992126848884891e742444b5487ba12221ea478d091128123be848893c91d742444ad48e7a1222eca472d09112cd23868488aec91bf424455948dda1222b7a46dd09115ad233e8488a38919b424452048cba12227e2464d0911399231e8488a34917f424449348bda122248a45dd091161922e68488b6c916f42444e348b5a1222a0a459d09112fd22c684889a0915f424458c48ada12229a2454d09113a5229e8488b22914742445c3488da1222e8a444d0911541220e84889e490f342445034875a1222b2a433d091135d218e84889de90bb42445bc4857a122278241fd091145920ee8488b90906742445cc482da1222ce2411d09117291fb68488aee8f7b42445d747b9a1222dea3dbd09114851ebe8488b7e8f5b42445b447aba1222ee23c8d09116691df68488ba88ef342445d24767a1222ed23abd09112bd1d368488a568e8f42445524723a122264a390d09115151c668488a928e2b424454f4711a1222d02381d09116c91bfe8488a208dfb42444dd46f7a1222d5a376d09115791b9e8488a788dc3424458046dba1222d8a365d09111f11b068488b9c8d7342444ec46b7a12228f2357d09116e91a8e8488a9a8d4342445c64697a1222caa1b0d0911759036606c91e6864b18ac0a282f904e102fe05f8277064a0d84206840f05f600c21e0d3ff078111be33d846f01b91a36330941e8d0706dc867467f835e5154328c18725fd18b61b3890501160ddc4c845d7880a0684384870f2286203426e86132d15171e29a912e8b4335243418db68b3742445228af310462eda249c2df01bd090631e935c82072e9c0008a9481bf110c21e80df0205011602480450925085612793b680cf1edc7ca8215072e3e72032c0650dca019a032c0650481160e46090ce8af7419c354902e8a1f0774287424d80b64a3412641cf8bc6553c0e7456f82ce54522b5c6db02ae547a2b0c3650735157e7828c771fdd155e1b281551691126e339849a80a318ec02840c3ad0e511c1128c348103058c06180808aa718fc5e9422789ee023203cc377011500b6094812b00f200b401582270651144e0c3847c8a1f0bbc22b815526961c2485245078bf64cf400b44f981ea11f2274c47f0026120a25ec5f1179d12c61bb8192895f00fc1be44ad816655f224dc2ef08ae1684b7184572bb911b618f8b9a888f0c7c4eb442da996510c2b743cd880a0f244959468869b17a42f389ec842b0ccc1b183930f6d01a62fd9124806b01a41a083dd05fe00d2008c0110d8101de2c3807b00ee17e45fb874d079a089401840e18cbe55da06fd5c52eee4c3a04cc9ad01762c2a035d5970039012e0aa84f706ce085201ccae500722ba4884803915d22b14025899d0132192c2fb8ae700d62ae427d86a280d701ac56d8ac50096267444c844d1406) (q (ReplayFast.packedGroup 6 0x10544af89b286f7118408c83670c8a0dec389898686f70d9c1b5c9c5023222dc4cc91bd12ee0e041744367938a0d7445b89c109ee59e43f990851392457c4cc435d823222dc319863513860dbc4c342e98bf6029a08cc9a5116e04644bb881f1389046617489c90c8a0d744df88b7134a2664321811906ce261c31a833511d25b142c9873b13824d742378771090e122c1ed89b30a0213ec82e8feb0cc2415a08cc9a505d227241ae85fb0c8a22dc1b58987023218cc5e189c28233266432289bf116e0014b62859313825a0c3b88a97136604644e287ef18be1b821b5c9bf1332190c4d288b705fe18d447496c50e762704904846f04260ca21aec2e9139226941ae898706cf00044e2435d916e23a43af82ed0c6a0014418882f0f2a270427b823d133e1ce48d2815702b20d1c2d287cf08ba266418bc335078209e2174c9a5116e01bc4e0831702a246244d9875b13310afe00282810da50ad62fb80a6854b2194334428f8a0213aa145c5d309f616b211ec7a10ffe0e32009c005002501a6ae180ab070201a4a8595731182019a009c013261108c60f0852a841b00141f741e982e24b7204ad70f02f6550a009d1672e1500160f48013003a004c24081e906d600140a881650516010404a85bf1cfe29da04ac36b0902004c02081e9000a059411e828a808313ec04a4005800a219424081e90cfa0d8c020909d0516083427980f125fe188c2908231293a03ac148428b80260014240836b020629ec43f8994841b0104009848106d6083411eca9110fa262a106c04100260dac73f8a7710fa2612020c013000a21940f4804106c6580c8c3809300760e540a781b70521053e0a784531e69024e3cc923280830d8c0f4960300260014432848106d642741748623008217641068555247e1dcc203842b06c600ec1ca944f08963cd2020c09308320e9a009c1e92b2a0d8c0f48005047a12040b2828f0a3a14a485992c702da2194179867d02f60104009828b0e264b4c85f82b50cb657345ef428f83d20d8c859816d0fc508f60f48005012f0bcc96982c1217d024e0498bc5149e27c454784fb057d024e73f853b14e629242e7893e800b07a432280050017153c38940058bde0d9c27981e909020dac1b1801d00162f144c58a9103ba0a3c3fa89f1151e570c1c0858b02f600149fa8f1880170d9c0f4801d136a09b42f7836b06c6002c049947706ba4d6c0a8816d0062025c4c2899118be481c1dc92951319025e0f4801d06d60d9c2f7800b06c609b4049835d02a213cc04b974b232229b204bc1dd216a0d9a049c01d0c8a19f41c08799279a4d349fa80c920ee024c0bf83552ada17cc3498625186211cc86886a91fe20e4c11e8d0709da35a46f48e4281270e049a680c906c6500c84e8093012e062a11ec9850e3e262204bc381015e031414482a501121dcc4c78981132225bc32c898c80170d8c002838106c600140059403213a07fc0498291012e1bcc38e83951e61024e00e86450d2a08f435486ad18be199433486b3240e108c12c87730125002e1b180050c8a1a5433e817f02f60d5404b85f30d2608f4354800b150219a401d88c1072a0b7c8c2837a800b09b41ae817f02f6001403346f3812e05fc0ff871d1f8117beb1181e886cf07a4b1183668ac736d414843678ac607a400e836b0bde13dc1b389910de629da4a8c7a722d90d9e2b181e9003a17bc27b836b06ce317c4a88815103226144a98381045225ba4a8c1e90ac626d400e8c5f0bde13dc0ee8f1d25ee25444a9d17b26b525462f781dd09ee0dac2b1887f14923c7462f864512a21aa468694670179254633488c1293915ee2bd906a90ff13dc37945ef8ac607a4240836b178a262c54884fb03ba3c7414789e713e20e0481745638a5207a21d3ca8d02062a741d38a58890307a41b18952847b2a8c3839623132107a64a8823d063e158c231850109023e2ca1785ef03d11e5e28092ff0a41158e2b1836712a2000459045638ac6254418f800106ce2ca4b7b87f3210a21fa2b1c367047a25440008b36847b158c4b0895106ce0d8c4d6896b164225b44a185df016614143cb81931da208f24b6c4af09f612ec585496b83ba13dc3fa896c8ac725844a8836706c625ac2b189730a2e0c7c714497392e6059c28a868d0f99158e4a184af089224842b1906d0a2a25ce495896d863e2ca22b1c56308e208bc9e98ab092d758dc8508b291256258e28592fe92c300044a8cb810b960d9c1b58a5d06ce0dac4a884f7229229ac533896312c1259e27b91430d862596b7691aa92c70d9c1b5895109ee0d8cb9185cb14d6258cae287d322861b0c8d5860d2cf1258e16b82db06fa12bcb1a88c292c30d9c1b58c651306254427b83630bce172c226847706fa12bc3478942910b000400e4231832e2194442823092bf15dc3f74839811639cc3548e76906f18fc21045bd80f601cc26585bc8d030d9c8fb85bb0e021d543cf868090035ae421e47efa8a649923b9c26d0bb2083488a95928e53045cba691928ad31ca4886453789ee40f21e0ca87073609940ef853686af20042384281a2861b0c1c6422b8b4a037a053c7ef0c8a5b7c053885704560a0431582e906ae13ec4dc941912b623d48c489ad1322275c0a886350b9e245495843578c8a08ac140862b0d1a0d5c4c8895b089240ba1abc375066a) (ReplayFast.packedGroup 6 0x25f41be8707071902863db8a3709ee154c95d853c8107191447686b1145646c451f83c90f6e016c2d493270a2a25f44a7902b143e1414401405b8c8a23b402d80a106fa020c99385170d2a033c20888bb049a02ec6278daf18561f0a067c64511da1ac499385172c7e016c04180a101aa17842e580cf023226a420289670f02317c2e340d5935a1e44590824d09ee313c42740a1ac7e4c9c28b864511da1a5405080cf0822274427b862d12f9028605080cf81064c9c28b864511da0934627807b0b190286050963f264e145c32288ed0d2a104440f897a8143191447693270a2e016c06780d502aa07747628f2101420c3206ac695082204643f283150b9613dc14086890b761e043d387d30fe62044068d1710119033e99385170d2a16f4067841100f3001403c40cf83ba40d4a128f2081074c9c28b86790381016e993805b093e145c32286b10b7224dc16585aa80b70dcc9b1805b00f705ec97f405b8c8a1ac42dc931511da024c02d84cb0c8a1ac41b985b90b520c6498a855a80b7191435885b906e60d6431791b10ddd00d601a83630142033c79083931fc201ec041817f0086016cb2a828907ad016e70780e705fe05ac33b8e8500b6034419f405ba722016a041c035010601ec941408386c6033c0ca84f3008634d403d8f2107263f840a88cbb1b3a020c06a805b113a40fa06ac0051152219c20882b30dc9020e271903e80f7033c79080a105fe383c03d817f1a6a035c06a80831d0903560dd903e8107020c499407b9c1e00d40678f2107263f841b1903d032a039c03d82e70f9101ee0508197006a033c79083931fc2095417f807b01a23a140dd80ec81a35de481a83f907da40e4244902a819f033c1b18035014205ec07590cf0c5245ec19040a181a2010c05082c5019e0882068cf2107263f84bae80350f2640d2067c1ab207d02867078363014208a41828fe1083e0d8c01a8043014208a47908e0f060a3f84127821103ba1f940b1816100fe00c41dc847f0cc6548a050c043058a0014050817f0166057481e40a1808600147078d35019e3c8409b80d703ba1c8c08780838de21b7405080831b3a06fc81f40cf819e3f841628035000a04c40a4817b20ee40f40ae816101a1033e01a8cbb072604e4790817b207a033c20985df021e1bc436e95371b3a40d40d3891d24920ada067c2c5000a0572021c03506c6010c7f083931e42033c972404386c600d4969816528ee0d0c707800525ca09b41658e8501aa3d6411495c7008503563118255245618bca164035806a04741b189351e4247cc81a4035806a04741b189351e42079481f81971a6a00cc0059039029200ec0d581b503623b142558d9d04ea3a14372813505b2315c06c83dd17c100d608e8363126a3c840059039029200ec072815b032e05dc7078ec502764f6437586e3207e06d40d88d9d1d0a035464982d918ae092c01a411d823a3f820d2c36506f9057637384f50e31051e23c82870ab903b63ba84ff20d900f6315846f0a024624a218bd8801730ac33090350016198432d803d028e53c431584c701da079428d906c828f002c330803d0cfe060c49c814b0d06051c1a08255007636dc74e8e251c0a35220a3c33d01e9002e33081e700161a0c49d833e8017079407280eb01da079c1b1865b0cc6051c33c800b070e05740bd800500024c6414d963504024724381415d83ce03ac072865b0cc6051c33c836302ba1b6414d415d829611cc0ae414781d603941b1893907160e3c33e871325ba0bcc139810102da434c0d282cf028e0eac75441a586c606920f3c66103ce052c949803a83cf230416b893902961a0c0f3865b0522107ca8681fc85230b5c1b1829083fb0d8c0fe91c718850ede1db8365128510460128882861b05e404540a5814a330a14ec005011508a6186808a804b0a7411487b5004a242c42b800f0aee22cc2f496a122c61bf214ec025121608a43da8857116617a435c85c90c0508a614e886704520dee2808373078d08a614e886710ae08a444280f0845322a414e8857004a22cc424884d06f608a437e437b853a219c164c88510ad0a763a980251166215c00094d90e45011e32186d4804b17ec16488b10bf6029c01288c90c86215c004829d0dfa0d7443382ef0bf6112402388a906f6218c32588710e7e10542bb92870fa21dfc43583c30aea084c19683310666122433486a920c100961ae885710ce17ec14e84610c9a121437e8675116219e45f58795115203c400089150e46009406e841124d61ae4297863705561cdc39f879d04f249bc3f58aae808f215c321886705de173422b840309ea49dc38f90950f3a1e6c3d0917103be000448a877b23b21d943d287231782105c9048525066a0f940238398853b0a744b188c8874f000c230937485930e04053429d853a1dc4454429d8a16215c1d3872309a2121400485fb054e19e445883350a36029c05985df053a1e8c2c18ff0853b25a49eb82c906820a721d3c00110ad08ee1cc839b04760784291865509b10e360b880be86f75c642bb864508290daeb4a880926d50d9e00296fc86bb22dc1ae89c5015626fc08c89c906ce148426b927509f626ca08cc9c506d62562055c9c506ba046445b837b071a144493a80ab136625dc27d895c871b27144e485e506f622dc4e285cb06ba046432484c72832))))) (q (q (q (ReplayFast.packedGroup 6 0x2192021c0230fda05943a587ab0c7a1f1440391d92b2a22249ae81111a1900f6088819f097211543c340298086054401e87ab0f7217c401483752186201484c808f0f223b04056c38b006b219401a408f82e2010e01180ad0f7200f43d5802910ae010c2d99549011e0ffc452836306ea18f434f80b510ca077436b829909522222021c03d0f561ee42f8802910ae0dd486188090f0a033402187b6819b00f401480cd0716219476240cd807a1eac01187b90be200a442b83752186202c362880723b220243c2863d125211a497187032472066c0cf8331042603342e185b7081e1c9a066c03d00524a64aa440ad807a008c23480ad09e2229410340ad807a1eac3dc85f100520dd486188090f0a008c234927902d61c0ca2683c3093a1862021c54725b21c0a01ec0290f2a008a014d0a300471fb4014802310ae00f4b1187aa807b00a40118857104600f43bc83f500d61c0a01ec0290046215c1b9850102e500a601487ab1046010c381802310ae1ee492785f108022024402878522861fc421e92770ece0f0c3bc86470a06118c0b385012a2616dc25a803d2aed010e01487ab10461e44494802310ae190c34d88052286426402191050ef2252c3ec81510b4a142c8868363084d010e01487ab10461e44494802310ae13cc02192c50f7a4414059877908ae252c116815109622222021c767220a1de445587b880531ee441187910cea190c3ab804311120d9419a80290ef2115c20280ad019a1ef407091d926ba482424484c1098623ac3ab80ed2d9a1e848d2876523ee1cc2076c4050a4613d41cd87030ec64b143c287670bda10f2070c7610f365afc26a40cd8982115c19a86430a5e1cb431b945d0ec21e6c2ed8733047609e2056c8230ef2115c32288890f2219d432180ed0bee2a5c3de8bbb07c21e2c95a40438f7224a4411864500521de402184bf019a038427984f508fa1c0c24183bb06ee249c2ef80ad0f265a12070c4bf0046215c18f83770f7a038428593750166249c0b1819281c314bc3bc882300461ee4b66879b23b21e743c2877b080a24a43c886430e06248c36685d10bee15d4aab96c1128a084c3728331087e04540e940cd8c8a190ca65847f0906119460884f307e25b34aef866b0f36084c1999670808700a43bc87b91046190c02183c3299603348c784cd0fbd010e01488230046215c3dc80ed0bee191417f8757008658c42ba85890b0e101c07983c5023a556c1c280e11c163c6c7ec814103c20cdc15e411d864650c42c040f3a04e4164354905a81db008c42b87b90ef2101441184570f2219d449486430ece248c29887c1079241ec3db848f0aee17ec1c2878f0f16458c42387e10a821ef2066c3c31c4613cc8c740438bee1914b1885750cba198caad82968053008c57d88568047208c0cb80230f5600a43c880f326a6143c0ee870f0ef21ec4280852c8053065c01187ab1046045c0148381019a065c0ee8042819b59f48b09344808738e49b48889066a160c732402980461eac32280431046065c08b87b700521d9c10d81dd01da033459986a9224e4d6a076c0230f5619e40cb88fa8053008c3d580431046045c01440cd9c8600b61b98562805317dc3db8645032e1ee401680bb01da356c0668b1b00520ca2076c1970d52146c3838d57251a02fa021c823032e008c3d5811701da48743db81dd0f72073405d85f72586068c28d870b0f0a4b643a787028047208c011811d0d2a045c0cb81352d9e0dc496e9141071e39cc4328042826b208c32180230f6e1a6c40290990d2a065c3c889291122445c3bc8151051d008e08e80232c36208c34a8117032e0e2ca0f87cb10ca3a1208ec823023a2222011c8230ef222443c88273023a22248e9815103ba008a08ec64326864764403869a80474294aa387090b3a008a079c85702aa1de40a883750686208c08b80ed0cf64624280969d098a1124b8040ed8c8a19e4076885710460dd43c892c30a3607742fb86450c56140467180f30aea140c10993030e821c345ec90a5285e0eca079c5011c4503b642b87b906ea208c08b8767079223ec15140e7a79e11249f884a281ab1a54002841081a34f3c96040a18a8639b418284ec80230f8c00840838c8a23b4041803b279e40d2041c08300b6191499388ed238a028400480d08143020c02d864511da4c9c05080d1946603444e580bb03ba3c840728d9c81a3208c002808b11da28cca9e8b85047a46941bb83731512536458b40a18106016c32288ed05b6231c434886d0b960014050953d146213dc4b38be50f021e9c3e980d10fe5028602d8645283e598a041c0a10c8a46c402d80f30012035404188ed01ce0c049758ac881cf1fdc253866681ab19148d8805b014200245bb8767264e23b433c800501aa039c26780ed17421454469824d13b903b63b3883507de173c5b091631755039e005866681ab46c402d80a100121d9c002808b097e191435885b70b5223b433180d500760c644218c2b03060a2c21a8b6081ab0ff43b380050116502c12b9113236610d40a3970d16c1028606a86450cd2016c33c80a081cb06d462740d58106016c32288ed236253441ed83d927c200bc33695b3279a315a067c89f184641d2041c64500b6020c00491b10cf20c2c33480a1923e4a2c81540838c8a23b499391b1147e28ac05085150106) (ReplayFast.packedGroup 6 0x26407289cb056a04643e089dc81cb026402d807b05de02e401180052d5656440ee87510eaa42ec3b691d90e1a1d741ce872917160c7c5444099815e021c03d805b054e0e1c02c86450cf602e458b89ad0132045c0ee88fb1c723a040728d5680b7021c03d80af00b202e4011805b162e26b41be800512424624014815116524d4c966921e80b7021c03d80af0c8a016405c80230c56016c4e5800503ba1db4544895b0e2e02f202dc0af0c8a01643158463010e016c25a80ed12fa17ec01180a70a02256c93989b908921aa4b8640ed8046001402d807b00b2118c0578645096a54540a880d19d821d54386935280b702bc02c8087004607b402d899113ee17ec0ee87e90e2e29da02dc059004607b403d80870c6a0344422884100b626e447485930ba613ec932875f08b2116c4a687f90fe6099c39a90bb062d034603d8643022e0cd4011807b05de209c19740af810e0e2c05740cd888e2642057c8650172148481f4087810e010c02c8377015d021e021805900f6008c280910515f62194066808700462e0c1d884fb14ed033622480232e1a2d9a057cafb015b2194045408794ce18d405c807b00462c5c59b828d0c86174c2848b0a80b3008c0028059164203344e89623174e02e45c28023015a2a4431a80870fe642148c140ad974e016459080cd13a201ec05c8b850c8602bc1bf8a3726d6201436180ac815f016459080cd2102274202cc0d100b20d0c06689d101722e1403d80230cde19145b780af015a1e043fd87f321761d2488683850bf609742cc859f0b4a0b5442380b5263a2e8202cc213068603344e880b9170a03445b780af01da02b43dd87f3223242ec5d087490446089402c80f481db01ec05c80d116de191410982ef170a190c01180af0e761eec196920922320ccc5488ba10cd628a42bb8b9b0a1a0eb42a540d1974e01ec17780b9170a190cb2f80ac819b033402180ac819b008c00280b900f61fcc84287c5174e19140cb867911f61fe48ec8b85022e4d0c41c8377152102e603d802310de118405c80cd13a200143248713152218d419a96ef010d033643780cd174e02e403d8023000a034451b9157100a1b0c043921f0c6a2e6c1b78a9081a35b5c05c40cdac4602e6011800510de02e4230807b004602b43f987ff21761d943a4961f13a24864b8583331522131c24a847d08fe11b42bb84f3085102e64378b2110de131c5d3846100f6008c23e84f30d1501ee03d8adc810f008c90f86851736174c04340af8046001436188e9243e11b454840ad8046487cba08b9b010f00a45aa407b86ea2bec0118501220a2194224970d1575017653b80291531016e01189ad05da18d40029189005205444eb85cf2561010e0028022806b177c02e977d087100a628584e08047016c01a885700521de4021879102aa1c0c8e087a10e1e07740d0811109ea008c3cf8ce50f5619348b887a5234a1e743c287ed063a167c3dc944d165e149a02dc50b25fe008a01ac05b006a010c3c8802306ca222403d8865071216f4230831f098e48cc42d94cd26ea0cf42b983f70b1e510c71480af05ca08fc497407b80861e4402d836511120d8c01186790c9a145cb0f831f19420bdc17a8e290a1601d404380d080b7065c01a8023090a016c28b8461015a01ec70197791cee06bc0dc818f03161c7480940ad80521de402d87b900861e443f680232c3e1edc8fb875123b21d4c3c289290a2e0cd4686888702220f0c23a82ad065501ee1bb888880b71eac432808b00861e4401184850fda24a48d7863d069e184440291d921320ddc760910d1112167c36b971126ba0b0c0f084e7046a0b8201ac0430f2200a43bc8023006a016c03d885702aa077475086511d7101ee03d802327aa1d9c26384610046587c3db851700865894ae083c302221fb4494856680f7016c01188650116131c2308513206a1f24224850b2079016e01a80430f2200a43bc867300460d94444805b0f5621947628cb7068a1fb48d787b9101217c420287c708c2131c18f93750f7a1744381405b80861e4401a80290ef2016c42b815503ba3a848dc8ebe80b7010c3c8836511120d8c01185172c3e4f543db8767045e3e043f640358046016c42b807b006a023e28b93d5185d01ee02d885702a2010c3c880290ef2008c03d85170f5612f43dc407ba00206040bc84c71079016e07681dd0086065c0118649005201ec78f8f0f18a202b402d86a510ee177c2248f1880f701ec01140438046023c03d808f0cfa008c021835517d5010e05c8889019a1fb419a804310ae07740118f1f1dfe16ccbae88c100b61144330888e81db35d401140cd8172023c0a880290ef21eac672879f171e007438140b9811e054433e80290ef2008c1b882f301721eac672879f171e11841908703020e4dd205cc2f30d26008a047c023011e193405c888906e20bcc0ce40b985fe007404787b921060e043db804310ae00a43bc870309ea12ea047d0830086215c0ee80290ef21eac67286c5071e0b0438184f50a55010e01187ed032e121402185170f56219431e87c5100e476404795d106fe22249ae87eb1c1d023e01187ed0086145c3d587c5100e4764014877919ca46a43cf87b90be218f40b28197068623ac3ab87b72b2a01ac44487032e224d7426d926f2472085c07c845d01725b42021c0432c46)) (q (ReplayFast.packedGroup 6 0xdcc009803b0d523f22039c5cb17ad01a6442802280af0e0402b40678bce16ba02bc37300270174322947700ae065c9b8815104da4b4c97282fb2b4e019c35886b500e6004c048851b00d24a0c17182e505aa057c26482050062030c21b807b0cbe050c104409180ba015c9b892d32b4e019c03984488027003404880951402004c467409583ba025437f90b92321025643f801313f9024646589f110fe27aa033c0230bf6077403388cb13e2172c0028bd680cf17ec01181dd00ce28049e588ce80cf17ec2fb81510046019c466883f010602443528c2f118d019e27b8e21002627fa02bc05700ce0072039d47725ca0bec2d840678c8a019a02bc64500ae019e10c871280af015cb1180d480af4dc402b84532026020c352807280af015c9b884490552082202bc0950ada015c124937102ca54e4033409580ba02540b29370812b0ba44b84057a8ee440402b807382ca029a02ec695004617a402e82d72c4602540b880a125a60074039805d054e4f3405092d3003a4fd4b1180952ada4d344da81231b6a06ca050c02300020a9c02e9623012a55b407286a91b6a4d344da812306e6008c2f482d702e21a9c07e80a30f32150c1a18127014213b40668759021d028e34a8072812b0174153934d2c4626d409180e51b6a0dcc9e682d7004617a434a9595213a420c26f801d0d520d4c04a808900e703540788072812b028c001872e80e716bc208405d80460b6c07280e700ba01cc15386a9032e00b2039c0e500ba1aa40738197054e01cc058817d01c63f02039c0e7032e039402e86a90c8a19f4011800311f6051491886930ab247e41d3885f079d01760738197012a01cc7d59645026647ec8b091a10d2205b407d864505fa0a9c322947700ba00c41e794cd0772521a039c09501ce065c1538073251a0eba039c0cb00e6032204ac0e7032e0a9c62780e7032e03943228023012a000c08d80ff02da05a40bc817b28ee45ec241807f00620d641d285b912361ad204ac19702e202fc04a80ff030e4c1a073c023000203940739623004617a406a80ed0d5216bc27b80ef237a1ea44cd40ef8f52262a076c0e72c46039406a80230bd2029c3528595017216bc31a84f71315039e34a962308210396072920f0045039601182a701ca0b6c01d84df2466137c01180090e8a4272072c02300020a9c01187e7010633441c1934d2342339c1a8808b01aa4f3400e93f50c0d0336002836c812f025c00e40b9800a06f2055c04102b902462f683cc811f188c0f94087800a080a03dc46b125d016e00285a280b300145f2404386ca1752011c04300b6016401184f70502254202ed4772abe09dc1e8816901dd011e177804680b7016c03d80910a2e587c02c802300ba28ac2029623000a28141be8281047a1e048d2910d110e167c29a405d80b601ec048808f06c60164011962300ba2ac456487052d56469411e405d80b601ec048808f06c6008c02e88d911aa2c2c05585d30b9e021c46140ab8046016420284f728761a2422f845d0ff61fccb84917104be098c409405d86c6098488691a50ffe008cac8805909ee2414930837700b9023e23085172c3e02ac090808f098e221c25983d1084a039c01180052025023e04780ab0386145cb0f867900462fac893800520264f3c4a340ab8a2e3432048c05b012202ac23086490e260164011800500de1b7c58540ab88c2131c23e8b7d0046016427b84e90a160eb45b385d32aba1ddc3bd91710ff62592048c05b098e48c402d809110ca48ca048c05b00f6131c324846110ca216c12c811f225e4dd442f407b86ea0d74011805900b6010c11e8765234a1ce42308841108a01ec4d68ec1221a05640ab859904ca131ca1d860d08ba0c5c35d89910dd60ddc9ba810d209d01ee02d802300b213dc021807b057e278c326823d0eca1184268871313223ce40f083730122007465f8c1c80f7008c02c823d0e8613dc23080ab0dbe278c3268375014e0ad42fd89dd12fa086c3208681135a4824389899080b70164011805b139601ec4f194630c6a18cc066407b80b6272c03d89ad0046016422b80d507de26e401489d70c66164c1ba407b80b6272c03d80230ba6173c4dc8447003901ee1ba802300b213dc22b866f000a0fbc34489b90ff200a428589d70e5a14a44c8405b80f6588c02d407b80b6191402c802309ee01ec5b58b17000a08f439c91a50eca02e42e992612e2650ec3fd84bf08aa1dec95295568173008c02c8705000a5aac51985fb0cf202f40148b8b0b9e50ec22a85f3004600a45c58633000a177c05982690c62102c0a68a890baa2b5203dc05b00b21344011800507de01ec49588c5010f00a4594407b80b2008c002823d234a0fbc22b807b167e00a45b986330b262b2203dc02300b200141f78063106a166488680230c6618d402e831f0071016e02c802309ee016c15f8b9680b70164011820d00b2008c27b805b0c6601ec00282a080f72d9c0148bb080b7016401184f7211a2d9c285805b00d62cda02dc02300b2423400286870ff221946708457043a2bc202cc05900b6021c03d819700b6016405c809880f701ec02d8059085e008c057c00510ca0dcc045407b80f6008c002805900b6021c4f187c5100a1b0c90f89d700525d044dc409982e20a3a043c6450649016e05c807b010e02bc02d82a7070e) (q (ReplayFast.packedGroup 6 0x1d416b85c9005202cc00a8017042a18ac05140158bbe029c23192e324ea171400a40a7803a01642e4802500da0b5c03a80a390ca022c33283df0aee00142f280610e321f44842869c80eb172429784cf099a219413f808b00620f7c0029259115a1c644658809128a22d2036c50b0166128c03a826b04de4fe43b58193032a0584a134025805202cc3228c5f0146009414d806d04a219aa051c4ad0a16317c3228679003a02cc2ef80eb0a0e064c4508877035206acb6f405980521a8c44d801d14c6225c40f89f301462a3c27b80590ff61fcc3fe87850f6a45c4362808d14fd028e88292750ee21e5a050c8a326aa237204fc7150af21a8a04cc5e515a641fa04ac2530b1d024679a8daf1d2a3b3c3eb892c80fb2c1c40f8a2680d3250c40f8a18804b177c059850b18b6484a00cc0230032004c4328025000a022c1b98019804a172c03d8019000a260c31a8069136221942f28893134e0094002885b0aee1c6a034c01900d212bc4a1837d004a01ec4c193c90ffa1b143f991710ff61ed43c28821104a1dc44d4822706b901a600c802500f60d6a033c1df01bd0066012800500d201ec04882ef2c761e0403380190d0e1c0495787fb0ff21fcc3bd8735217644342cc859f00fa134404a896f0ee226141ae85dd216d025600290bb221a099cb1d875f067209e407b80c680fb0094002809100d2006434387f3217644342d2859904ba0bbc957963b0fa61e9c3c0875f00f601f404a8023102a206401280050d0e1fcc8b88098812b0244012806900f658ec3af801905de4abc00286870fe642ec886825d0b32169403e815722e21fe439a87fb0ef61f4c3d38781066a0ce413c938918fe0e640fc82d722420254b60882b00460266046835c812b4eb4661407d804a001434387f90e6a1fec3bd898b066a3ce413c93890732036c07b81f905ae4e4c890841b136d00660128069012258ec3af807b0686001403e838704d2006427b80f11316177c05980430e661cd485d87f91902443200cc34300fa0e1c033877104d2009403480912c761e043af873b05de01ec00284fb130a0cd41ae839905ae1e5405e86430b26482419796830426122c60c801880fb13cc033802500d20244b1d87bb00f613dc27d807d13162614aa18771056a0f2a03ec02500ce13ec27b84f300d20244b1d875f05de001479c81d50046172c9588151087626dc62f88a080cf009403480912c761d7c0028b1f00f6265442a8851012a273cb6285930206116c22c8099243e506c03e85d300cd026619a82ef0ff21fcc39a90bb0626443413383c0812b21bc048802500d2001458f807b132a0cd41a1838b0a3e19246588fdd1a1a1aac33b4091804601ec4c082ed103601a401280050b964f2440f87fb0fe61ffc1ae87850f6a42ec3b285e72b8a4ac4044ca8705be169419c80de80fb00940028039163e276a034c07b00d2009431a860d000a262c01185cb28760d72034c0250c6a18cc03e806900f626044c688f50eb6261203ec0250c6a18cc002807b131a191447a8023130a172c62f879509f610544c486890b0a1fec4c790d706b901ee000802280d7207c0114069804a18d431989db063e2652033c8f51379009603382c90dfa01a435c806711620094208807b00fa104431e867117762014035407b8dfa019c4588025082201ec03ec72303d24b74454815109b501ee03388b10c361834012841100f6192432388c910c6087c04c88a880f7115433e8025082218f40a285f305f209c4454845711921a6c40391d926ba044428f8d0c80d7104486185f106b901a6011806900ce0dbc45884110c7a179489488090ef61ed4035801d0dfa1734b5082d7289e027cb608031115101ae01280ad00d30dcc033c0251162104431e838b004644a440487bf00d60b5c485826900d2019c35c85d900f64c645e1820f0aee218c14f85eb04260ae203dc4110bca219cac385a50c7a44a4485826905ae201c8ec873505de1c8c19a935d2e22084ca0282b910c60a7c1ae81f9287e1fac187406780f601a40128411116218f4011912910ce01ac485826905ae201c8ec873505de0e2c1bb8723066a5c4431b8311042607e4141806680f70094056806980d6009420888b10c7a008c8948867100e4764177838b06c60e440348c5880d722c4011895708221794161895480d3084c16b890b05060ae49a0406785720a7a02ec6ed066a1b9a02bc8af0d2e22b40ec88de80ab1c6419a88dc80630d8c280893c805b0dcc011802d0bca004c432808b053a21e48af806b1012202c37f87b50d8a5a841ca8031253205ca018c00d0a5500b600980af10c1004eb11801300ae4f341bd82d700d201740118db5001a4fd4016869508220354033835c805b07740d68f3080270dec02b802300f60004b11826d06e6004c03e802d0d5200c414d944f00aa54e40bd93b706bd01561b9806900f601f401680130d52022c01d8449072a06b2018c9b50cfa06140bf80c5025a0704095402d86e626d4136962300aa00b40bf80a9018a07fc1af9403011259f424e8031236e4c0203ec373002626d4011806900ba588c3228695082225d44bd80d5041a0a744bc86a90006118403e80550746404a03dc37300260174034800d00f6022c354901a80f70174034800d00f60dcc009962300d23cf44f3857a80f70174034800d072a) (ReplayFast.packedGroup 6 0x2f40cb800d000a001c0258b59051e05440688abe80c70034003804b16b2003432484c70a0213f420a885f048e0a92020d0a316b1003601180410bce004c4a1800d00b60bbc2e5800500c6019c0a883490ea61ed42ff85770c8a317c20a406780c611240068019000a0774b4e81ad021201b404f4063801a006400989430082074402d800503ba4f2c00080948083004c4a1800d00b60bbc00c85cb000a11240ee804b27962cf4536831f00f20ddc058868d1ffe4ac435481510f99003600989430b96001400680692c3e244c05e8b3d09ee5c6c11e87f3234a45c435f87d8801b2bec03180c306ce1ff436287f3217645c43fc87350ff61ed43c281970026250c00085e70b9600140208c7f29b20bb450e800d00e61014988823100cd030e00989430c6a0004020c9eb008232aa031c5cb000a244c031860d0c6a0004a1d8a7080c70d9c3fd87b50f0a587c05e83850bf6244c2f380131286172c03195c5025e0b5c2bb933f016a11141e183c917ee2d4a05fc1171cf902c6000853a800f001c0588695015d02c60588943000e02fc5c180c314e229b48b4880908c6140406280191096428c1ff85b7017a008c00385cb287e29d43238058818b1a540cb844910ca1be2061c94300de001a05fc0b1128629241b480068163001c34a837701530014056400780461a5443280bf000e02b405489432c061bfc85f82db2b2e188c01d87990162199a003c6ed017e065c8af880d0eca201484c88090f6a1e142f2863d0d960d8c1bb86e705d60b0c19c82df05b60dcc4a1957f000e2a1c1158710817f1bb400c81dd017e0d8c36b83770dcd02fe00c86ed22be201c8ec869510ca000437380bf268654e437a9233017902fe05f869510ca0b5c000801903ba053a05fc6ed0032457c40687652c5202ee000805c807b101421e869f078600f2058c6ff0dda18f489488090f7e15dc91086db0b0a126422740a9868600041db40a7836a06dc16840a38cf217ec31840838d4a1ab4041409f811602763548ffe81370f9c06c40958e2e29c2036c4630a25016e00c86450046004c036807b00b6317c04a8aab148e38845544095812a012c52740958b9618d495588e902aa1f4c56182452c124c3a047c1870139016e011807b00da001432287950012016c01c84150aee1614313871b149629340678a5280b7016c00987f32176023c3fd87b50b96191437085fe811f167c2f38aa9150e292a03fc44d0b2e16442cc82db01760ac4b57844280db01b401186450032317c3ca84150aee21d446d85e7019e23842c288990bfe1f6c362916d09e6228203bc5f700b101d645388bb06fa0b6c226925f0b321e2436382b080db008c00c801311be237443a8c5f0c8a077430580010dda1d3401494370aae22643a983332be25ad2032c50b0166205c181876a80c3077421840598bce1e143da92b6801f179cae2800f0b2e15dcae9843c80a7037c988404d8b9613dc4b396b2805f1ed4027402b8c960ca2013c3850941005e3548864802b02cc2858017004e00ac00a83ad0866502c43293ed0cc90056015802705ae00541b180590b9200bc2bb850d0e8e018414a87d50c121dbc2a4402f804e00bc17182e501ea00ac00b88650cc900be0138017005e013400187990ccd00be015802705ae00541b1801d00b2142c2bb86c925820ffc492802e809b009c00b87990cd500ae00a802705ae005c1b1801d00b2142c62f802b069a120c1d693cf25821e641ff866b0aee00be2e4852f0a1a180445688cb04161f42015c015004e09f462f8679050e005c00e802901660b943b885fb0c62102c015866b054e142c241876b22f60eec20e81f702620aec0c68221032e0192015c40b0a1650a421983bb23664bfc44a876a804f01b400b801506c601642e480290166177c0268269044617e414f8211276e07e42a8802f004e00ac5e3857100ee15dc02983ad11c615343b787d500ea19e4b4f874680eb2fac1e940538a1602cc18d8284809b01b400b801506c60164014850b0166177c0058551009a014c21c831b28f215d41d481f1092e4a9a026c1f9075a238c46582db0076000c03a807f0aee56dc02685b517d6532a03fc5c90a9a1eccadd4075a76e539c60a400b8a1602cc1788bbf0606026c40b83b50b82109403f81010be64dd421d80032a56002c047858904b501b600b801506c60074014850b016601b41788bbf0606205c1da85c104d2109403f86ab020217cc97f93750876449c00480030712002c0c889168007000c432406d8166142c0148095002a07e400b836300b201b462f866b2eba230420f845109060eb4471809f1e2901b600b80b30a1600a404a807500da21940fd409584a65ccca43809503960fec219407580ea094c63e9733290e072c23d407588fa01b626788651916199a00bc01d0166177c31086450c8e005c16b806d220a4b8c93a84090b8a4b9c0b5816f0c3e0e2caba829f088217f2036c50b27be19243228865002e0b5c32d806d0a323ff2036c8650a16301416340178c8a188400a801d0a16005c0bc85130296002c7c5865300760a1c13f8175071207aa00bc6470c8a005400e80590166219401d8287002e133c266865b0cae09fc1c490c91f0a34d47f08f2120823d6409e80d70afe252200bc50b27bd005600e80590a160094036807527be007402c802500da)))) (q (q (ReplayFast.packedGroup 6 0x172c02e826900be2c1c53e863528361fe43ff87350eca010c561405f80ba007c00380010026028c1ff826900be177c05980050b9613dc11e86890e721d9400a87f30c6a45c43ec8b0500862b0202ec013003e001c029805c80bf007c003801300a6587c02ec01b00f9007e62f801f0c8a58842e5800509f61a243fd87b52c5a1e143bd84130026014c0cb806300be30cc71485f71e59007e00284130892007c04e829c803f191400285cb09f61a243fe86c50a56077c118851700261fec3da962d0f0a1dec20984490cf2014c0cb805d03020624031805f070a007c368891f1a62019c7578df10df63972033cebf014a3822031d0b70dca12da02fc5cb000a13ec34487fb0f6a58b403e83ef14490176224857a80a72bec432910502ce014c2809515114a41aa029c4fb000d012e0b384d10392071c0db8090808b13ec2d740338c2e46aa00dc0330002005427b88810ff61ed42e589410066000400a80b30bbe13dc44087f90e6a1fcc85d87ff0eca001402291710ff61ed43c285cb00960bb463f801b00ba172c27b859f0b4a27fc039804d09de04fc029405d89ee000400a88810fe642ec54340458c6a46f41be9197008500fe43f80068067004c0574017802e003443280332146112437c4033801a2194416877d083200041ef808b00d606040c481870066350c79a8ecf1c3e077c2b594b880670034432800108a648ca00bc00d1066005cbb2882d0c860bbc00380010e8e00cc25f941f0efa10648e0849b01d21e6c183873c8067005c019964b0e8100ce00688332eca005c08b86430065005e0228019001a20cc00b8167105a19d400395150f5e00fc2d3975e808b003441980170032059c003882d04c22184a8a85b72d3a140422487af04ba00fcbaf8c0306f25c641e482130aee24447638c6727fe0d14149900a807f10342db85010c8e2a5c315842d17b1005e003800d11ca23cc41685cd0efa1064201927708ae42543ce91710ef61ed43d28417002e167c13396a10bfe017c16e809a802f173420192770f3a1dec20b83ad105a19d400b8ca52cae14c447381e32ebd005e41685e910c2178cbaf84572eca190c00b9765150e1d448ec88732412239c109912a80674d7400bc0010e8d003600b800d0c29005e006801711ba00cc486803f02a604a4000801900aa279c22981dd1c6d00fe46e890d0032228c33c864511f602fc74886a91d2900ce00b800d1146001c45380090b9a11240208033119e17ec1c296df205a1304134801f1f520b4416e82df038a39f44148e08806746d466d8cad0d52334a00bc00d000e005c45791c3001a005c45788db11f2231c00384f5117e22f43058019070a112445c8cad00020aac39087370ea61d8c3ce836526a249bc0ac81570c1a117418b4017800e100c2e68017006621e493b84f50bf61e74322805b070a21d45a8805911c100ce0038017095e115c20185cd0c8649dc27a871f0f3a1e6c3d09171212a1dec3c2878d234a1d943d280d7082e011429283e50986143c37284b70066000404388b51d820cd40698398802f001c2e6915924ed00362248017001a001c2e6803f0082017400c838700ea32b48da860b119d017600684490c9a19e428b906d1fe2197c00084611a1a221c06e975d024209ea020c4010806331201fd64d0d1a14447f84017802e1444224961f0032001c01f800d03ba182c0d6800108c2317ca9c85130e321bd41b28fd0802f587c00684490cf23fc42ac8d0c801b003446f805b0a2e483cb0f80070b9a19d400b86a7120e21d443c840104c246d40e7852f11c23cb401c40178cea016cb0f80070b9a4f54483887510f223842008261039d003619a80070b9a0034b0f85170892005c0008335115a01544658cd30dd1005eb0f864d09ca44dc45682c5119616dc13082db055e15a438a400d8f2a00640ee8007066a173400b8391001a12bc45385e909ea11da006c019001a001a00bc01903ba001c2e686bd095e003630580010e31001e006802301760034020801900c6250c00387ad00b6008c02e81dd002e02f490c87630ebe1ed484c8ec1221a054448785990b3e5924b26868d0a22180c45290f905ae023c7824063801a001c00987ac80bb003400387ad00ba004c4a1405d868601ec1db40418046001c00687ad002e02f400989432c3e010200bc00d000e1eb42428023002600244a180170e22112403185150dee115c20280010dce0edc376805d0c864bb437f8083070a007c134902d059a0384109893080c7003400387ad0046005c00989430c8a5884020c0010dfe1b9c02e92ec802f001c00687ad090a006402d81dd022e005c0208e431e62054c0944041802e001c00687ad0032016c08b848513ce4d947484017800e00343d6801900b6045c0ee848508922cb40d6801726ca02fa006c04112860dcc00680a880830034002800700822afc177806316b21064034823d0fe646948b88c29068d018e03382a7001a018c00c84d102ce219403684f32a265a7422485c30b6e007c81a80a7038e0724048406d801a2194280806b889241aa033c00d000e01ac511404180ce13cc03487f321760102034c00d000e0014984921f14f60c7c5af4041801a001c05e806300320104002800d000e019c2798c850ffa1b143f991710ff61ed43c288ff12062d0c046802280cf4bfc05e406380c6) (ReplayFast.packedGroup 6 0xf241b0402b86ca0bb433a85e7008200ec01588fd20e627d430884d30249009e26380268077172401d888c808317240f78405007715e40428102803f000400d8013001a2bec004859707fe101438c88a70612028c4674003803e0ffc00d856f0082001c2cb8001000622d401c87af002622ec0518309107d00e600d8001116a0ffc2b78041000e00e444288ba8007007c1ff856f080a000c02181028007006c00f83ff0ade101400087190082001c28585970026192c4538309119e00ec04080032ab5010e000801b07fe15bc38c8041000e00e444288a6807316742d282ed06ca1da41a3402baebe20cc41b88e6804f1184851801b004e01049ba8006804f587c43292330002216c12c811f0c92007c121800910ca007c00d83bd08c2000400385cd10b648cc2bb82590bfe047c3e888d7210a1dfc1e1843d10ba454c3d740038bf2000c3238a55065208943b5401f80122194013801f0016065c6718223080e00ac20991050a1614643ba906d099e08cc9f885a080570024013800b08922194103810b00961462013c01b0002002400f8027090a0ef40cb88b510ea1ebc8af82eb066a201c61b873523b21facb6b8c59010e084c13c912b0c6e1aba013c01f21460024000801b2dae193c2fc802b105a45a4404887100b2001c2e4802680570d0c47b802b06ca0f7c38c801500670c9c003402b8686193c2fc802b12c6005a015d169046e2014af08058803f006c00483bd001600040cb8861107e232c01b887b06ca0bb400f88c72146233c8b484bd1012201440687850f6a42643b283470b32571419c8492803f00dc43d8197003d002601983850bf600ec00d8013001a142c57d88f9000200240268c0311ee09a401280150bbe02cc0148363120200ac021885d11721abc66286410c6e00e2021c335120209a402186a106c21b043c18bff07921d8cb5f9028808718dc023883b009e1f543ee87350eca010a023c6370c8620dc446803988ae21cc30e87610e72010a015c8e111b621d441b803880130e142fd801b00260034285803b0012295433c802b044a088c285880f0182119c27c40338c8a002c01d8afb002623e400d800d000220fc46588cf006e231c43c845700521adc29785c90c6e20dc02380771199002e00580330077145c907801b0026003428585170cf200040018d0d17d6221c52a8121254e07d41f583d527aa17dc0d7841d0f4500ce005886505b600ec1538001012500b6000801b005a012442e803322d10126000801b22a6201c8ec8049116a214c43a4049a2a600ce0198808805b237c45690ab08e1009e0148696801f0b6c2f48261001e45bc40280272132536445a400f8f5e5d7c00b8103005208e42e488e68017012400582db0002006c028800f005a014c3a388b50e422f3438a402d805a21d2029c02d10ba42ac3d7402d854e17f416d80fd005a001c3ea85cd223a02642cd400f854e0e8445d800f11bd014648c82a706860e841b2847511165d92024c00b0002006c00980090c8a0122026c8bb115e11c431f8421020a227a024c2db0bd20a9c1d08565001e238446f88db07922004a6c400f88ea0d5c457400b801e006c0248013001a002432585f70a16295401582a72862142c000801500160cd43cc93cd279e0924203855e8093003c16d82a70002006c323886500762a5c3cc93cf0cce15dc02483351fe901263a38721002a18ec24c829480671ed4016400f8002006c46d88750e9a003cbb2924f101220143da909911a25364003809711bd003e00d80010026003400485f711be142c007821314aa00aa013c261101220143da909911a22a1c02e400f85b6098416987250e561b1c84c91a90fba2a1c00788b4803f0bb41b285e70c76493c4fa834f10122014406957f0f0a1ed484c87650112014200dc0010b96006c00f91eb0066001c00280272dfa1fec00d87f3210a007c00a80530f6a00b41b48b928067006c013848d003d00b644296d7000e2344016401f804e006c00f8053032e040c00296fd0fe645c43fc87350ff61ed42e5866f2b8a04bca1d84f7009a01cc8cc82df05ba186c22f803307d20e5c02496bd000e0c4c00a40278036009c00285cb0c1a50ea02ec015000d009e31a801b003e014c0cb81030002009c530801f015d009e319863500022a3c30786090bce00142e5881d0d32512489485a50eee1f4400a85d91012001c3c284a50dca110a00dc053003e006c0818005004e5bf43f9908522be2b0a013c635000229f200dc0050b96009c27b86890ff61ed402e80370bd20b6cb50801a80bb5b5c00285cb09ee1a243f99085004e01748af8aa880bb007c0138b0e806f00b41be401b8036001a013c001003e009c0378a84804f007c002860505da1fcc85d96ab004e01bc5174027800a18143f990bb05da007c1349351004e0cd40378acc804f001430287ff0eca1fe439a87fb0ef618d4189831107320e6c0fc82d7026e448400380a52b19007e00080050b96065c00f8007016601742f380630ff61fe43f987850f6a1cd48b895c52c5a0b5c16f805f09ee46ac039840509b2186c0ef83970886037c05a8071006e009c187885880c74f2400a405f80ba179c000801318be007c0038053000a005431a86050e3602e43fc857705ae1cd4322866b00ca0ccc0fc86cf0621017600f80070002004c2ef80b300a6)) (q (ReplayFast.packedGroup 5 0x426440391d90002005c00d801d003e1d3444888ac803f4d0ca1b88de803b1c84a1b88ae8037000c00486950002496440391d90026005e46e890d04821c62009c0970065002e1cd8539073e0d8c347800a801f100c2f2916f100a450c26e861310121ed43c280872d5200f41ca85d6801b22b41a587188017069446540098002000c00c800b00b6003417780090b960014007863527924d24474833527964aacac787f90e76075c0ed81990b3e1cd419589090afa1c6a007c003002a001c00285cb00b6006427d86890ff61fcc3ff864518be1ed485d8765221a48642cf83332c250026005800d0012005c001805b0032005419a8013001e07742ab400f8006016c00c82ef002a0cd49768365001e233c90c864d0bf61d8c01480a30f6a331436083ff0b920164027888c8027000c02d801923120544030400f8006006402a8719014207748ec87610ac100360058009001a005c00688bb0006006400681dd00b622b419a807f06fa17ec3b888a7080a00a402b864d001e1d8c1cd83630049003e34b85c92d6a016419d400d8006016c0068007001e001431a93c9237a0cd43fc87ff06fa1cd43b282692c19003e02e800d800a12bc2f482db0089002e004800b0e8e20b400b800300320774432800d02a210c4bb2400d8032462408181550a3e3b4a005c00910ca000c1c5800d0016001c28084fb2079002e005800d8012000c1c588650032040c01f850b0a6d002e28092ff0041002600980af0026000c00c886503ba00741b98007015a00c4081871f106648cc42d948908a6052479a400380360004001800f116a21740058013001a002445d850b0b2e0ffc1df86af0af257d4051883e8017006c00787af0072002c41f801f2dae22ea00fc00f00361ebc01c800b107e000c42e8001116a0bb401388b9003e44140148cc50d5e18dc10f401f8036000c007885d0f5e454c40291430072002c41f8027117221940038449021649dc103804b1989003e00f801b001e00ac442882d001e000c017802d006d00be015800f0006006cb6b84710052454c34b833b10121724b5a402b801e006c0038401001600dc01596d7002d00ae00f8449040e001c200800b0b9a112400f88650216113c025857710b61462007c01f10ca000c000801b032e19d40078747002a1c5400384490a6218e48a9820702161734200836b1012012c05582aa801f19d41a1801f10ca179c00d819705da0d9400780070892005c2fa8cdb13ea081c11b810b02a206dc15581c9038e13d4048400f803e0d941a180030002006c882850b0052177c007802b004e218446686b7005e08da015c8650a32200c015905f0d42) (q (ReplayFast.packedGroup 3 0x2c00686950716003c00392e72cb60fcc2048505016621949eb89690f2600d41a08318801f000c0048695001a0e2c004869510ca104c085400d8016000c00c800906e60f1c279887c8017000c00c800924b2201c8ec88090f6a1e1400085e50d2a005c242800b11ba1c6447888ef198a18f4b88935d0922044c4538097000e14fc05b96a9250e21ac16e80108017002434a8013002e002434a8003003249644068765100a426440391d9101200041c5800d286e22ec46f9711066a084c007800703ba002a007c7b50f0a14fcb5484b716120df2006c00d115a05543248015098e003c0034017800600640049259100a) (ReplayFast.packedGroup 1 0x230002001c001800500160022003c0070006001400484fb0a65002e2a286350029000e00180090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34315 : (runProg 6 (evenMask 217) (s34315,get4 s34315 0) p34315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h31 h32 h40 h47 h48 h64 h74 h78 h86 h91 h96 h103 h106 h112 h120 h124
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34315 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R (R Z7738 u31 31) u47 47),(R u1 Z8 1)⟩,⟨(R Z889 u22 22),(R Z5214 u91 91),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u53 Z1874 53),(R Z6102 u74 74),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2881 u64 64),(R (R Z7131 u40 40) u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z175,Z4250,Z175,Z175⟩,⟨(R u86 Z1107 86),(R (R Z5369 u103 103) u120 120),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z6442,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨Z3175,(R (R Z7262 u31 31) u47 47),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z430 65),Z4510,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1291,Z5530,Z1291,Z1291⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6785,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3441,Z7436,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z688 78),(R Z4937 u91 91),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1594,Z5790,Z1594,Z1594⟩,⟨(R Z2690 u60 60),(R Z6979 u47 47),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3682,(R (R Z7602 u31 31) u47 47),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4065,(R Z7768 u64 64),(R u65 Z26 65)⟩,⟨Z941,Z5256,Z941,Z941⟩,⟨Z1957,(R (R Z6166 u64 64) u74 74),Z1957,Z1957⟩,⟨(R u121 Z2937 121),(R (R Z7169 u64 64) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4298 u120 120),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1126 86),(R Z5413 u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2223,(R Z6546 u40 40),Z2223,Z2223⟩,⟨Z3243,(R Z7298 u31 31),Z3243,Z3243⟩⟩,⟨⟨Z532,(R Z4608 u120 120),Z532,Z532⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z5562 u120 120),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R (R Z2452 u103 103) u112 112),Z6832,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3505,(R (R Z7460 u31 31) u64 64),Z3505,Z3505⟩⟩,⟨⟨(R (R Z728 u31 31) u47 47),(R Z4964 u91 91),(R (R Z728 u31 31) u47 47),(R (R Z728 u31 31) u47 47)⟩,⟨Z1659,(R Z5828 u120 120),Z1659,Z1659⟩,⟨(R u53 Z2731 53),(R Z7015 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3741,(R Z7649 u47 47),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z88,(R Z4105 u120 120),(R (R Z7796 u31 31) u64 64),Z88⟩,⟨(R u4 Z987 4),Z5305,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2000 u40 40),(R Z6290 u64 64),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u57 Z3014 57),Z7197,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z315,(R Z4368 u91 91),Z315,Z315⟩,⟨Z1164,(R (R Z5455 u91 91) u103 103),Z1164,Z1164⟩,⟨(R u48 Z2247 48),Z6610,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3327,(R (R Z7367 u31 31) u47 47),Z3327,Z3327⟩⟩,⟨⟨(R u4 Z566 4),Z4643,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5661 u103 103),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2571,(R Z6872 u40 40),Z2571,Z2571⟩,⟨Z3578,(R (R Z7487 u47 47) u64 64),Z3578,Z3578⟩⟩,⟨⟨Z747,(R Z5004 u103 103),Z747,Z747⟩,⟨Z1761,Z5966,Z1761,Z1761⟩,⟨(R u117 Z2750 117),(R (R Z7047 u40 40) u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3792,(R (R Z7675 u40 40) u47 47),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4206,(R (R Z7834 u40 40) u47 47),(R u68 Z159 68)⟩,⟨(R u53 Z1038 53),Z5332,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6350,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u124 Z3097 124),Z7236,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z366 68),Z4418,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1205 u22 22),(R Z5487 u91 91),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2323,(R Z6697 u64 64),Z2323,Z2323⟩,⟨Z3380,(R Z7410 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z626 78),(R Z4716 u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1499,(R Z5698 u120 120),Z1499,Z1499⟩,⟨Z2623,(R Z6931 u64 64),Z2623,Z2623⟩,⟨Z3616,(R (R Z7554 u40 40) u47 47),Z3616,Z3616⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z5052 u120 120),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u4 Z1827 4),(R Z6030 u74 74),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2806,(R (R Z7081 u64 64) u74 74),Z2806,Z2806⟩,⟨Z3835,(R (R Z7704 u31 31) u64 64),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R Z7747 u64 64),(R u1 Z12 1)⟩,⟨(R u86 Z897 86),Z5223,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u117 Z1905 117),(R Z6118 u74 74),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2914 57),(R (R (R Z7139 u31 31) u40 40) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z192 1),Z4260,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u86 Z1114 86),(R Z5386 u120 120),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2198,Z6462,Z2198,Z2198⟩,⟨(R Z3182 u64 64),(R Z7272 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4522 u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1302,(R Z5537 u103 103),Z1302,Z1302⟩,⟨(R u106 Z2391 106),Z6791,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3462,(R Z7441 u47 47),Z3462,Z3462⟩⟩,⟨⟨(R u78 Z698 78),Z4943,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5795,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u124 Z2701 124),(R Z6986 u40 40),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3688,(R Z7619 u40 40),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4074,(R Z7778 u31 31),(R u65 Z30 65)⟩,⟨Z966,(R Z5263 u103 103),Z966,Z966⟩,⟨Z1964,Z6186,Z1964,Z1964⟩,⟨(R u121 Z2941 121),(R Z7179 u31 31),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4310,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1130,(R (R Z5420 u91 91) u103 103),Z1130,Z1130⟩,⟨Z2228,(R Z6568 u64 64),Z2228,Z2228⟩,⟨Z3247,Z7318,Z3247,Z3247⟩⟩,⟨⟨(R Z544 u91 91),Z4616,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1349,(R Z5573 u120 120),Z1349,Z1349⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R Z6838 u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3540,(R Z7468 u40 40),Z3540,Z3540⟩⟩,⟨⟨Z734,Z4971,Z734,Z734⟩,⟨(R u65 Z1698 65),Z5837,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2737 117),(R Z7023 u40 40),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3760,(R (R Z7654 u31 31) u40 40),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4113,(R Z7806 u40 40),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5315 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6302,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7209 u40 40),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4380 u103 103),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1175,(R (R (R Z5460 u91 91) u103 103) u120 120),Z1175,Z1175⟩,⟨(R u124 Z2276 124),(R Z6630 u40 40),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3341,(R Z7383 u40 40),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z589 68),Z4674,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1470 u31 31),Z5675,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2581,(R (R Z6882 u47 47) u64 64),Z2581,Z2581⟩,⟨Z3585,Z7501,Z3585,Z3585⟩⟩,⟨⟨Z751,(R Z5011 u103 103),Z751,Z751⟩,⟨Z1782,Z5982,Z1782,Z1782⟩,⟨(R u53 Z2754 53),(R (R Z7062 u40 40) u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3801,(R Z7682 u47 47),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4217,(R Z7838 u40 40),(R u68 Z163 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5338,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u121 Z2121 121),(R Z6366 u31 31),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7242 u40 40),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u68 Z373 68),Z4478,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1235,(R Z5498 u91 91),Z1235,Z1235⟩,⟨Z2342,(R Z6725 u40 40),Z2342,Z2342⟩,⟨Z3386,(R Z7417 u40 40),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z631 78),Z4730,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1507,Z5707,Z1507,Z1507⟩,⟨Z2646,(R Z6943 u47 47),Z2646,Z2646⟩,⟨Z3633,Z7567,Z3633,Z3633⟩⟩,⟨⟨Z811,Z5194,Z811,Z811⟩,⟨(R u4 Z1838 4),Z6054,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2810 53),(R Z7105 u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3841,(R Z7712 u40 40),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4055,(R Z7755 u40 40),(R u1 Z17 1)⟩,⟨Z914,Z5230,Z914,Z914⟩,⟨(R Z1919 u103 103),(R Z6137 u74 74),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z2920 57),(R (R Z7146 u40 40) u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4272 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1118 86),(R Z5393 u120 120),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2212 u47 47),(R Z6490 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3207 u122 122),(R (R Z7280 u40 40) u47 47),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z493,(R (R Z4540 u103 103) u120 120),Z493,Z493⟩,⟨Z1310,Z5551,Z1310,Z1310⟩,⟨Z2439,Z6806,Z2439,Z2439⟩,⟨Z3488,(R Z7447 u40 40),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z702 78),(R Z4948 u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1617 32),Z5809,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2721 53),(R Z6995 u40 40),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3726,(R Z7629 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4079 u103 103),(R (R (R Z7784 u31 31) u40 40) u47 47),(R u65 Z34 65)⟩,⟨Z970,Z5277,Z970,Z970⟩,⟨Z1971,(R Z6222 u47 47),Z1971,Z1971⟩,⟨(R (R u121 Z2945 121) u122 122),Z7188,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4336 u91 91),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1153 u31 31),(R (R Z5427 u91 91) u120 120),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2235,(R (R Z6592 u31 31) u47 47),Z2235,Z2235⟩,⟨Z3259,(R Z7340 u47 47),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z551 4),Z4620,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1367 u31 31),Z5579,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6850 u31 31) u40 40),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3550,(R (R Z7476 u40 40) u47 47),Z3550,Z3550⟩⟩,⟨⟨Z738,Z4978,Z738,Z738⟩,⟨(R Z1736 u42 42),(R Z5859 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2741 117),(R Z7030 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3764,Z7660,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4117,(R (R Z7820 u40 40) u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5321 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z6316 u31 31),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u124 Z3083 124),Z7225,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u4 Z335 4),Z4402,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1179,(R Z5475 u91 91),Z1179,Z1179⟩,⟨Z2295,(R Z6654 u40 40),Z2295,Z2295⟩,⟨Z3355,(R Z7394 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z599,Z4690,Z599,Z599⟩,⟨Z1476,Z5681,Z1476,Z1476⟩,⟨Z2598,(R (R Z6898 u47 47) u74 74),Z2598,Z2598⟩,⟨Z3593,(R Z7516 u40 40),Z3593,Z3593⟩⟩,⟨⟨Z756,(R Z5032 u120 120),Z756,Z756⟩,⟨Z1805,Z5998,Z1805,Z1805⟩,⟨(R u53 Z2759 53),(R Z7070 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3826,(R Z7691 u40 40),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4230,(R (R Z7847 u47 47) u64 64),(R u68 Z167 68)⟩,⟨(R u117 Z1062 117),Z5355,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2128 121),(R Z6378 u40 40),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7247 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z384,Z4484,Z384,Z384⟩,⟨(R u57 Z1250 57),(R (R Z5505 u91 91) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2347,(R (R Z6742 u40 40) u74 74),Z2347,Z2347⟩,⟨Z3417,Z7423,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z635 78),(R Z4922 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1532 78),(R Z5730 u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2661,(R Z6958 u64 64),Z2661,Z2661⟩,⟨Z3642,(R Z7582 u40 40),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z845 65),Z5200,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),(R Z6078 u40 40),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2820 53),(R (R Z7112 u40 40) u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3868,(R (R Z7720 u40 40) u47 47),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R Z7762 u64 64),(R u65 Z22 65)⟩,⟨Z932,(R Z5247 u103 103),Z932,Z932⟩,⟨(R Z1947 u40 40),(R Z6149 u74 74),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u57 Z2927 57),(R (R Z7159 u40 40) u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4290,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1122 86),(R Z5404 u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2219,Z6526,Z2219,Z2219⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7287 u47 47),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z514,Z4590,Z514,Z514⟩,⟨Z1316,Z5557,Z1316,Z1316⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6823 u40 40),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3495,(R (R Z7455 u31 31) u40 40),Z3495,Z3495⟩⟩,⟨⟨Z706,(R (R Z4955 u91 91) u103 103),Z706,Z706⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5816,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u53 Z2725 53),(R (R Z7003 u31 31) u40 40),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3735,Z7641,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4090,(R (R Z7790 u31 31) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),Z5290,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1975,Z6266,Z1975,Z1975⟩,⟨(R u57 Z3010 57),(R Z7193 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z297,(R (R Z4354 u91 91) u120 120),Z297,Z297⟩,⟨Z1160,(R Z5448 u91 91),Z1160,Z1160⟩,⟨Z2239,(R (R Z6598 u31 31) u64 64),Z2239,Z2239⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7353 u31 31),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4634 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1406 32),Z5586,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6863 u40 40),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3570,(R Z7482 u64 64),Z3570,Z3570⟩⟩,⟨⟨Z743,(R Z4998 u120 120),Z743,Z743⟩,⟨(R u106 Z1746 106),(R Z5871 u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2745 117),(R Z7036 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3784,(R Z7667 u40 40),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4189,(R Z7824 u47 47),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),(R Z5326 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2097 57),(R Z6338 u47 47),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u124 Z3087 124),(R Z7229 u31 31),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4407 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1187 32),(R Z5480 u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2319 u47 47),(R Z6668 u40 40),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3373,Z7403,Z3373,Z3373⟩⟩,⟨⟨Z619,Z4708,Z619,Z619⟩,⟨Z1495,Z5686,Z1495,Z1495⟩,⟨Z2609,(R Z6911 u40 40),Z2609,Z2609⟩,⟨Z3601,(R (R Z7538 u31 31) u64 64),Z3601,Z3601⟩⟩,⟨⟨(R u48 Z765 48),Z5045,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R Z1816 u103 103),(R Z6018 u47 47),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7076 u40 40) u74 74),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3830,(R Z7700 u31 31),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4240 u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),Z5361,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2173 106),Z6422,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7255,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4505,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5524,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2356,Z6753,Z2356,Z2356⟩,⟨Z3424,(R Z7431 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z681 78),Z4928,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u86 Z1544 86),(R Z5745 u103 103),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2667,(R Z6970 u64 64),Z2667,Z2667⟩,⟨Z3672,(R Z7594 u47 47),Z3672,Z3672⟩⟩,⟨⟨Z864,Z5206,Z864,Z864⟩,⟨(R u68 Z1862 68),(R Z6097 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2845 117),(R (R Z7122 u40 40) u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3876,(R Z7729 u64 64),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R Z7739 u31 31),(R u1 Z9 1)⟩,⟨(R Z890 u22 22),(R Z5216 u91 91),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u53 Z1879 53),(R Z6110 u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2883 u40 40) u64 64),(R (R Z7134 u47 47) u74 74),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z4252,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1108 86),(R Z5371 u103 103),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z6446 u64 64),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R Z3179 u64 64),(R Z7263 u31 31),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4511,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1299,Z5531,Z1299,Z1299⟩,⟨Z2382,Z6786,Z2382,Z2382⟩,⟨Z3445,Z7437,Z3445,Z3445⟩⟩,⟨⟨(R u78 Z692 78),Z4938,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1595,Z5791,Z1595,Z1595⟩,⟨(R Z2692 u60 60),(R Z6981 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3683,(R Z7603 u31 31),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4066,(R (R Z7770 u31 31) u40 40),(R u65 Z27 65)⟩,⟨Z950,Z5257,Z950,Z950⟩,⟨Z1961,(R (R Z6168 u64 64) u74 74),Z1961,Z1961⟩,⟨(R u121 Z2938 121),(R (R Z7170 u47 47) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4300 u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u86 Z1127 86),(R Z5414 u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2224,(R Z6558 u47 47),Z2224,Z2224⟩,⟨Z3244,(R Z7304 u47 47),Z3244,Z3244⟩⟩,⟨⟨(R Z540 u91 91),Z4613,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5564,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u48 Z2467 48),(R Z6833 u40 40),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3536,Z7461,Z3536,Z3536⟩⟩,⟨⟨(R (R Z730 u31 31) u47 47),Z4967,(R (R Z730 u31 31) u47 47),(R (R Z730 u31 31) u47 47)⟩,⟨(R u1 Z1663 1),Z5830,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2732 53),(R Z7016 u40 40),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3756,(R Z7651 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4106 u120 120),(R Z7797 u40 40),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R Z5308 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6292 u64 64),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u57 Z3015 57),(R Z7199 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z321,Z4373,Z321,Z321⟩,⟨Z1165,(R (R Z5456 u91 91) u103 103),Z1165,Z1165⟩,⟨(R u48 Z2249 48),(R Z6618 u47 47),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3331,(R Z7368 u31 31),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z577 68),Z4644,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,(R Z5662 u103 103),Z1447,Z1447⟩,⟨Z2572,(R (R Z6873 u40 40) u64 64),Z2572,Z2572⟩,⟨Z3579,(R Z7488 u64 64),Z3579,Z3579⟩⟩,⟨⟨Z748,(R Z5006 u103 103),Z748,Z748⟩,⟨Z1765,Z5970,Z1765,Z1765⟩,⟨(R u117 Z2751 117),(R Z7048 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3794,(R Z7676 u40 40),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4208,(R Z7835 u40 40),(R u68 Z160 68)⟩,⟨(R u53 Z1039 53),Z5334,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6354,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u124 Z3098 124),(R Z7237 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4470 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u86 Z1209 86),(R Z5494 u91 91),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2325,(R Z6702 u47 47),Z2325,Z2325⟩,⟨Z3382,Z7412,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z627 78),(R Z4718 u120 120),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1500,Z5700,Z1500,Z1500⟩,⟨Z2634,Z6933,Z2634,Z2634⟩,⟨Z3617,(R Z7555 u40 40),Z3617,Z3617⟩⟩,⟨⟨(R u78 Z785 78),(R Z5053 u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1828 4),Z6042,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2807 53),(R Z7087 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3837,Z7705,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R Z7748 u40 40),(R u1 Z13 1)⟩,⟨(R u86 Z901 86),(R Z5224 u103 103),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u117 Z1907 117),(R Z6122 u74 74),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2916 57),(R (R Z7140 u31 31) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4266,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1115 86),Z5388,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2204,(R Z6470 u40 40),Z2204,Z2204⟩,⟨Z3183,(R Z7277 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z464 u42 42),(R Z4524 u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1304,(R (R Z5538 u103 103) u120 120),Z1304,Z1304⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6792 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3464,Z7442,Z3464,Z3464⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z4944,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5803 u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u124 Z2706 124),(R Z6989 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3718,(R (R Z7620 u40 40) u47 47),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4075,(R (R Z7781 u31 31) u64 64),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R (R Z5264 u103 103) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1965,Z6202,Z1965,Z1965⟩,⟨(R u121 Z2942 121),(R Z7182 u40 40),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4322 u91 91),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1132,(R Z5423 u91 91),Z1132,Z1132⟩,⟨Z2230,(R Z6570 u31 31),Z2230,Z2230⟩,⟨Z3256,Z7330,Z3256,Z3256⟩⟩,⟨⟨(R Z545 u91 91),Z4617,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1362 u31 31),Z5575,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R Z6842 u40 40),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64)⟩,⟨Z3542,Z7472,Z3542,Z3542⟩⟩,⟨⟨Z735,Z4974,Z735,Z735⟩,⟨(R u65 Z1700 65),(R Z5853 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2738 117),(R (R Z7024 u40 40) u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3761,(R (R Z7657 u31 31) u47 47),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4114,(R (R Z7807 u40 40) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5316 u91 91) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6306,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z3036 121),(R Z7218 u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z332 u103 103),Z4386,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1176,(R (R Z5462 u91 91) u103 103),Z1176,Z1176⟩,⟨(R u124 Z2278 124),(R Z6642 u47 47),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3351,(R (R Z7385 u40 40) u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z590 68),(R Z4678 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1471 u31 31),(R Z5676 u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2582,(R Z6883 u64 64),Z2582,Z2582⟩,⟨Z3586,(R Z7506 u40 40),Z3586,Z3586⟩⟩,⟨⟨Z752,(R Z5025 u120 120),Z752,Z752⟩,⟨Z1789,Z5986,Z1789,Z1789⟩,⟨(R u53 Z2755 53),(R Z7066 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3803,(R Z7684 u64 64),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4218,(R (R Z7839 u40 40) u64 64),(R u68 Z164 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5339,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u121 Z2123 121),Z6370,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7244,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u68 Z377 68),Z4479,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),(R (R Z5499 u91 91) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2344,(R Z6730 u64 64),Z2344,Z2344⟩,⟨Z3412,(R Z7420 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z632 78),Z4731,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1513 32),(R (R Z5721 u103 103) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2649,Z6944,Z2649,Z2649⟩,⟨Z3635,Z7568,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z814 1),Z5196,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),Z6070,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),(R Z7107 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3854,Z7714,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4056,(R (R Z7756 u40 40) u47 47),(R u1 Z18 1)⟩,⟨Z917,(R Z5231 u120 120),Z917,Z917⟩,⟨Z1924,(R Z6138 u74 74),Z1924,Z1924⟩,⟨(R u57 Z2921 57),(R (R Z7152 u40 40) u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4278,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1119 86),Z5395,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2215 u47 47),Z6494,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3209 u122 122),(R Z7281 u40 40),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z499,(R Z4546 u103 103),Z499,Z499⟩,⟨Z1311,Z5553,Z1311,Z1311⟩,⟨Z2440,Z6816,Z2440,Z2440⟩,⟨Z3489,(R Z7450 u47 47),Z3489,Z3489⟩⟩,⟨⟨(R u78 (R Z703 u74 74) 78),Z4950,(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨(R u32 Z1618 32),Z5810,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2722 53),(R Z6998 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3729,Z7633,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4080 u103 103),(R (R Z7785 u31 31) u40 40),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z5281 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1972,Z6226,Z1972,Z1972⟩,⟨(R u57 Z2951 57),Z7189,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4338 u91 91),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R Z1155 u31 31),(R Z5429 u91 91),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2236,(R Z6594 u31 31),Z2236,Z2236⟩,⟨Z3260,(R Z7342 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u4 Z554 4),Z4626,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z5580,Z1394,Z1394⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6854 u31 31),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3563,(R Z7477 u40 40),Z3563,Z3563⟩⟩,⟨⟨Z739,(R Z4991 u103 103),Z739,Z739⟩,⟨(R u106 Z1740 106),Z5862,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2742 117),(R Z7031 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3776,(R Z7661 u40 40),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4118,(R Z7821 u40 40),(R u4 Z145 4)⟩,⟨(R u68 Z1012 68),(R Z5322 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6318,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u124 Z3084 124),(R Z7226 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z339 4),Z4404,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1180,(R Z5476 u91 91),Z1180,Z1180⟩,⟨Z2302,(R (R Z6661 u40 40) u47 47),Z2302,Z2302⟩,⟨Z3357,(R (R Z7396 u47 47) u64 64),Z3357,Z3357⟩⟩,⟨⟨Z611,(R Z4696 u120 120),Z611,Z611⟩,⟨Z1479,Z5682,Z1479,Z1479⟩,⟨Z2602,(R (R Z6900 u64 64) u74 74),Z2602,Z2602⟩,⟨Z3594,Z7520,Z3594,Z3594⟩⟩,⟨⟨Z757,Z5034,Z757,Z757⟩,⟨(R Z1813 u103 103),Z6002,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2761 53),(R Z7071 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3827,Z7695,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4234,(R (R Z7850 u47 47) u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),Z5357,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u106 Z2163 106),Z6394,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7248 u31 31),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z387,Z4490,Z387,Z387⟩,⟨(R u121 Z1268 121),(R Z5508 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2348,(R Z6746 u74 74),Z2348,Z2348⟩,⟨Z3418,(R Z7425 u31 31),Z3418,Z3418⟩⟩,⟨⟨Z641,Z4923,Z641,Z641⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z5739 u103 103) u120 120),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2663,Z6964,Z2663,Z2663⟩,⟨Z3647,Z7586,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z851 65),Z5202,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),Z6086,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2821 53),(R Z7114 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3873,(R Z7721 u40 40),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4061 u91 91),(R Z7763 u47 47),(R u65 Z23 65)⟩,⟨Z935,Z5249,Z935,Z935⟩,⟨(R Z1948 u40 40),(R (R Z6158 u47 47) u74 74),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z2928 57),(R (R (R Z7160 u40 40) u47 47) u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4291,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1123 86),Z5406,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2220,Z6528,Z2220,Z2220⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7289 u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z515,Z4592,Z515,Z515⟩,⟨Z1319,Z5558,Z1319,Z1319⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6828 u64 64),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3498,(R Z7456 u31 31),Z3498,Z3498⟩⟩,⟨⟨Z707,(R Z4958 u91 91),Z707,Z707⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5824 u120 120),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u53 Z2726 53),(R Z7007 u31 31),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3737,(R Z7642 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4092,(R (R Z7791 u31 31) u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),Z5291,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1976,(R Z6270 u40 40),Z1976,Z1976⟩,⟨(R u57 Z3011 57),Z7194,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z301,(R (R Z4356 u91 91) u120 120),Z301,Z301⟩,⟨Z1161,(R (R Z5450 u91 91) u120 120),Z1161,Z1161⟩,⟨Z2240,(R (R Z6600 u31 31) u64 64),Z2240,Z2240⟩,⟨Z3317,(R Z7356 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z561 4),(R Z4636 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1418 u60 60),(R Z5654 u103 103),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6869 u40 40),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3574,(R Z7483 u47 47),Z3574,Z3574⟩⟩,⟨⟨Z744,Z5000,Z744,Z744⟩,⟨(R u106 Z1749 106),Z5954,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2747 117),(R Z7038 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3786,Z7671,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4190,(R Z7826 u64 64),(R u4 Z156 4)⟩,⟨Z1018,Z5328,Z1018,Z1018⟩,⟨(R u57 Z2099 57),Z6342,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u124 Z3088 124),Z7230,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4408 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1191 32),(R Z5482 u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2320,(R (R Z6669 u40 40) u64 64),Z2320,Z2320⟩,⟨Z3375,Z7404,Z3375,Z3375⟩⟩,⟨⟨(R Z620 u14 14),(R Z4713 u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1496,(R Z5694 u120 120),Z1496,Z1496⟩,⟨(R Z2610 u122 122),(R Z6914 u47 47),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3613,(R Z7540 u40 40),Z3613,Z3613⟩⟩,⟨⟨(R u32 Z766 32),Z5046,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R Z1817 u103 103),Z6022,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2787 117),(R Z7077 u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3831,(R Z7701 u31 31),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4245,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1103 86),Z5362,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6425 u40 40),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7256 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4506,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z5526,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2362 48),(R Z6758 u40 40),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3425,Z7432,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z682 78),Z4929,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u78 Z1545 78),(R (R Z5748 u103 103) u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2670,Z6971,Z2670,Z2670⟩,⟨Z3675,Z7595,Z3675,Z3675⟩⟩,⟨⟨(R Z885 u22 22),(R Z5208 u91 91),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1863 68),(R Z6098 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2847 117),(R Z7123 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3877,(R Z7730 u47 47),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3882,(R (R Z7740 u31 31) u64 64),(R u1 Z10 1)⟩,⟨(R u86 Z891 86),(R (R Z5218 u91 91) u120 120),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u53 Z1885 53),(R Z6112 u74 74),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7135 u74 74),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4256 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1110 86),(R Z5372 u103 103),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2189,Z6450,Z2189,Z2189⟩,⟨(R Z3180 u64 64),(R (R Z7264 u31 31) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4518 u103 103),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1300,(R Z5533 u103 103),Z1300,Z1300⟩,⟨(R u78 Z2383 78),(R Z6787 u40 40),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3446,(R Z7438 u40 40),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z693 78),Z4940,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1599,(R Z5792 u120 120),Z1599,Z1599⟩,⟨(R u124 Z2694 124),Z6982,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3684,(R (R Z7604 u31 31) u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4067,(R (R Z7776 u31 31) u40 40),(R u65 Z28 65)⟩,⟨Z956,(R Z5259 u103 103),Z956,Z956⟩,⟨Z1962,Z6174,Z1962,Z1962⟩,⟨(R u121 Z2939 121),(R (R (R Z7171 u47 47) u64 64) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4306,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1128 86),Z5417,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2225,Z6562,Z2225,Z2225⟩,⟨Z3245,(R Z7306 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z541,Z4614,Z541,Z541⟩,⟨(R (R Z1339 u74 74) u122 122),Z5565,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),(R Z6836 u47 47),(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64)⟩,⟨Z3538,(R Z7462 u40 40),Z3538,Z3538⟩⟩,⟨⟨Z732,(R Z4968 u103 103),Z732,Z732⟩,⟨(R u65 Z1689 65),(R Z5833 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2735 53),(R Z7021 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3758,(R Z7652 u31 31),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4107 u120 120),(R Z7803 u40 40),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),Z5312,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6294,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7200,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z328,Z4375,Z328,Z328⟩,⟨Z1169,(R (R Z5458 u91 91) u103 103),Z1169,Z1169⟩,⟨(R (R Z2266 u42 42) u60 60),Z6622,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3337,(R (R Z7369 u31 31) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z580 68),Z4646,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1455,Z5672,Z1455,Z1455⟩,⟨Z2575,(R Z6880 u64 64),Z2575,Z2575⟩,⟨Z3581,(R Z7495 u40 40),Z3581,Z3581⟩⟩,⟨⟨Z749,(R (R Z5008 u103 103) u120 120),Z749,Z749⟩,⟨Z1770,Z5974,Z1770,Z1770⟩,⟨(R u117 Z2752 117),(R (R Z7050 u47 47) u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3797,(R (R Z7677 u40 40) u64 64),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4210 u103 103),(R (R Z7836 u40 40) u64 64),(R u68 Z161 68)⟩,⟨(R u53 Z1041 53),Z5335,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6358,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7239 u31 31),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4472 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u86 Z1211 86),(R (R Z5495 u91 91) u120 120),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2334,(R (R Z6706 u47 47) u64 64),Z2334,Z2334⟩,⟨Z3384,Z7415,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z628 78),(R Z4720 u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1501 32),(R Z5703 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2635,Z6935,Z2635,Z2635⟩,⟨Z3619,(R (R Z7556 u40 40) u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u78 Z786 78),Z5056,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1833 4),Z6046,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2808 53),(R (R Z7089 u40 40) u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3839,(R Z7706 u40 40),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R Z7753 u64 64),(R u1 Z14 1)⟩,⟨(R u86 Z903 86),Z5226,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u117 Z1914 117),(R Z6126 u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2917 57),(R (R Z7143 u31 31) u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4268,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1116 86),Z5389,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2209,Z6478,Z2209,Z2209⟩,⟨(R Z3205 u122 122),(R Z7278 u40 40),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4536 u103 103),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1305,(R Z5540 u103 103),Z1305,Z1305⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6798,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3465,(R Z7443 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z4946,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R Z1603 u96 96),Z5805,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u124 Z2707 124),Z6990,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3719,(R Z7621 u40 40),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4076,(R (R Z7782 u31 31) u40 40),(R u65 Z32 65)⟩,⟨(R Z968 u91 91),(R Z5266 u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1966,Z6206,Z1966,Z1966⟩,⟨(R u121 Z2943 121),Z7186,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z4328 u91 91) u103 103),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1135,(R Z5425 u91 91),Z1135,Z1135⟩,⟨Z2233,(R (R Z6577 u31 31) u40 40),Z2233,Z2233⟩,⟨Z3257,(R Z7334 u31 31),Z3257,Z3257⟩⟩,⟨⟨Z546,Z4618,Z546,Z546⟩,⟨(R Z1363 u31 31),Z5576,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),Z6846,(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64)⟩,⟨Z3543,(R Z7473 u64 64),Z3543,Z3543⟩⟩,⟨⟨Z736,(R Z4975 u120 120),Z736,Z736⟩,⟨Z1712,Z5855,Z1712,Z1712⟩,⟨(R u117 Z2739 117),(R Z7025 u40 40),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3762,(R Z7658 u31 31),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4115,(R Z7818 u40 40),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5318 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6310,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z3037 121),Z7220,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z333 u103 103),Z4390,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1177,(R (R Z5463 u91 91) u103 103),Z1177,Z1177⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6646,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3352,(R Z7386 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z592 68),Z4686,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1472,Z5678,Z1472,Z1472⟩,⟨Z2583,(R Z6886 u74 74),Z2583,Z2583⟩,⟨Z3589,Z7510,Z3589,Z3589⟩⟩,⟨⟨Z754,Z5027,Z754,Z754⟩,⟨Z1794,Z5990,Z1794,Z1794⟩,⟨(R u53 Z2756 53),(R Z7068 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3806,(R (R Z7686 u47 47) u64 64),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4219,(R (R (R Z7841 u40 40) u47 47) u64 64),(R u68 Z165 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5352 u103 103),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u121 Z2125 121),Z6374,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z7245 u47 47),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u68 Z378 68),Z4480,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),(R Z5501 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2345,(R Z6733 u74 74),Z2345,Z2345⟩,⟨Z3413,Z7421,Z3413,Z3413⟩⟩,⟨⟨(R u78 Z633 78),Z4732,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5723 u103 103),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2659,(R Z6945 u64 64),Z2659,Z2659⟩,⟨Z3637,(R Z7572 u40 40),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z840 65),(R Z5197 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),Z6074,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2818 53),(R (R Z7109 u31 31) u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3861,(R Z7718 u40 40),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4057,(R Z7757 u40 40),(R u65 Z20 65)⟩,⟨Z922,Z5233,Z922,Z922⟩,⟨Z1942,(R Z6142 u74 74),Z1942,Z1942⟩,⟨(R u57 Z2922 57),(R Z7153 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4282,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1120 86),Z5396,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2216,Z6502,Z2216,Z2216⟩,⟨Z3211,(R (R Z7282 u40 40) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z509,(R Z4548 u103 103),Z509,Z509⟩,⟨Z1313,Z5554,Z1313,Z1313⟩,⟨Z2443,Z6818,Z2443,Z2443⟩,⟨Z3491,Z7451,Z3491,Z3491⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z4951,(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R u32 Z1620 32),(R Z5812 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2723 53),Z6999,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3732,(R Z7634 u31 31),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4086,(R (R (R Z7786 u31 31) u40 40) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),Z5283,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1973,(R Z6230 u64 64),Z1973,Z1973⟩,⟨(R u57 Z2953 57),Z7190,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z281,(R Z4346 u91 91),Z281,Z281⟩,⟨Z1157,(R (R Z5443 u91 91) u103 103),Z1157,Z1157⟩,⟨Z2237,(R Z6596 u31 31),Z2237,Z2237⟩,⟨Z3263,(R Z7347 u40 40),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z555 4),Z4628,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1395 32),(R Z5582 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6855 u31 31) u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3566,(R (R Z7478 u40 40) u64 64),Z3566,Z3566⟩⟩,⟨⟨Z740,Z4993,Z740,Z740⟩,⟨(R u106 Z1743 106),(R Z5864 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2743 117),(R Z7033 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3778,Z7665,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4119,(R (R Z7822 u40 40) u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),(R (R Z5323 u91 91) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2083,(R Z6326 u40 40),Z2083,Z2083⟩,⟨(R u124 Z3085 124),Z7227,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4405 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1181,(R (R Z5477 u91 91) u120 120),Z1181,Z1181⟩,⟨(R Z2316 u47 47),(R (R Z6662 u40 40) u47 47),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3359,(R Z7397 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z615,Z4702,Z615,Z615⟩,⟨Z1485,(R Z5683 u120 120),Z1485,Z1485⟩,⟨(R Z2607 u122 122),Z6902,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3595,(R Z7525 u40 40),Z3595,Z3595⟩⟩,⟨⟨Z758,Z5035,Z758,Z758⟩,⟨(R Z1814 u103 103),(R Z6006 u40 40),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2784 117),(R Z7074 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3828,(R Z7696 u64 64),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4236,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),Z5358,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2164 106),Z6402,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7251 u40 40),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4498 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R Z5521 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2350 48),Z6749,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3420,Z7426,Z3420,Z3420⟩⟩,⟨⟨Z651,Z4925,Z651,Z651⟩,⟨(R u78 Z1536 78),(R Z5741 u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2665,(R Z6965 u40 40),Z2665,Z2665⟩,⟨Z3651,(R Z7588 u31 31),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z854 65),Z5203,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1859 68),(R Z6090 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2822 53),(R Z7116 u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3874,(R (R Z7722 u40 40) u64 64),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4062 u91 91),(R Z7765 u64 64),(R u65 Z24 65)⟩,⟨Z938,Z5250,Z938,Z938⟩,⟨Z1951,(R Z6162 u74 74),Z1951,Z1951⟩,⟨(R u57 Z2929 57),(R (R Z7161 u40 40) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z225,Z4292,Z225,Z225⟩,⟨(R u86 Z1124 86),Z5407,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2221,(R Z6530 u64 64),Z2221,Z2221⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z7291 u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z517,Z4598,Z517,Z517⟩,⟨Z1325,Z5560,Z1325,Z1325⟩,⟨(R Z2450 u112 112),Z6829,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3501,(R Z7457 u31 31),Z3501,Z3501⟩⟩,⟨⟨Z710,(R Z4960 u91 91),Z710,Z710⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5826,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u53 Z2728 53),(R (R Z7008 u31 31) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3738,(R Z7643 u31 31),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4098,(R (R Z7793 u31 31) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),Z5301,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1998 u40 40) u47 47),Z6286,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u57 Z3012 57),Z7195,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z302,(R Z4362 u91 91),Z302,Z302⟩,⟨Z1162,(R Z5452 u91 91),Z1162,Z1162⟩,⟨Z2241,Z6602,Z2241,Z2241⟩,⟨Z3321,(R Z7361 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z563 4),Z4641,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1435 124),(R Z5655 u103 103),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6870 u40 40),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3575,(R Z7485 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z745,Z5001,Z745,Z745⟩,⟨(R u106 Z1752 106),(R Z5958 u74 74),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2748 117),(R Z7041 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3787,(R Z7672 u64 64),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4196 u91 91),(R Z7829 u64 64),(R u4 Z157 4)⟩,⟨Z1023,(R Z5329 u103 103),Z1023,Z1023⟩,⟨(R u57 Z2100 57),(R Z6346 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 Z3095 124),(R Z7232 u40 40),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4414,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1200 32),(R (R Z5484 u91 91) u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2321 u47 47),(R (R Z6670 u40 40) u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3376,(R Z7405 u40 40),Z3376,Z3376⟩⟩,⟨⟨(R Z621 u14 14),(R Z4714 u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1497,Z5696,Z1497,Z1497⟩,⟨(R Z2611 u122 122),Z6915,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3614,(R Z7546 u40 40),Z3614,Z3614⟩⟩,⟨⟨(R u48 (R u32 Z768 32) 48),(R Z5047 u120 120),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1818,(R Z6026 u64 64),Z1818,Z1818⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7079 u47 47) u74 74),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3832,(R (R Z7702 u31 31) u47 47),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4246,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1104 86),(R Z5365 u103 103),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R Z6426 u40 40),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7259 u31 31) u40 40),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4508,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u91 91),Z5527,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2379 106),Z6762,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3427,(R Z7433 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z686 78),(R Z4933 u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R Z5749 u103 103) u120 120),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2672,(R Z6973 u31 31),Z2672,Z2672⟩,⟨Z3677,(R Z7596 u64 64),Z3677,Z3677⟩⟩,⟨⟨(R Z887 u22 22),(R Z5210 u91 91),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1864 68),(R Z6099 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7126 u74 74),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨Z3878,(R (R Z7731 u47 47) u64 64),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R Z7742 u40 40),(R u1 Z11 1)⟩,⟨(R u86 Z895 86),(R Z5220 u91 91),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u117 Z1903 117),(R Z6114 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2885 u40 40) u64 64),(R (R Z7136 u64 64) u74 74),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z4258,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1113 86),Z5382,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2193,Z6454,Z2193,Z2193⟩,⟨(R Z3181 u64 64),(R Z7266 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4520 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1301,(R Z5534 u103 103),Z1301,Z1301⟩,⟨(R u78 Z2384 78),(R Z6790 u47 47),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3460,Z7439,Z3460,Z3460⟩⟩,⟨⟨(R u78 Z694 78),(R Z4941 u103 103),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5794,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u124 Z2700 124),Z6984,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3686,(R Z7606 u40 40),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4068,(R Z7777 u31 31),(R u65 Z29 65)⟩,⟨(R Z964 u91 91),(R Z5260 u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1963,Z6182,Z1963,Z1963⟩,⟨(R u121 Z2940 121),(R (R Z7172 u64 64) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z256 78),Z4308,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1129,(R Z5419 u91 91),Z1129,Z1129⟩,⟨Z2226,(R Z6566 u64 64),Z2226,Z2226⟩,⟨Z3246,(R Z7314 u40 40),Z3246,Z3246⟩⟩,⟨⟨(R Z543 u91 91),Z4615,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1340 u74 74) u122 122),Z5572,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6837,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3539,Z7466,Z3539,Z3539⟩⟩,⟨⟨Z733,Z4970,Z733,Z733⟩,⟨(R u65 Z1692 65),(R Z5834 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2736 53),(R Z7022 u40 40),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3759,(R Z7653 u31 31),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4108 u120 120),(R (R Z7805 u40 40) u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R Z5313 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2003 u47 47),Z6298,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7201 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4378 u103 103),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1172,(R (R Z5459 u91 91) u103 103),Z1172,Z1172⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6626 u64 64),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3339,(R Z7377 u40 40),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z581 68),Z4648,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1469 u31 31),Z5674,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2576,(R Z6881 u47 47),Z2576,Z2576⟩,⟨Z3582,(R Z7500 u64 64),Z3582,Z3582⟩⟩,⟨⟨Z750,(R Z5010 u103 103),Z750,Z750⟩,⟨Z1777,Z5978,Z1777,Z1777⟩,⟨Z2753,(R Z7051 u74 74),Z2753,Z2753⟩,⟨Z3799,(R Z7681 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4212 u103 103),(R (R Z7837 u40 40) u47 47),(R u68 Z162 68)⟩,⟨(R u53 Z1043 53),(R Z5336 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6362,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7240,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u68 Z372 68),Z4477,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5497 u91 91),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2336,(R Z6710 u64 64),Z2336,Z2336⟩,⟨Z3385,Z7416,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z629 78),Z4729,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1504 32),(R Z5704 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2639,(R Z6940 u40 40),Z2639,Z2639⟩,⟨Z3620,(R Z7566 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5193 u91 91),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1834 4),Z6050,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2809 53),(R (R Z7101 u40 40) u74 74),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3840,Z7710,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3898,(R Z7754 u40 40),(R u1 Z15 1)⟩,⟨(R u86 Z908 86),Z5227,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u117 Z1917 117),(R Z6130 u74 74),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2918 57),(R (R (R Z7144 u31 31) u64 64) u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4270 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1117 86),Z5391,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z2210 u47 47),Z6486,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3206 u122 122),(R Z7279 u40 40),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4538 u103 103) u120 120),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1309,(R Z5541 u103 103),Z1309,Z1309⟩,⟨(R u78 Z2394 78),(R Z6800 u40 40),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3467,(R Z7444 u31 31),Z3467,Z3467⟩⟩,⟨⟨(R u78 (R Z701 u74 74) 78),Z4947,(R u78 (R Z701 u74 74) 78),(R u78 (R Z701 u74 74) 78)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5806,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2715 u120 120),(R Z6991 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3721,(R (R Z7622 u40 40) u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4077 u103 103),(R (R Z7783 u31 31) u40 40),(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R Z5267 u103 103),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1969,(R Z6210 u40 40),Z1969,Z1969⟩,⟨(R u121 Z2944 121),(R Z7187 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4334 u91 91),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R Z1151 u31 31),(R Z5426 u91 91),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2234,(R (R Z6578 u31 31) u40 40),Z2234,Z2234⟩,⟨Z3258,(R Z7337 u40 40),Z3258,Z3258⟩⟩,⟨⟨(R u4 Z548 4),Z4619,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1364 u31 31),(R Z5577 u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6847 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3548,(R Z7474 u40 40),Z3548,Z3548⟩⟩,⟨⟨Z737,Z4977,Z737,Z737⟩,⟨(R Z1734 u42 42),(R Z5858 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2740 117),(R (R Z7026 u40 40) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3763,(R (R Z7659 u31 31) u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4116,(R Z7819 u40 40),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5319 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z6314 u31 31),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z3039 121),(R Z7224 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z334,Z4398,Z334,Z334⟩,⟨Z1178,(R Z5473 u91 91),Z1178,Z1178⟩,⟨(R u124 (R u106 Z2284 106) 124),(R Z6650 u64 64),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3353,(R (R Z7387 u40 40) u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z595 u74 74),Z4688,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R Z1473 u31 31),Z5679,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2585,(R (R Z6895 u40 40) u74 74),Z2585,Z2585⟩,⟨Z3591,(R Z7511 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z755,Z5028,Z755,Z755⟩,⟨Z1799,(R Z5994 u31 31),Z1799,Z1799⟩,⟨(R u53 Z2758 53),(R Z7069 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3823,(R Z7688 u31 31),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4220,(R (R Z7842 u40 40) u64 64),(R u68 Z166 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5354,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u121 Z2126 121),(R Z6377 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7246,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4482,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),(R (R Z5504 u91 91) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,(R Z6736 u74 74),Z2346,Z2346⟩,⟨Z3415,(R Z7422 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z634 78),Z4921,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u86 Z1531 86),(R (R Z5728 u103 103) u120 120),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2660,(R Z6953 u40 40),Z2660,Z2660⟩,⟨Z3641,Z7576,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z843 65),Z5199,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),(R Z6077 u40 40),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),(R Z7110 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3866,(R Z7719 u40 40),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R (R Z7758 u40 40) u64 64),(R u65 Z21 65)⟩,⟨Z928,Z5234,Z928,Z928⟩,⟨(R Z1945 u40 40),(R (R Z6146 u40 40) u74 74),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2926 57),(R (R Z7158 u40 40) u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4289,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1121 86),Z5403,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2217,(R Z6510 u40 40),Z2217,Z2217⟩,⟨(R (R Z3232 u47 47) u64 64),Z7285,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z512,(R Z4552 u103 103),Z512,Z512⟩,⟨Z1315,(R Z5555 u120 120),Z1315,Z1315⟩,⟨Z2446,(R Z6820 u31 31),Z2446,Z2446⟩,⟨Z3493,(R Z7452 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z705,(R Z4952 u91 91),Z705,Z705⟩,⟨(R u32 Z1623 32),(R Z5813 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2724 53),(R Z7000 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3733,(R Z7637 u40 40),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4088,(R (R Z7788 u31 31) u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R Z5288 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1974,Z6262,Z1974,Z1974⟩,⟨(R u57 Z2955 57),Z7191,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z290,(R Z4352 u91 91),Z290,Z290⟩,⟨Z1158,(R Z5445 u91 91),Z1158,Z1158⟩,⟨Z2238,(R (R Z6597 u31 31) u64 64),Z2238,Z2238⟩,⟨(R u124 Z3291 124),Z7351,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4632,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1399 32),(R Z5583 u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6857 u40 40),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3568,Z7481,Z3568,Z3568⟩⟩,⟨⟨Z741,Z4994,Z741,Z741⟩,⟨Z1744,Z5868,Z1744,Z1744⟩,⟨(R u117 Z2744 117),(R (R Z7035 u47 47) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3780,(R Z7666 u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4120,Z7823,(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),(R Z5325 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2095 57),(R Z6328 u40 40),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3086 124),Z7228,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4406 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1182,(R Z5479 u91 91),Z1182,Z1182⟩,⟨(R Z2318 u47 47),(R Z6666 u40 40),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3372,Z7398,Z3372,Z3372⟩⟩,⟨⟨Z618,Z4704,Z618,Z618⟩,⟨Z1487,Z5685,Z1487,Z1487⟩,⟨(R Z2608 u122 122),(R Z6908 u31 31),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3596,(R (R Z7533 u31 31) u40 40),Z3596,Z3596⟩⟩,⟨⟨(R u32 Z764 32),(R Z5043 u120 120),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1815,Z6010,Z1815,Z1815⟩,⟨(R u117 Z2785 117),(R Z7075 u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3829,(R (R Z7699 u31 31) u40 40),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4238 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),(R Z5359 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2167 106),Z6418,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7254 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4500 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5523,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2351 48),Z6752,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3422,(R Z7428 u40 40),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z680 78),(R Z4926 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R Z5743 u103 103) u120 120),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2666,(R Z6968 u47 47),Z2666,Z2666⟩,⟨Z3671,(R Z7591 u40 40),Z3671,Z3671⟩⟩,⟨⟨Z859,(R Z5204 u120 120),Z859,Z859⟩,⟨(R u68 Z1860 68),Z6094,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2843 117),(R (R Z7117 u64 64) u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3875,Z7728,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4064 u91 91),(R (R Z7767 u47 47) u64 64),(R u65 Z25 65)⟩,⟨Z940,(R Z5254 u120 120),Z940,Z940⟩,⟨Z1954,(R Z6164 u74 74),Z1954,Z1954⟩,⟨(R u121 Z2936 121),(R (R (R Z7162 u40 40) u64 64) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z228,Z4296,Z228,Z228⟩,⟨(R u86 Z1125 86),Z5410,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2222,Z6538,Z2222,Z2222⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7292 u64 64),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨Z526,(R Z4606 u120 120),Z526,Z526⟩,⟨(R Z1336 u122 122),Z5561,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2451 u103 103) u112 112),Z6831,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3503,(R (R Z7458 u31 31) u47 47),Z3503,Z3503⟩⟩,⟨⟨Z716,(R (R Z4962 u91 91) u120 120),Z716,Z716⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5827,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u53 Z2729 53),(R Z7010 u40 40),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3739,(R Z7646 u40 40),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4104,(R (R (R Z7795 u31 31) u47 47) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R Z5303 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1999 u40 40) u47 47),Z6288,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u57 Z3013 57),(R Z7196 u40 40),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z303,(R Z4366 u91 91),Z303,Z303⟩,⟨Z1163,(R Z5453 u91 91),Z1163,Z1163⟩,⟨Z2242,(R Z6606 u40 40),Z2242,Z2242⟩,⟨Z3323,(R (R Z7364 u31 31) u40 40),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z564 4),Z4642,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 Z1436 124),(R (R Z5659 u103 103) u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2560,(R (R Z6871 u40 40) u47 47),Z2560,Z2560⟩,⟨Z3577,(R Z7486 u47 47),Z3577,Z3577⟩⟩,⟨⟨Z746,(R Z5003 u103 103),Z746,Z746⟩,⟨(R u106 Z1755 106),Z5962,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2749 117),(R Z7042 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3789,(R Z7674 u40 40),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4200,(R (R Z7831 u47 47) u64 64),(R u4 Z158 4)⟩,⟨(R u53 Z1036 53),Z5331,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u57 Z2102 57),(R Z6348 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 Z3096 124),(R Z7235 u47 47),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z365 68),Z4416,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1202 32),(R Z5486 u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2322,(R (R Z6672 u40 40) u64 64),Z2322,Z2322⟩,⟨Z3378,Z7409,Z3378,Z3378⟩⟩,⟨⟨(R Z624 u14 14),(R Z4715 u120 120),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1498,Z5697,Z1498,Z1498⟩,⟨Z2613,(R Z6916 u64 64),Z2613,Z2613⟩,⟨Z3615,(R Z7552 u40 40),Z3615,Z3615⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z5049,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u4 Z1822 4),(R Z6028 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7080 u74 74),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3833,(R Z7703 u31 31),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4248,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1105 86),(R Z5367 u103 103),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z6438 u47 47),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨Z3158,(R Z7261 u31 31),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z428 65),Z4509,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z5528 u120 120),Z1288,Z1288⟩,⟨(R u106 Z2380 106),Z6782,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3430,(R Z7435 u31 31),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z687 78),Z4935,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1593,(R Z5752 u103 103),Z1593,Z1593⟩,⟨Z2678,(R Z6976 u40 40),Z2678,Z2678⟩,⟨Z3680,(R (R Z7599 u31 31) u40 40),Z3680,Z3680⟩⟩,⟨⟨Z888,(R (R Z5211 u91 91) u103 103),Z888,Z888⟩,⟨Z1871,(R Z6100 u64 64),Z1871,Z1871⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z7127 u64 64) u74 74),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,⟨Z3879,(R (R Z7735 u31 31) u40 40),Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34315 ok34315)
