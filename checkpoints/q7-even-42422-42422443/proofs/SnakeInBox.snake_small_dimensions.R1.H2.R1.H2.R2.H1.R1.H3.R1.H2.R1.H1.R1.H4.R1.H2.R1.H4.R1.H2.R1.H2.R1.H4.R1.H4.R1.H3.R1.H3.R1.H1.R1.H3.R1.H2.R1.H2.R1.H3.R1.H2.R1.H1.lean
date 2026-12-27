import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s38427 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 2089213) (lf 155659) (lf 155659)) (node (lf 11879653541) (lf 112159112200268) (lf 11879653541) (lf 11879653541)) (node (lf 127007486173379) (lf 9298276001523035996206) (lf 127007486173379) (lf 127007486173379)) (node (lf 122610177982670) (lf 1022418282294476848) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 2885787659) (lf 3440955) (lf 2885787659) (lf 2885787659)) (node (lf 105015240155279) (lf 1135043454599921784) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724033677) (lf 9372080998813587701818) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899561) (lf 720660612304289806) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161240211) (lf 3342697) (lf 14161240211) (lf 14161240211)) (node (lf 12416606359) (lf 119860592590926) (lf 12416606359) (lf 12416606359)) (node (lf 14698569875) (lf 1026940568519524436) (lf 14698569875) (lf 14698569875)) (node (lf 1958097) (lf 8117414151631694954518) (lf 1958097) (lf 1958097))) (node (node (lf 1288081174635397134) (lf 16643981319) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 139100906021037) (lf 1116987273641623596) (lf 139100906021037) (lf 139100906021037)) (node (lf 52233044189211) (lf 1022408384407977998) (lf 52233044189211) (lf 52233044189211)) (node (lf 17114800375) (lf 1044949473497514064) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1597579) (lf 3326217) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 1035941172919189582) (lf 12550791339) (lf 12550791339)) (node (lf 7047094345) (lf 8412679166894570913844) (lf 7047094345) (lf 7047094345)) (node (lf 811075) (lf 855787289937690684) (lf 811075) (lf 811075))) (node (node (lf 95117487743115) (lf 3342663) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288719405) (lf 98967723868206) (lf 3288719405) (lf 3288719405)) (node (lf 61029271347279) (lf 963882476886474828) (lf 61029271347279) (lf 61029271347279)) (node (lf 1941731) (lf 7010609502809062080526) (lf 1941731) (lf 1941731))) (node (node (lf 5838659603) (lf 3449251) (lf 5838659603) (lf 5838659603)) (node (lf 1515577) (lf 14362083414) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 9150566962934502342742) (lf 48934106488855) (lf 48934106488855)) (node (lf 958515) (lf 8560262112390119358490) (lf 958515) (lf 958515))) (node (node (lf 12013887651) (lf 94566926254124) (lf 12013887651) (lf 12013887651)) (node (lf 69823216705583) (lf 1135001672419639340) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956933029675210) (lf 1130524462681915412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872496542763149099064) (lf 8117540260117842952228) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 319495) (lf 3424547) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 1035945570965700694) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107553867) (lf 927843783457488954) (lf 6107553867) (lf 6107553867)) (node (lf 134705543946405) (lf 1130524466037358662) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 927837190414786694) (lf 3490133) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550840499) (lf 12080283700) (lf 12550840499) (lf 12550840499)) (node (lf 122609439694991) (lf 963883575726997582) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389501005) (lf 990879888884596756) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563877015) (lf 3473791) (lf 14563877015) (lf 14563877015)) (node (lf 32439015923739) (lf 17046683744) (lf 32439015923739) (lf 32439015923739)) (node (lf 118211661586583) (lf 1117012562409160794) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 999895885037682736) (lf 2056419) (lf 2056419))) (node (node (lf 6641602578041397330052) (lf 95666572099630) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175925887434800) (lf 9371783754641110941742) (lf 175925887434800) (lf 175925887434800)) (node (lf 139103053766861) (lf 124806919094328) (lf 139103053766861) (lf 139103053766861)) (node (lf 2072827) (lf 7969876246530466807864) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384583) (lf 3506477) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486540) (lf 136348502524000) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140421) (lf 9150548933142830039098) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870067985174806694) (lf 720660612170072076) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879587985) (lf 3440993) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593222676) (lf 126456320278586) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396644407632368042000) (lf 1035941170838765646) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7449927727) (lf 855771900197453846) (lf 7449927727) (lf 7449927727))) (node (node (lf 119859250946194) (lf 1089620) (lf 119859250946194) (lf 119859250946194)) (node (lf 9224227824150619963546) (lf 837764094328520748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287332425) (lf 1144050653250650208) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852564533) (lf 891817190561988670) (lf 7852564533) (lf 7852564533))) (node (node (lf 8486285992611741450374) (lf 1135006071070359604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115943860034904068) (lf 963865984212058158) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8523620447) (lf 1022408385884373028) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 8117540277710028996676) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 548899) (lf 3162371) (lf 548899) (lf 548899)) (node (lf 15637815465) (lf 1117004866700378188) (lf 15637815465) (lf 15637815465)) (node (lf 8486466154191170060422) (lf 9297996781644673400884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1144036915530088654) (lf 1022431476434206768) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 13624254603) (lf 3350935) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904783) (lf 98967589650476) (lf 105015105904783) (lf 105015105904783)) (node (lf 130305886822541) (lf 8486430127586663841868) (lf 130305886822541) (lf 130305886822541)) (node (lf 909421) (lf 828750301896310798) (lf 909421) (lf 909421))) (node (node (lf 46732801155093) (lf 3506539) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416508055) (lf 136353267253326) (lf 12416508055) (lf 12416508055)) (node (lf 46734814781461) (lf 1144034160575987796) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906709713) (lf 792721505682587674) (lf 15906709713) (lf 15906709713))) (node (node (lf 1319056) (lf 16912539772) (lf 1319056) (lf 1319056)) (node (lf 138551150198964) (lf 963864884700430380) (lf 138551150198964) (lf 138551150198964)) (node (lf 104576584816600607743361050) (lf 1044959917650018318) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783975) (lf 999920074293493852) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 1144027563976278094) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270279) (lf 1144013269855109172) (lf 14564270279) (lf 14564270279)) (node (lf 1859779) (lf 1022438074309378108) (lf 1859779) (lf 1859779))) (node (node (lf 918813498284261508) (lf 3359055) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288702993) (lf 11677630510) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929432590) (lf 8486484170782192386124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056431) (lf 8560145012202737745934) (lf 2056431) (lf 2056431))) (node (node (lf 14429642899) (lf 3219847) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 138552827412566) (lf 8120639513) (lf 8120639513)) (node (lf 103367511405016791359471638) (lf 1035945568885276758) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 811091) (lf 855774099891798052) (lf 811091) (lf 811091))) (node (node (lf 55528894341157) (lf 1135001673023848492) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 9298194935630231552044) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 1022420479572934678) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712114409) (lf 7231970450385677025328) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1368199) (lf 3260709) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 1026940570734198874) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698520779) (lf 9150512904345811009594) (lf 14698520779) (lf 14698520779)) (node (lf 9003074083391570215076) (lf 1130524466708447312) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288473615) (lf 3490135) (lf 3288473615) (lf 3288473615)) (node (lf 1466531) (lf 125356405981236) (lf 1466531) (lf 1466531)) (node (lf 8191291231262545068174) (lf 1135020364117213262) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2072813) (lf 7231952420594004721684) (lf 2072813) (lf 2072813))) (node (node (lf 12416458905) (lf 11543830572) (lf 12416458905) (lf 12416458905)) (node (lf 94905178115550791936065562) (lf 139653278580836) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804116066455) (lf 9371972930014716657754) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859763) (lf 936849888300892216) (lf 1859763) (lf 1859763))) (node (node (lf 8412526040113757855876) (lf 1144009971790233646) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13624713411) (lf 9150503890549486485550) (lf 13624713411) (lf 13624713411)) (node (lf 138553297944780) (lf 124807724400708) (lf 138553297944780) (lf 138553297944780)) (node (lf 2072701) (lf 7231979464182001549372) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1384581) (lf 3440943) (lf 1384581) (lf 1384581)) (node (lf 34637904994343) (lf 139647037456480) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132458639373) (lf 8412697184591615311930) (lf 51132458639373) (lf 51132458639373)) (node (lf 57731273498665) (lf 855771899526365196) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1204243) (lf 3391845) (lf 1204243) (lf 1204243)) (node (lf 134702859493557) (lf 113263388508236) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027432137) (lf 9371972923417646891086) (lf 14027432137) (lf 14027432137)) (node (lf 1958119) (lf 990879889018814486) (lf 1958119) (lf 1958119))) (node (node (lf 1812127759) (lf 14630821978) (lf 1812127759) (lf 1812127759)) (node (lf 4094124085) (lf 9371783753541599313964) (lf 4094124085) (lf 4094124085)) (node (lf 103971162662587912732344344) (lf 9372081032898448162936) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712114357) (lf 999903581619077182) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825541159) (lf 927843786745823290) (lf 3825541159) (lf 3825541159)) (node (lf 1026930679425286276) (lf 981880382721572910) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69825364451407) (lf 1022425978070679588) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902529086) (lf 8191345275000580702288) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 3020251171) (lf 1144026464464650316) (lf 3020251171) (lf 3020251171)) (node (lf 4899528773) (lf 8486421107193269551156) (lf 4899528773) (lf 4899528773)) (node (lf 53332555800657) (lf 1044959919931719728) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 11476885643) (lf 3506497) (lf 11476885643) (lf 11476885643)) (node (lf 131404458745999) (lf 117659287601196) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707800064226900869260) (lf 981896874993287244) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909411) (lf 891800696679612430) (lf 909411) (lf 909411))) (node (node (lf 99516071190675) (lf 3391859) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819161239) (lf 14630469716) (lf 12819161239) (lf 12819161239)) (node (lf 51132995510293) (lf 139646433230932) (lf 51132995510293) (lf 51132995510293)) (node (lf 1908945) (lf 891800697484918810) (lf 1908945) (lf 1908945))) (node (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 9371909854331165917228) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 1022408384810631188) (lf 122610379350171) (lf 122610379350171)) (node (lf 2023655) (lf 7010555471708161441828) (lf 2023655) (lf 2023655)))) (node (node (node (lf 303109) (lf 3277077) (lf 303109) (lf 303109)) (node (lf 33538393350157) (lf 8926265428) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638012101) (lf 9372062981116543303732) (lf 15638012101) (lf 15638012101)) (node (lf 57731139018789) (lf 1022438074443595838) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1171471) (lf 3211601) (lf 1171471) (lf 1171471)) (node (lf 11879702673) (lf 125356003328046) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 1026932871938179148) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859755) (lf 720658413683654676) (lf 1859755) (lf 1859755))) (node (node (lf 3825410071) (lf 3441021) (lf 3825410071) (lf 3825410071)) (node (lf 16711622837) (lf 126458467762266) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748119) (lf 9150611998930776129622) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023669) (lf 972868789715271718) (lf 2023669) (lf 2023669))) (node (node (lf 95119098552483) (lf 918829990421299246) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228358201) (lf 9372080991117006307372) (lf 4228358201) (lf 4228358201)) (node (lf 68725987057755) (lf 1130524462816133142) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712016057) (lf 8117540266714912718896) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 335889) (lf 3211559) (lf 335889) (lf 335889)) (node (lf 130304812916909) (lf 1117012562409111559) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 981886979388637242) (lf 13893197963) (lf 13893197963)) (node (lf 108203214782563847118798918) (lf 1130524467245318232) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436219409) (lf 3391835) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 139650057355316) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 9150548944137946316878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676941) (lf 8560262109091584475156) (lf 15906676941) (lf 15906676941))) (node (node (lf 6107127827) (lf 11678048302) (lf 6107127827) (lf 6107127827)) (node (lf 105016045559963) (lf 138555109113976) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076770979996205891734) (lf 9298276025712291807322) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389599349) (lf 1044936279357980728) (lf 8389599349) (lf 8389599349))) (node (node (lf 10847144904496058220550) (lf 927840488345157684) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161633475) (lf 8412643134799017001006) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034767) (lf 118757994029144) (lf 53332690034767) (lf 53332690034767)) (node (lf 14020088513050675216444) (lf 8560145037491505184828) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1646737) (lf 3309873) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 1117018059967332359) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082885) (lf 1026922976333529146) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282196222757367775272) (lf 7231916387398939181068) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10134659219) (lf 3539301) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 13690994764) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 981902372551442516) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 6936723451720333836310) (lf 17114718439) (lf 17114718439))) (node (node (lf 6375563279) (lf 786439) (lf 6375563279) (lf 6375563279)) (node (lf 68723570860085) (lf 9371864818334892130348) (lf 68723570860085) (lf 68723570860085)) (node (lf 136903762043033) (lf 1022420478901846028) (lf 136903762043033) (lf 136903762043033)) (node (lf 1135043461982748852) (lf 999906880153960516) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 7046766629) (lf 963872580610506759) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 9298140893534214635566) (lf 56630687948871) (lf 56630687948871)) (node (lf 6376054863) (lf 1022439172210409508) (lf 6376054863) (lf 6376054863)) (lf 17114783967)))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 963883579015348302) (lf 11611234467) (lf 11611234467)) (node (lf 5436416069) (lf 1026919677798547508) (lf 5436416069) (lf 5436416069)) (node (lf 1585320401457315920) (lf 1022435875017654328) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9887652990688889487364) (lf 3293509) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715651726) (lf 126455380754476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1695823) (lf 1117004865827668044) (lf 1695823) (lf 1695823)) (node (lf 811051) (lf 999887087736700942) (lf 811051) (lf 811051))) (node (node (lf 98966046916740) (lf 3252619) (lf 98966046916740) (lf 98966046916740)) (node (lf 1107989974287270038) (lf 16643981396) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 102762974726248130400518164) (lf 1135043453861691476) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1071986469257216176) (lf 1044923084815794202) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 11208532131) (lf 918828890909671468) (lf 11208532131) (lf 11208532131)) (node (lf 516143) (lf 9371927868729675431980) (lf 516143) (lf 516143)) (node (lf 122610245066955) (lf 1022424877485293588) (lf 122610245066955) (lf 122610245066955)) (node (lf 13872496543863466164312) (lf 8117396144929766834212) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1351813) (lf 3359007) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 136348368306260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262142083443769540) (lf 918836585008037946) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307766132933) (lf 1130524465903140932) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 113811198697611) (lf 3375445) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466419) (lf 139649654702126) (lf 1466419) (lf 1466419)) (node (lf 122609573945487) (lf 9371972922318135263308) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941613) (lf 846764700808478740) (lf 1941613) (lf 1941613))) (node (node (lf 5973155865) (lf 3359103) (lf 5973155865) (lf 5973155865)) (node (lf 136901614280857) (lf 15301640288) (lf 136901614280857) (lf 136901614280857)) (node (lf 135804250415303) (lf 9298276023513268551766) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007219) (lf 855780696961564720) (lf 2007219) (lf 2007219))) (node (node (lf 99517413531813) (lf 95666437783598) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441185969646010416) (lf 837765194645454894) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 53332555767885) (lf 1130524463084568602) (lf 53332555767885) (lf 53332555767885)) (node (lf 1024123) (lf 7969840217733447778360) (lf 1024123) (lf 1024123)))) (node (node (node (lf 79791760605869320014184452) (lf 3375405) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884109) (lf 125353386082400) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 1135009369000935482) (lf 1679437) (lf 1679437)) (node (lf 135805324288199) (lf 1044959922884509788) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14026940559) (lf 3539291) (lf 14026940559) (lf 14026940559)) (node (lf 33538661720085) (lf 117660227125306) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750412305) (lf 9150566958536455831630) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906480301) (lf 747685509140365334) (lf 15906480301) (lf 15906480301))) (node (node (lf 120409073868947) (lf 12483354682) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 9150368781461153497132) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348821) (lf 1144039658134208608) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566565) (lf 972880884343177276) (lf 8389566565) (lf 8389566565))) (node (node (lf 15503532199) (lf 98964972765236) (lf 15503532199) (lf 15503532199)) (node (lf 55531042054213) (lf 95663954755630) (lf 55531042054213) (lf 55531042054213)) (node (lf 69825498701911) (lf 138003474546780) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980549821) (lf 8117450202418946539582) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 7379454317793767374980) (lf 3211577) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155307) (lf 1117019160351539302) (lf 105015240155307) (lf 105015240155307)) (node (lf 112713566560397) (lf 1144016568389992506) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712016103) (lf 720657313769357326) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403111059) (lf 3178857) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 138552156323916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698602707) (lf 1117010363385823316) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 7231970436092025864214) (lf 17114718383) (lf 17114718383))) (node (node (lf 6375858199) (lf 15436128358) (lf 6375858199) (lf 6375858199)) (node (lf 8389107757) (lf 9150512896649229615148) (lf 8389107757) (lf 8389107757)) (node (lf 1117012018962432152) (lf 1044959917515800588) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121147479) (lf 999907979665588294) (lf 8121147479) (lf 8121147479))) (node (node (lf 11342766245) (lf 1116994971095728186) (lf 11342766245) (lf 11342766245)) (node (lf 118210990497987) (lf 1135002771931267118) (lf 118210990497987) (lf 118210990497987)) (node (lf 140202699612375) (lf 1022425978204897318) (lf 140202699612375) (lf 140202699612375)) (lf 17114587327))))) (node (node (node (node (node (lf 286731) (lf 2089209) (lf 286731) (lf 286731)) (node (lf 12416524453) (lf 981896877879017548) (lf 12416524453) (lf 12416524453)) (node (lf 127008023109831) (lf 9372080992216517935150) (lf 127008023109831) (lf 127008023109831)) (node (lf 139652943790294) (lf 1022420481317765168) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 9597722763) (lf 3473723) (lf 9597722763) (lf 9597722763)) (node (lf 131404458762415) (lf 1144052852743716988) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510062301325) (lf 927853679062138956) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712016073) (lf 7969687072256372719630) (lf 16712016073) (lf 16712016073))) (node (node (lf 7748434236364146507923) (lf 3359083) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308711) (lf 13825212494) (lf 12819308711) (lf 12819308711)) (node (lf 981902380672499858) (lf 1035947767908483156) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1958065) (lf 8191201127926667378710) (lf 1958065) (lf 1958065))) (node (node (lf 10805772432) (lf 16644104312) (lf 10805772432) (lf 10805772432)) (node (lf 139100905971885) (lf 1135001672419541036) (lf 139100905971885) (lf 139100905971885)) (node (lf 104576584825608357357961290) (lf 1022418280012775438) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130791) (lf 990910676015480920) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 1117005966212005966) (lf 11745452171) (lf 11745452171)) (node (lf 7047159881) (lf 981883681256456244) (lf 7047159881) (lf 7047159881)) (node (lf 811043) (lf 1022424880169648188) (lf 811043) (lf 811043))) (node (node (lf 112711552835723) (lf 3375437) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719401) (lf 102266258800686) (lf 3288719401) (lf 3288719401)) (node (lf 52232104501263) (lf 9150548943038434689100) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941707) (lf 7231970431693979353102) (lf 1941707) (lf 1941707))) (node (node (lf 10256777027746147745798) (lf 3473785) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825639449) (lf 125358687682646) (lf 3825639449) (lf 3825639449)) (node (lf 52232641372183) (lf 9298140915524447191126) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 747687708834709540) (lf 974947) (lf 974947))) (node (node (lf 8338730055520019054755) (lf 1026915281966759980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341883) (lf 1144008871808598060) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675162) (lf 1044959918052671508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130793) (lf 8191147093527231856678) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 581639) (lf 3178789) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 1117010364258517078) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107521035) (lf 7896134307331279798330) (lf 6107521035) (lf 6107521035)) (node (lf 9003074085041039229124) (lf 1022439174492110918) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 927837190347636870) (lf 3359063) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12148170915) (lf 117659824472116) (lf 12148170915) (lf 12148170915)) (node (lf 122609439662223) (lf 981897974504915022) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389500973) (lf 999887088139354132) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805780629) (lf 3506559) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665770) (lf 126459138850916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804653068487) (lf 1135026961187078234) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056403) (lf 846777895753318456) (lf 2056403) (lf 2056403))) (node (node (lf 8412490009117514285188) (lf 1026916381478387758) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4765294659) (lf 918829987132964910) (lf 4765294659) (lf 4765294659)) (node (lf 138553297944780) (lf 124807187529788) (lf 138553297944780) (lf 138553297944780)) (node (lf 2089211) (lf 8117450199120411656248) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646727) (lf 3522861) (lf 1646727) (lf 1646727)) (node (lf 8707709974640019669132) (lf 138547525812320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 9298122885732774887482) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 792721504743063564) (lf 1908841) (lf 1908841))) (node (node (lf 14027071633) (lf 3490145) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740197) (lf 136351925076026) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448525) (lf 1117005965339394126) (lf 14027448525) (lf 14027448525)) (node (lf 8523735119) (lf 882793497961725974) (lf 8523735119) (lf 8523735119))) (node (node (lf 119859250946186) (lf 1106004) (lf 119859250946186) (lf 119859250946186)) (node (lf 9224218816401005428890) (lf 837764095133827116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526963769429) (lf 1144052852273938528) (lf 66526963769429) (lf 66526963769429)) (node (lf 7852433461) (lf 936853186835775550) (lf 7852433461) (lf 7852433461))) (node (node (lf 1384489) (lf 1144013270325116980) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 8412679163596036030510) (lf 125907840344261) (lf 125907840344261)) (node (lf 52232909938767) (lf 1022413883442593828) (lf 52232909938767) (lf 52232909938767)) (node (lf 2089087) (lf 7969930297422576746566) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 1117004865827602439) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489772093574) (lf 9371783757939645825076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 53332690051161) (lf 1022435874480783408) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 10403045515) (lf 3375425) (lf 10403045515) (lf 10403045515)) (node (lf 105015105872015) (lf 102266124582956) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629901) (lf 9150512914241415659596) (lf 130306960629901) (lf 130306960629901)) (node (lf 893027) (lf 846764700405825550) (lf 893027) (lf 893027))) (node (node (lf 10182836929063844724740) (lf 3285391) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16577405095) (lf 138552290541646) (lf 16577405095) (lf 16577405095)) (node (lf 51133264076869) (lf 126450683084884) (lf 51133264076869) (lf 51133264076869)) (node (lf 1941713) (lf 828750302701617178) (lf 1941713) (lf 1941713))) (node (node (lf 10805772432) (lf 17046683653) (lf 10805772432) (lf 10805772432)) (node (lf 138551150198956) (lf 8412679162496524402732) (lf 138551150198956) (lf 138551150198956)) (node (lf 104576584825607806998102042) (lf 1022399588717477908) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783959) (lf 1044956070567280732) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1089541) (lf 3178773) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1144027564110495822) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 9150611980239078457396) (lf 15638012103) (lf 15638012103)) (node (lf 1859747) (lf 1130524465366270012) (lf 1859747) (lf 1859747))) (node (node (lf 7527046280383705464964) (lf 3440975) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215841098488869093392) (lf 117659421818926) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100949364644899552838074382) (lf 9150566957436944203852) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958091) (lf 8117504219226196017166) (lf 1958091) (lf 1958091))) (node (node (lf 963853893275631750) (lf 3375485) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511308765289616048152) (lf 139652339056726) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103367511432038389123694614) (lf 1117010363385905238) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 811059) (lf 972867690203643940) (lf 811059) (lf 811059))) (node (node (lf 88253503491431971867082756) (lf 1144008872278605868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866543) (lf 9371981911925203976236) (lf 140200551866543) (lf 140200551866543)) (node (lf 1810525) (lf 1130506870629826582) (lf 1810525) (lf 1810525)) (node (lf 16712114393) (lf 7969840213335401267248) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1630343) (lf 3309861) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 1035947769988956250) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 9298086856935755857978) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 1022439175163199568) (lf 1892455) (lf 1892455))) (node (node (lf 5435957263) (lf 3211609) (lf 5435957263) (lf 5435957263)) (node (lf 1466515) (lf 126455917625396) (lf 1466515) (lf 1466515)) (node (lf 8781587041621250719886) (lf 1144027563506171982) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941709) (lf 7969822183543728963604) (lf 1941709) (lf 1941709))) (node (node (lf 14563942553) (lf 11677319173) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124557991190806554) (lf 136354877866086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798002144061571270) (lf 9150621008329054142554) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 972878685319921720) (lf 1728691) (lf 1728691))) (node (node (lf 1368103) (lf 837768495663366196) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 9298077843139431333934) (lf 14161584323) (lf 14161584323)) (node (lf 16913244364) (lf 124807858618438) (lf 16913244364) (lf 16913244364)) (node (lf 68727329366109) (lf 7674701321951836094524) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1646725) (lf 3457327) (lf 1646725) (lf 1646725)) (node (lf 26941189316623) (lf 1035953267547095140) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 9150566947541339553850) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500738633) (lf 936836692819181580) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 13690896460) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432081) (lf 9298194954321929224270) (lf 14027432081) (lf 14027432081)) (node (lf 2089199) (lf 999887088273571862) (lf 2089199) (lf 2089199))) (node (node (lf 4228079639) (lf 14630838362) (lf 4228079639) (lf 4228079639)) (node (lf 4094124077) (lf 918828887621337132) (lf 4094124077) (lf 4094124077)) (node (lf 103972048106303450790821912) (lf 124805308317708) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980549861) (lf 936856485370658884) (lf 16980549861) (lf 16980549861))) (node (node (lf 7046766631) (lf 927843786880041018) (lf 7046766631) (lf 7046766631)) (node (lf 1026932878448541828) (lf 8412697177994545545262) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6376087631) (lf 1022431475628900388) (lf 6376087631) (lf 6376087631)) (node (lf 14093884496544902398014) (lf 8191345279398627213400) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 3959791659) (lf 1144026463994478599) (lf 3959791659) (lf 3959791659)) (node (lf 5436416071) (lf 927840485727911988) (lf 5436416071) (lf 5436416071)) (node (lf 12986944728738600517712) (lf 846777891659677752) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624369291) (lf 3522881) (lf 13624369291) (lf 13624369291)) (node (lf 7010555477762724118670) (lf 119858310889516) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 112156629172300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909387) (lf 936836692953399310) (lf 909387) (lf 909387))) (node (node (lf 810731505810817156) (lf 3424627) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577454231) (lf 786516) (lf 16577454231) (lf 16577454231)) (node (lf 102762974726248130400632900) (lf 1144039658134208596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1908913) (lf 972865490777735194) (lf 1908913) (lf 1908913))) (node (node (lf 2885984291) (lf 783720902088310828) (lf 2885984291) (lf 2885984291)) (node (lf 4228341807) (lf 981879283209945132) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439179) (lf 1022413882368851988) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023639) (lf 7231916400593078714404) (lf 2023639) (lf 2023639)))) (node (node (node (lf 565253) (lf 3326229) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 9060483156) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564335817) (lf 9372080995515052818484) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076773038304280644) (lf 1044959920871243838) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3154255887) (lf 3244369) (lf 3154255887) (lf 3154255887)) (node (lf 11879686313) (lf 126455514972206) (lf 11879686313) (lf 11879686313)) (node (lf 122609573945543) (lf 1035940071327137868) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056363) (lf 6936651393026784149524) (lf 2056363) (lf 2056363))) (node (node (lf 5972893719) (lf 3473789) (lf 5972893719) (lf 5972893719)) (node (lf 16711622825) (lf 136354072559706) (lf 16711622825) (lf 16711622825)) (node (lf 122610110881991) (lf 9371972927815693402198) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056437) (lf 999890387479543846) (lf 2056437) (lf 2056437))) (node (node (lf 99517413499043) (lf 927837189676056622) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228358193) (lf 810743596881182766) (lf 4228358193) (lf 4228358193)) (node (lf 51133398294605) (lf 1022439171270885398) (lf 51133398294605) (lf 51133398294605)) (node (lf 16711884985) (lf 8191327243009885143088) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 598033) (lf 3227943) (lf 598033) (lf 598033)) (node (lf 130304007577741) (lf 1144034161046044762) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504387) (lf 102261024522298) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798886) (lf 1022439175700070488) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731956877) (lf 3440987) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286629) (lf 112162668904506) (lf 33538930286629) (lf 33538930286629)) (node (lf 1712209) (lf 9298122896727891165262) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 720660612841160726) (lf 15906676909) (lf 15906676909))) (node (node (lf 6107389979) (lf 12080685108) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 139654620758136) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002144061472918) (lf 9372081016405773746266) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131109) (lf 855787294031331388) (lf 8121131109) (lf 8121131109))) (node (node (lf 10847144907794660253702) (lf 98964972666932) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8338874188302428700867) (lf 9150512897748741242926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825498701915) (lf 124809066578008) (lf 69825498701915) (lf 69825498701915)) (node (lf 14020088513050138345532) (lf 7969876248729490063420) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1384601) (lf 3375413) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 1135032459349426276) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301387) (lf 1035930175722487866) (lf 121510062301387) (lf 121510062301387)) (node (lf 13282196222757233557544) (lf 7010609501709550452748) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10403094675) (lf 3359079) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 125358016593996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603027) (lf 117654187327572) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 6936768487716607623190) (lf 16040911055) (lf 16040911055))) (node (node (lf 6375858203) (lf 1106016) (lf 6375858203) (lf 6375858203)) (node (lf 68723570860077) (lf 8043708252224643252268) (lf 68723570860077) (lf 68723570860077)) (node (lf 136354006221000) (lf 1022425976460066828) (lf 136354006221000) (lf 136354006221000)) (node (lf 2023543) (lf 936857584882286662) (lf 2023543) (lf 2023543))) (node (node (lf 3825606697) (lf 102263507648570) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 9371927869829187059758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523604055) (lf 1044959919126413348) (lf 8523604055) (lf 8523604055)) (lf 17114783935)))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 981897977524863054) (lf 12550774955) (lf 12550774955)) (node (lf 5973286981) (lf 1116991671688134708) (lf 5973286981) (lf 5973286981)) (node (lf 1585320401323098192) (lf 1022438074040942648) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9887797105876965343236) (lf 3342661) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715618958) (lf 136350985551916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523139655) (lf 1135019264605585484) (lf 44535523139655) (lf 44535523139655)) (node (lf 614443) (lf 8191102044336818536462) (lf 614443) (lf 614443))) (node (node (lf 98966248267908) (lf 3375481) (lf 98966248267908) (lf 98966248267908)) (node (lf 1107986675349635222) (lf 16912449620) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1761367) (lf 1144050653250650196) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 7010609509406131847194) (lf 974965) (lf 974965))) (node (node (lf 11476967587) (lf 927836090164428844) (lf 11476967587) (lf 11476967587)) (node (lf 8523341871) (lf 1026915279752134700) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066907) (lf 1022425976996937748) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543863466164280) (lf 7010609514903689986084) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1613957) (lf 3490079) (lf 1613957) (lf 1613957)) (node (lf 90673421238057828838834188) (lf 138547391594580) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 9150503897146556252218) (lf 1663051) (lf 1663051)) (node (lf 134705812644037) (lf 1044959921273897028) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 783705509597364358) (lf 3391829) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959857203) (lf 102266661453876) (lf 3959857203) (lf 3959857203)) (node (lf 131405666967695) (lf 9298194953222417596492) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501029) (lf 855771900063236116) (lf 8389501029) (lf 8389501029))) (node (node (lf 10268893333) (lf 3383707) (lf 10268893333) (lf 10268893333)) (node (lf 1116994424494424216) (lf 15435874400) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 119311441649815) (lf 9372062999808240975958) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023651) (lf 936845490254381104) (lf 2023651) (lf 2023651))) (node (node (lf 125905692598437) (lf 963865986695086126) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926021685304) (lf 8412553062806469427246) (lf 175926021685304) (lf 175926021685304)) (node (lf 68725987057749) (lf 124805576917028) (lf 68725987057749) (lf 68725987057749)) (node (lf 1040507) (lf 8117414170323392626744) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1106053) (lf 3391789) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 126452763508832) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 1144016568389894202) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608413863) (lf 720654015100207116) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715085) (lf 3318163) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 119859250413626) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395921) (lf 9298140911126400680014) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 792721505414152214) (lf 1957999) (lf 1957999))) (node (node (lf 120409073868939) (lf 13691297868) (lf 120409073868939) (lf 120409073868939)) (node (lf 102816351084699) (lf 6862999537914772619308) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882133) (lf 1117019159478976608) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389566549) (lf 990895282852692028) (lf 8389566549) (lf 8389566549))) (node (node (lf 11745419427) (lf 1026919680013271092) (lf 11745419427) (lf 11745419427)) (node (lf 55531042086981) (lf 1026916379263664174) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338135) (lf 124809469231198) (lf 6510338135) (lf 6510338135)) (node (lf 16980484317) (lf 8117540274411494113342) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1138699) (lf 3277113) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 1135033558861054054) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793849485) (lf 9150620990736868098106) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638257865) (lf 720658413281001486) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013723795) (lf 3211625) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 139651667968076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134467) (lf 1135024762163740756) (lf 14430134467) (lf 14430134467)) (node (lf 16040714415) (lf 7305757412386998288406) (lf 16040714415) (lf 16040714415))) (node (node (lf 6375858191) (lf 15436144742) (lf 6375858191) (lf 6375858191)) (node (lf 68723570810925) (lf 9371873825534146887724) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117012018962432152) (lf 1022398488803180558) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523800679) (lf 972891879459455056) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879653543) (lf 1116994971229945914) (lf 11879653543) (lf 11879653543)) (node (lf 118211393167559) (lf 1144009971320225838) (lf 118211393167559) (lf 118211393167559)) (node (lf 140202699612367) (lf 1022431475763118118) (lf 140202699612367) (lf 140202699612367)) (lf 140204310257855))))) (node (node (node (node (node (lf 548875) (lf 2072825) (lf 548875) (lf 548875)) (node (lf 15637749925) (lf 1035940073407561804) (lf 15637749925) (lf 15637749925)) (node (lf 7896134315035445444742) (lf 7896044232040197341236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139652943790286) (lf 1022424879364341808) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 10403029131) (lf 3506491) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221903) (lf 1144052852877934716) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 8043708269816829296716) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016041) (lf 747685508603494414) (lf 16712016041) (lf 16712016041))) (node (node (lf 1220629) (lf 3391851) (lf 1220629) (lf 1220629)) (node (lf 12819308695) (lf 125358150811726) (lf 12819308695) (lf 12819308695)) (node (lf 48933972369477) (lf 1117012562409111636) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040730801) (lf 8560136009401529499670) (lf 16040730801) (lf 16040730801))) (node (node (lf 10805772432) (lf 16912449541) (lf 10805772432) (lf 10805772432)) (node (lf 103916332548268) (lf 1144008871808499756) (lf 103916332548268) (lf 103916332548268)) (node (lf 104576584825608357357961242) (lf 1022425976594284558) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130775) (lf 999917875270238296) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 1117005966346223694) (lf 12550758563) (lf 12550758563)) (node (lf 13490512069) (lf 1026919677798645812) (lf 13490512069) (lf 13490512069)) (node (lf 1876195) (lf 1022431477239513148) (lf 1876195) (lf 1876195))) (node (node (lf 112711552868493) (lf 3457357) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719377) (lf 112161863598126) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929465414) (lf 9298122895628379537484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941675) (lf 7969849201842958352398) (lf 1941675) (lf 1941675))) (node (node (lf 118207768879251) (lf 3506553) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120639541) (lf 126458199326806) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151174) (lf 9371927891819419615318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974931) (lf 828752502127525924) (lf 974931) (lf 974931))) (node (node (lf 1351717) (lf 1035922481221517356) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 9371972904725949218860) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029609626) (lf 124805308399638) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130777) (lf 8191210143922015158310) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1171591) (lf 3195173) (lf 1171591) (lf 1171591)) (node (lf 103915460059301) (lf 1144031962157006934) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893214411) (lf 8043708259921224646714) (lf 13893214411) (lf 13893214411)) (node (lf 9003074085041039229092) (lf 1044959921408114758) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 119858847760436) (lf 12148170899) (lf 12148170899)) (node (lf 131406606491791) (lf 113256140800078) (lf 131406606491791) (lf 131406606491791)) (node (lf 7315497005) (lf 6789140490831622602772) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416393365) (lf 3539327) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665754) (lf 136354743648356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976533143) (lf 1144034160576036954) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 855785095008075832) (lf 2056371) (lf 2056371))) (node (node (lf 8412526037914533249156) (lf 1035923580733145134) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97322144410151951708749891) (lf 7896125293534955274286) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14832845004) (lf 138001327063100) (lf 14832845004) (lf 14832845004)) (node (lf 2056411) (lf 8117540271112959230008) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1187973) (lf 3359023) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488437388) (lf 139646903238752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140365) (lf 9371909862027747311674) (lf 51132727140365) (lf 51132727140365)) (node (lf 66527500755045) (lf 828750301762093068) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14027202705) (lf 3514795) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447589) (lf 138550948364346) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027448521) (lf 1135020364117311566) (lf 14027448521) (lf 14027448521)) (node (lf 8523735087) (lf 891800697216483350) (lf 8523735087) (lf 8523735087))) (node (node (lf 981886983751221386) (lf 14362386518) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227823600260169882) (lf 8486340038001930223660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287332377) (lf 9372081021903331885156) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980582645) (lf 972881983854805054) (lf 16980582645) (lf 16980582645))) (node (node (lf 2751782949) (lf 1144013270459334708) (lf 2751782949) (lf 2751782949)) (node (lf 918844288368394372) (lf 9150548926545760272430) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 69825364451415) (lf 1022418281489170468) (lf 69825364451415) (lf 69825364451415)) (node (lf 69826975227999) (lf 8191345269503022563398) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1135019265209892940) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 918833286473154612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332690051153) (lf 1130524464560963632) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 11476787339) (lf 3408193) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746023) (lf 112161729380396) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132676) (lf 9298086866831360507980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893003) (lf 855771899660582926) (lf 893003) (lf 893003))) (node (node (lf 10182981044251920580612) (lf 3482023) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16577405079) (lf 139651802185806) (lf 16577405079) (lf 16577405079)) (node (lf 51133264076821) (lf 136347495694420) (lf 51133264076821) (lf 51133264076821)) (node (lf 1941681) (lf 846764701211131930) (lf 1941681) (lf 1941681))) (node (node (lf 10805772432) (lf 17046741118) (lf 10805772432) (lf 10805772432)) (node (lf 1135011022429913260) (lf 9150548925446248644652) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 122610379350227) (lf 124805308383252) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089207) (lf 1044957170078908510) (lf 2089207) (lf 2089207)))) (node (node (node (lf 106501) (lf 3195157) (lf 106501) (lf 106501)) (node (lf 33538393350181) (lf 117656670355540) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399365) (lf 9371972909123995729972) (lf 14027399365) (lf 14027399365)) (node (lf 1876069) (lf 1022439173821022268) (lf 1876069) (lf 1876069))) (node (node (lf 918828891447050372) (lf 3457359) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702701) (lf 119858445107246) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300615) (lf 9298140910026889052236) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958059) (lf 8191327224318187470862) (lf 1958059) (lf 1958059))) (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 14630518874) (lf 12416622761) (lf 12416622761)) (node (lf 122610110882003) (lf 1135024762163822678) (lf 122610110882003) (lf 122610110882003)) (node (lf 679987) (lf 990882088713158692) (lf 679987) (lf 679987))) (node (node (lf 88255274378863047984037892) (lf 810743599364210734) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 9298276000423524368428) (lf 17114325167) (lf 17114325167)) (node (lf 53332555817045) (lf 1022425977131155478) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712114361) (lf 8191210149419573297200) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 139269) (lf 3326245) (lf 139269) (lf 139269)) (node (lf 130304007577765) (lf 1117012562409111557) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198019) (lf 9371873833230728282170) (lf 13893198019) (lf 13893198019)) (node (lf 65427989127207) (lf 1044959922079203408) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 3288473613) (lf 3277145) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 136351522422836) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125297806) (lf 8043744299713359953998) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941677) (lf 8117396136133673811988) (lf 1941677) (lf 1941677))) (node (node (lf 14564139161) (lf 11678031918) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559987) (lf 138553901154406) (lf 105016045559987) (lf 105016045559987)) (node (lf 8191327264458147414166) (lf 9298194960918998990938) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056518695862450) (lf 990893083829436472) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10846892702916925472774) (lf 918833288956182580) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13624729795) (lf 8043708253324154880046) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 124808529707088) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347548) (lf 7969849227131725791292) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1253521) (lf 3506479) (lf 1253521) (lf 1253521)) (node (lf 34637904994319) (lf 1035953267681312868) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947084) (lf 9298140900131284402234) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500738601) (lf 972865489838211084) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025301) (lf 117661435084876) (lf 134702591025301) (lf 134702591025301)) (node (lf 941365585509941392) (lf 9298276019115222040654) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1958095) (lf 1044923084547358742) (lf 1958095) (lf 1958095))) (node (node (lf 6375563287) (lf 786437) (lf 6375563287) (lf 6375563287)) (node (lf 8389107771) (lf 918828888426643500) (lf 8389107771) (lf 8389107771)) (node (lf 103972048137830297584074776) (lf 1022407284762116108) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980549813) (lf 972885282389688388) (lf 16980549813) (lf 16980549813))) (node (node (lf 3288670245) (lf 102263507550266) (lf 3288670245) (lf 3288670245)) (node (lf 1026932878649892996) (lf 8486484154289517969454) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8523604059) (lf 1022435873675477028) (lf 8523604059) (lf 8523604059)) (lf 14093884496544365527102)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 113258623828046) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 963869282075836468) (lf 5973286983) (lf 5973286983)) (node (lf 1585320401457348696) (lf 1022420481854636088) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 11543511084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 1026932871938080844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909355) (lf 972865489972428814) (lf 909355) (lf 909355))) (node (node (lf 83572884127876) (lf 3506547) (lf 83572884127876) (lf 83572884127876)) (node (lf 855785096216887446) (lf 15301640276) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 102762974726248130400632852) (lf 1117019159478976596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15638077617) (lf 990879889287249946) (lf 15638077617) (lf 15638077617))) (node (node (lf 3422855203) (lf 810742499852582956) (lf 3422855203) (lf 3422855203)) (node (lf 516155) (lf 8412697176895033917484) (lf 516155) (lf 516155)) (node (lf 121510733439131) (lf 1022418280415428628) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 6936804524210208047140) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1155205) (lf 3162391) (lf 1155205) (lf 1155205)) (node (lf 90671650296583557193433100) (lf 125353251864660) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638077641) (lf 918836584202731578) (lf 15638077641) (lf 15638077641)) (node (lf 107598678076773038304280612) (lf 1022425980218163268) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5301985295) (lf 3260753) (lf 5301985295) (lf 5301985295)) (node (lf 11879686289) (lf 136351119769646) (lf 11879686289) (lf 11879686289)) (node (lf 131405666967751) (lf 1135019264605683788) (lf 131405666967751) (lf 131405666967751)) (node (lf 1663147) (lf 738678309751390228) (lf 1663147) (lf 1663147))) (node (node (lf 3825410069) (lf 3506557) (lf 3825410069) (lf 3825410069)) (node (lf 16711622809) (lf 138553095848026) (lf 16711622809) (lf 16711622809)) (node (lf 135804653084887) (lf 9150621006130030886998) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007267) (lf 828759099197292592) (lf 2007267) (lf 2007267))) (node (node (lf 125905692565667) (lf 927837185984806919) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228325425) (lf 7600896323561772761134) (lf 4228325425) (lf 4228325425)) (node (lf 68725718605909) (lf 1044959918186889238) (lf 68725718605909) (lf 68725718605909)) (node (lf 136904835801273) (lf 8191345257408394657840) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 598041) (lf 3309863) (lf 598041) (lf 598041)) (node (lf 103915460010125) (lf 1144034161180262490) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504331) (lf 1026922976333430842) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563297027211302) (lf 1044959922616074328) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805715087) (lf 3473755) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286613) (lf 113262180548666) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750412365) (lf 9371909873022863589454) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 6936669408524805292054) (lf 16980484301) (lf 16980484301))) (node (node (lf 50031738707987) (lf 12080701492) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399583387) (lf 139654889193596) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798001593970114710) (lf 1035953265466703968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131093) (lf 882808891795603516) (lf 8121131093) (lf 8121131093))) (node (node (lf 11342766243) (lf 963869285229969460) (lf 11342766243) (lf 11342766243)) (node (lf 1613893) (lf 9298086850338686091310) (lf 1613893) (lf 1613893)) (node (lf 6510338139) (lf 118757994225752) (lf 6510338139) (lf 6510338139)) (node (lf 114852565098911132447113276) (lf 8117540273311982485564) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1646745) (lf 3424565) (lf 1646745) (lf 1646745)) (node (lf 91277957943849737030778894) (lf 1144039658604183652) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724082829) (lf 1116994970223116346) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257893) (lf 8117450174931155845132) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013707411) (lf 3424615) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 126457528238156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 1026938369496236116) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 6936804516513626652694) (lf 16040911023) (lf 16040911023))) (node (node (lf 4228046863) (lf 15301910628) (lf 4228046863) (lf 4228046863)) (node (lf 4094074925) (lf 927836087681400876) (lf 4094074925) (lf 4094074925)) (node (lf 119311374549144) (lf 1022431474018287628) (lf 119311374549144) (lf 119311374549144)) (node (lf 8523817079) (lf 972886381901316166) (lf 8523817079) (lf 8523817079))) (node (node (lf 7046832169) (lf 1026922978548154426) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 1026916379263762478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523604047) (lf 1022413883576811558) (lf 8523604047) (lf 8523604047)) (lf 17114718431)))) (node (node (node (node (lf 1204363) (lf 3260681) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 113258623926350) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 1144013269855010868) (lf 7047028805) (lf 7047028805)) (node (lf 827491) (lf 1130524465097834552) (lf 827491) (lf 827491))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 138550008840236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232238784583) (lf 1144026463994544204) (lf 52232238784583) (lf 52232238784583)) (node (lf 109412288176133264657432618) (lf 8191147080333092323342) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1237015) (lf 3408249) (lf 1237015) (lf 1237015)) (node (lf 1107989974287171734) (lf 17046683732) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 52232775721031) (lf 1144052852273938516) (lf 52232775721031) (lf 52232775721031)) (node (lf 958563) (lf 8117414153830718210074) (lf 958563) (lf 958563))) (node (node (lf 12013838499) (lf 94566926155820) (lf 12013838499) (lf 12013838499)) (node (lf 1040447) (lf 1035922479141093420) (lf 1040447) (lf 1040447)) (node (lf 122610245001371) (lf 1022431474555158548) (lf 122610245001371) (lf 122610245001371)) (node (lf 13872496543863466033208) (lf 7969876235535350530084) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 122887) (lf 3522847) (lf 122887) (lf 122887)) (node (lf 90673421238059478307602444) (lf 139646903238740) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302231115) (lf 9298077849736501100602) (lf 5302231115) (lf 5302231115)) (node (lf 128108474179749) (lf 1022431477910601798) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 927820697673220230) (lf 3424597) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3959840787) (lf 112162266251316) (lf 3959840787) (lf 3959840787)) (node (lf 122609439695047) (lf 9372062994310682837068) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315693645) (lf 882793497827508244) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805780631) (lf 3408255) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 16643981408) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 9372081014206750490710) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 972874287273410608) (lf 2023635) (lf 2023635))) (node (node (lf 125906229469349) (lf 981880385204600878) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926021685296) (lf 8486340039101441851438) (lf 175926021685296) (lf 175926021685296)) (node (lf 68725987057741) (lf 124805711134758) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007707) (lf 8191201146618365050936) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1187975) (lf 3440941) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 126452897726560) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 8043744288718243676218) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394310) (lf 720658413146783756) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879456909) (lf 3375457) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337364) (lf 12483035194) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396576851988690042896) (lf 9371927887421373104206) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523735143) (lf 828750302433181718) (lf 8523735143) (lf 8523735143))) (node (node (lf 102264984453258) (lf 13691314252) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150620029098) (lf 810742497369554988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 48934106603545) (lf 1135033558256894048) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389566517) (lf 999902482107449404) (lf 8389566517) (lf 8389566517))) (node (node (lf 15503515811) (lf 1035926879268028468) (lf 15503515811) (lf 15503515811)) (node (lf 97926090784102505085681668) (lf 1116988373153251374) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825498701903) (lf 138003608764510) (lf 69825498701903) (lf 69825498701903)) (node (lf 16980484285) (lf 8191327250706466537534) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1006739467) (lf 3359035) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 1135033558995271782) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510062301381) (lf 9298276008120105762874) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257833) (lf 6936651389728249266190) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161207443) (lf 3228009) (lf 14161207443) (lf 14161207443)) (node (lf 12819308723) (lf 13825114190) (lf 12819308723) (lf 12819308723)) (node (lf 14430134419) (lf 1144031961552699476) (lf 14430134419) (lf 14430134419)) (node (lf 1958121) (lf 7674692293861860409366) (lf 1958121) (lf 1958121))) (node (node (lf 1288081174635429910) (lf 16643981317) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 103916399665325) (lf 963864884029325356) (lf 103916399665325) (lf 103916399665325)) (node (lf 136354006106264) (lf 124805308334094) (lf 136354006106264) (lf 136354006106264)) (node (lf 8523800663) (lf 990906277968969808) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416524455) (lf 1135009369605242938) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 9298194936729743179822) (lf 127008023060679) (lf 127008023060679)) (node (lf 140202699579599) (lf 1022435873809694758) (lf 140202699579599) (lf 140202699579599)) (lf 9408965512754617893054))))) (node (node (node (node (node (lf 286739) (lf 17047716088) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 1117004865827602437) (lf 12416589993) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 837768493180338228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139652943757518) (lf 1022425978875985968) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 11476770955) (lf 3522875) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904807) (lf 95669054717996) (lf 105015105904807) (lf 105015105904807)) (node (lf 121509793800333) (lf 927853679867445324) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150634525732254580904) (lf 792721504877281294) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46732801122323) (lf 3457387) (lf 46732801122323) (lf 46732801122323)) (node (lf 16577454265) (lf 126457662455886) (lf 16577454265) (lf 16577454265)) (node (lf 48933972369429) (lf 1135026961187029076) (lf 48933972369429) (lf 48933972369429)) (node (lf 1941737) (lf 7969849206241004863510) (lf 1941737) (lf 1941737))) (node (node (lf 1319064) (lf 16912523388) (lf 1319064) (lf 1319064)) (node (lf 1135011022429913260) (lf 8043744281021662281772) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 104576584825608357357895706) (lf 1022435872199081998) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2040055) (lf 1044953871544025176) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1597603) (lf 3260685) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 1135020364855738446) (lf 12550758539) (lf 12550758539)) (node (lf 14027399367) (lf 1135006070466150452) (lf 14027399367) (lf 14027399367)) (node (lf 1892579) (lf 1022435875286089788) (lf 1892579) (lf 1892579))) (node (node (lf 774698310208405636) (lf 3490125) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288703017) (lf 113261375242286) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929465358) (lf 8412697194487219961932) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958115) (lf 8191210130727875624974) (lf 1958115) (lf 1958115))) (node (node (lf 14429659287) (lf 3187075) (lf 14429659287) (lf 14429659287)) (node (lf 8120639529) (lf 136353804124246) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215151126) (lf 1026938369496318038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974899) (lf 846766900637040676) (lf 974899) (lf 974899))) (node (node (lf 55528894308389) (lf 1116987274514333740) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 9150620983040286703660) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 1022413882503069718) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16712130745) (lf 7010609521500759752752) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1237127) (lf 3227941) (lf 1237127) (lf 1237127)) (node (lf 103915460059277) (lf 119855827910746) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980291) (lf 927843784262795322) (lf 13758980291) (lf 13758980291)) (node (lf 8707908163813707907236) (lf 1022435876628267088) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1140973581) (lf 3473751) (lf 1140973581) (lf 1140973581)) (node (lf 1532083) (lf 12080382004) (lf 1532083) (lf 1532083)) (node (lf 8781650092566125297862) (lf 1117005965339295822) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941733) (lf 6936804515414115024916) (lf 1941733) (lf 1941733))) (node (node (lf 14563877013) (lf 11543814188) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550600218) (lf 138553766936676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804653068439) (lf 9298185953719744233562) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859795) (lf 882806692772347960) (lf 1859795) (lf 1859795))) (node (node (lf 8412526040113556504708) (lf 1116988374025961518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 918829987938271278) (lf 13356277955) (lf 13356277955)) (node (lf 16913244378) (lf 124807321747518) (lf 16913244378) (lf 16913244378)) (node (lf 2056379) (lf 8191345261806441168952) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1253509) (lf 3408175) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 139646433230855) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 981886979791339578) (lf 59928820162573) (lf 59928820162573)) (node (lf 57731273498697) (lf 846764700271607820) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7674638256168252850316) (lf 3375461) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916265447573) (lf 139650460008506) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027448465) (lf 1144027563506270286) (lf 14027448465) (lf 14027448465)) (node (lf 7449731119) (lf 972865490509299734) (lf 7449731119) (lf 7449731119))) (node (node (lf 981886983751221386) (lf 14362402902) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1548349) (lf 9150422824656682041388) (lf 1548349) (lf 1548349)) (node (lf 66526963769369) (lf 9298276032309361573990) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114405) (lf 990896382364319806) (lf 16712114405) (lf 16712114405))) (node (node (lf 3288670247) (lf 918836587491065914) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 9298122879135705120814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376087639) (lf 1022420480512458788) (lf 6376087639) (lf 6376087639)) (node (lf 14093884496544902529118) (lf 8117540284307098763344) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 1144026463994478597) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 8412634130898297126964) (lf 1646665) (lf 1646665)) (node (lf 53332690018385) (lf 1022439173015715888) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 13624270987) (lf 3440961) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 11543412780) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 963882476215369804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892971) (lf 882793497424855054) (lf 892971) (lf 892971))) (node (node (lf 10182981059645284720644) (lf 3359091) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12819259543) (lf 14362001492) (lf 12819259543) (lf 12819259543)) (node (lf 48933972254741) (lf 138546787385428) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906513073) (lf 855771900465889306) (lf 15906513073) (lf 15906513073))) (node (node (lf 1335331) (lf 17046683655) (lf 1335331) (lf 1335331)) (node (lf 138551150149804) (lf 9298122878036193493036) (lf 138551150149804) (lf 138551150149804)) (node (lf 122610379350219) (lf 1022407285298987028) (lf 122610379350219) (lf 122610379350219)) (node (lf 16577781975) (lf 6936768495413189017636) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 172037) (lf 3227925) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 119855693643860) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270277) (lf 9371981916323250487348) (lf 14564270277) (lf 14564270277)) (node (lf 59930430971941) (lf 1044959920737026108) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 918828891648401540) (lf 3490127) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702697) (lf 11677728814) (lf 11879702697) (lf 11879702697)) (node (lf 122609573945547) (lf 9371927886321861476428) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859787) (lf 8191345238716696985614) (lf 1859787) (lf 1859787))) (node (node (lf 1677910037) (lf 3416479) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 125358956118106) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748167) (lf 1144031961552781398) (lf 119311441748167) (lf 119311441748167)) (node (lf 111830139851395718072385586) (lf 936839992696242214) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88255274414894044227608580) (lf 837765197128482862) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139650796044462) (lf 9372062976718496792620) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332555817037) (lf 1022435872735952918) (lf 53332555817037) (lf 53332555817037)) (node (lf 16712016089) (lf 8117450194722365145136) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 204817) (lf 3162407) (lf 204817) (lf 204817)) (node (lf 103915728511117) (lf 1117012563281772634) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698537163) (lf 963872580610719802) (lf 14698537163) (lf 14698537163)) (node (lf 57731273252903) (lf 1022438076188426328) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957261) (lf 3359067) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 138550545711156) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125265038) (lf 963883576398102606) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484325) (lf 7969876226739257507860) (lf 16980484325) (lf 16980484325))) (node (node (lf 1269787) (lf 11677319175) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 139653412798566) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076798002144061571222) (lf 9371981937213971415130) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 999900283084193848) (lf 2007157) (lf 2007157))) (node (node (lf 88859811084653856798556166) (lf 927840488210939956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 927837187193028654) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034775) (lf 138002669240400) (lf 53332690034775) (lf 53332690034775)) (node (lf 14020088513050675347516) (lf 8117423179721670639676) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1384593) (lf 3244337) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 1117018060839911524) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939107644646129676) (lf 9371927876426256826426) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282196222757368004648) (lf 999887087602483212) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1812127763) (lf 3506533) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 119860458373196) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 9372081009808703979598) (lf 1728595) (lf 1728595)) (node (lf 1958063) (lf 6936714444521079078934) (lf 1958063) (lf 1958063))) (node (node (lf 4228079631) (lf 1089632) (lf 4228079631) (lf 4228079631)) (node (lf 33539064504365) (lf 9298077842039919706156) (lf 33539064504365) (lf 33539064504365)) (node (lf 136903762043081) (lf 1022413881831981068) (lf 136903762043081) (lf 136903762043081)) (node (lf 16443547829) (lf 990899680899203140) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825541157) (lf 963872583764852794) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 9150566940944269787182) (lf 1630279) (lf 1630279)) (node (lf 69825364418639) (lf 1130524463755657252) (lf 69825364418639) (lf 69825364418639)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 113258758045774) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 98962489638964) (lf 7047028807) (lf 7047028807)) (node (lf 1585320401457348688) (lf 1022431476971077688) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1155085) (lf 3490115) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 125355869110316) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898083468) (lf 1035940071327039564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811083) (lf 990879888481943566) (lf 811083) (lf 811083))) (node (node (lf 810731505810817156) (lf 3539315) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974287270054) (lf 15435874388) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 102762974726246480931749908) (lf 1135033558256894036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1712305) (lf 999887088542007322) (lf 1712305) (lf 1712305))) (node (node (lf 87650737709102135901454371) (lf 837764097616855084) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8523341883) (lf 9150566939844758159404) (lf 8523341883) (lf 8523341883)) (node (lf 121510733373595) (lf 1022420479438716948) (lf 121510733373595) (lf 121510733373595)) (node (lf 66527500640313) (lf 7231952429390097743908) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1220741) (lf 3326231) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 126452763508820) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143177) (lf 7896125300132025040954) (lf 15638143177) (lf 15638143177)) (node (lf 107598678076771388835266596) (lf 1022435875822960708) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 113811198713999) (lf 3293521) (lf 113811198713999) (lf 113811198713999)) (node (lf 797232803100295312) (lf 138550143057966) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912858267791) (lf 1144026463994642508) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023323630321834) (lf 828750302298963988) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972893717) (lf 3539325) (lf 5972893717) (lf 5972893717)) (node (lf 136901614280873) (lf 139652607492186) (lf 136901614280873) (lf 136901614280873)) (node (lf 122610110881943) (lf 9298194958719975735382) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007251) (lf 846773497706807344) (lf 2007251) (lf 2007251))) (node (node (lf 125906229436579) (lf 927837189810274350) (lf 125906229436579) (lf 125906229436579)) (node (lf 4094107697) (lf 837765193840148526) (lf 4094107697) (lf 4094107697)) (node (lf 68725718605901) (lf 124805308432410) (lf 68725718605901) (lf 68725718605901)) (node (lf 9187586568371679461560) (lf 7231970454783723536440) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 598057) (lf 3326247) (lf 598057) (lf 598057)) (node (lf 130304812884133) (lf 125353251864672) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043708269824413548682) (lf 1116994970223018042) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407277777095) (lf 1022439175968505948) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456911) (lf 3490139) (lf 11879456911) (lf 11879456911)) (node (lf 31339638464533) (lf 12482936890) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412361) (lf 981897974907617358) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484269) (lf 7969687076654419230742) (lf 16980484269) (lf 16980484269))) (node (node (lf 50031738707979) (lf 12483338298) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911276699) (lf 783720899605282860) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 1135032458745249888) (lf 1777753) (lf 1777753)) (node (lf 8121131061) (lf 936852087324147772) (lf 8121131061) (lf 8121131061))) (node (node (lf 11745435815) (lf 981883683739484212) (lf 11745435815) (lf 11745435815)) (node (lf 55531042021443) (lf 981880382318870574) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690001999) (lf 124809335013468) (lf 53332690001999) (lf 53332690001999)) (node (lf 16980549853) (lf 8191327249606954909756) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1646761) (lf 3473717) (lf 1646761) (lf 1646761)) (node (lf 97318524510375) (lf 1144039658738401380) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793849541) (lf 1135009369001033786) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835916005) (lf 8117540246923703418892) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161191059) (lf 3457383) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 136353133035596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107586579) (lf 1035945568885194836) (lf 6107586579) (lf 6107586579)) (node (lf 17114718415) (lf 7010609507207108591638) (lf 17114718415) (lf 17114718415))) (node (node (lf 6375530511) (lf 15301927012) (lf 6375530511) (lf 6375530511)) (node (lf 8389107765) (lf 8412643133699505373228) (lf 8389107765) (lf 8389107765)) (node (lf 136354006220952) (lf 1130524462145044492) (lf 136354006220952) (lf 136354006220952)) (node (lf 8121147495) (lf 990900780410830918) (lf 8121147495) (lf 8121147495))) (node (node (lf 7046897705) (lf 1035930177802911802) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768226848774) (lf 1116988373153349678) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 122610245099727) (lf 1022418281623388198) (lf 122610245099727) (lf 122610245099727)) (lf 17114718399)))) (node (node (node (node (lf 1335435) (lf 3293449) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 1026933973664432206) (lf 11745452195) (lf 11745452195)) (node (lf 5973352521) (lf 963869282746941492) (lf 5973352521) (lf 5973352521)) (node (lf 843875) (lf 1044959920468590648) (lf 843875) (lf 843875))) (node (node (lf 9887797121270329483268) (lf 3293511) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 139649520484396) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 8043744298613848326220) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 6936804512115580141582) (lf 1958125) (lf 1958125))) (node (node (lf 5838675991) (lf 3424633) (lf 5838675991) (lf 5838675991)) (node (lf 1107989973884518550) (lf 119861129461846) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 52232775720983) (lf 981902372954128470) (lf 52232775720983) (lf 52232775720983)) (node (lf 958547) (lf 7969849208440028119066) (lf 958547) (lf 958547))) (node (node (lf 11476983971) (lf 981879285692973100) (lf 11476983971) (lf 11476983971)) (node (lf 4228341807) (lf 1116987273641721900) (lf 4228341807) (lf 4228341807)) (node (lf 120410684874907) (lf 1022435872601735188) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872496543862660726840) (lf 8117450188125295378468) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 188423) (lf 3359011) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 139647037456468) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107537483) (lf 9371864826031473524794) (lf 6107537483) (lf 6107537483)) (node (lf 130307497435301) (lf 1022435875957178438) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7600842263877932630150) (lf 3473749) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482931) (lf 113261777895476) (lf 1482931) (lf 1482931)) (node (lf 113813078204559) (lf 9372081008709192351820) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315693613) (lf 972865490375082004) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393367) (lf 3441023) (lf 12416393367) (lf 12416393367)) (node (lf 34638576115739) (lf 16912449632) (lf 34638576115739) (lf 34638576115739)) (node (lf 122609976631447) (lf 1035947767908532314) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 990888685782925360) (lf 2023603) (lf 2023603))) (node (node (lf 125906229502117) (lf 95666437881902) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926021652528) (lf 9150422825756193669166) (lf 175926021652528) (lf 175926021652528)) (node (lf 68725718556749) (lf 124806382223408) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007675) (lf 8560136028093227171896) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253511) (lf 3457325) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 136348368306272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458688525) (lf 963872581281824826) (lf 51132458688525) (lf 51132458688525)) (node (lf 9076870068535266394278) (lf 6936651388628737638412) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14026940557) (lf 3408225) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025196665124454420) (lf 125356808634426) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12396644407632502259728) (lf 1026933971449806926) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7449927759) (lf 846764700942696470) (lf 7449927759) (lf 7449927759))) (node (node (lf 119857170497674) (lf 13825531982) (lf 119857170497674) (lf 119857170497674)) (node (lf 9224227824150620029082) (lf 9371756731943835041836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769431) (lf 1144040757645852768) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852564565) (lf 1044938478381236284) (lf 7852564565) (lf 7852564565))) (node (node (lf 15503581351) (lf 1116991672560844852) (lf 15503581351) (lf 15503581351)) (node (lf 97926681079912863791333380) (lf 1135002771931168814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338127) (lf 127558583844968) (lf 6510338127) (lf 6510338127)) (node (lf 16980353213) (lf 8560262132181328658494) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1812045835) (lf 3391803) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 1135043454465704056) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 9372062984415078187066) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712016101) (lf 7969669057857863204878) (lf 16712016101) (lf 16712016101))) (node (node (lf 12013756563) (lf 3309929) (lf 12013756563) (lf 12013756563)) (node (lf 12416606375) (lf 117661569302606) (lf 12416606375) (lf 12416606375)) (node (lf 14698569923) (lf 119853210615892) (lf 14698569923) (lf 14698569923)) (node (lf 16040927441) (lf 7969840199041750106134) (lf 16040927441) (lf 16040927441))) (node (node (lf 1288081174635429902) (lf 16644087928) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 139100906021045) (lf 94564443127852) (lf 139100906021045) (lf 139100906021045)) (node (lf 1794139) (lf 1022407284896333838) (lf 1794139) (lf 1794139)) (node (lf 7986798679) (lf 999913477223727184) (lf 7986798679) (lf 7986798679))) (node (node (lf 15637749927) (lf 1144016568860000314) (lf 15637749927) (lf 15637749927)) (node (lf 118211393151171) (lf 9371981913024715604014) (lf 118211393151171) (lf 118211393151171)) (node (lf 1144036915530088654) (lf 1044959919260631078) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 17114833145))))))
set_option maxRecDepth 524288 in
private def p38427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x169c35b850109fe087410c8028a2c71b0c1bc87d2a2c30b3c16690daa2bf221c44a88d8a09b413446748c592422312457c8e5115d45760728078a2b7225444348f7921a23da8acc6e7016a0a8413951578806197249cc93910fa1fa63dd87e90e4e0d0a8aac8df0c29454e827892aa0b31efc1ca8153229a0d1434d9058a2a313d42e78582a29f1efc0a985d50b0d45361ca9000a297432c35b5149925e237a454c92b127622a285ac61f2169451e3bd86dd0fcd451606b80bca2871abc3a385a6a2830fc432850cd91c6433289fc207067544f62a2831ea27724ec445513989c6132a89bc379226b0a841de4ff98f8e3fd41b18ff9059a0b3c8705133903a01627fac7c70d6a08941138ff4a26313d42934815902a2162483c9070d3944be366912d889e4402895c6ef052944a63dc877d0fd543763e3874b059a0b3c86e85a8a24f13fc01451258f8e168c3a58364901f203c49650c38f7a10fc36090c2a247088435b512191160ef288fc93b119d43363de85870b0a1a4c86650498f8e056c22a904922391fb63dd87eca23b1f1c113815b06c5446e038911980ea061288bc4030311445637187eca2271ee4361837905421f4c1de9111925a24bc446510f8dda41f2471c7b9127224f440a880f1256234488748119022238a80cc7c72031443e2c385850d1a1c7c3e645778ab2149a2b9c57300ea15da886c7930aa9442e8548864a2131734883c7c707523fba882c7c707521ff2881c793063d154e42c82388a9b154c39e854ca2031bb435b50ff88a2113401450fd8f761f3487dd0bb21f31eec3bd86dd0fd143de10486868cab187c32a50f58c4e1bcc201878f0cc143ce22290c6a1e31d6c60d50ef83fe07e432250ed8c4e18ac0f04903902a240c34e50eb8d3a24ac49d8902a1d31b34842825d055a078246bc81111ad439e2f487bb21ca1f344958815119e24e481b50e58bd2110437187bb0e361c7c3f3904b0b05438e49788d0a1c3115486e50df8126056486ec4530051436e2258447005143663f3904ba096234286bc02502bd43563a690d381260f440808028a1a30e0436b825ca19f42e449f50cd8e4a1f9a865c6290c5600a2864c77d0bde1f9a452c90d1149431e36c907ca18b13cc2d98582a18724f440788d11272205449585b70f9a1c7c2c150c18f761fa285fc6250ed61b3c32250bd8c4a1b4c83e50bba15224e2853c7bb214d42e649088f4a16f08541384905920a1a7285ac3f10ca942ce0a98f16a16323dc48688c6a14f083c1cd82a10fde429c13850af89e214923f3c7bb0fcd42b6467893b114542ae46790a9927624aa435c90d10d5429e435890d128142960788116903b242c40e50a385961d3407e8318a1430f1c20342fb807207e40cc81c485e30bc439c82faa13f03840c640a7806a093c053509d89f2168a07bc0f701ea1d3284dc2c106b942663c9812aa12f0afc18c5095806e1da408d41898f22062229ac52d0a6a1d32849c07100da01948018578a12342447c384211ef54246211841f1f01423e01b814500f142360cc81c303821dbc17a508b8332070a844c049042e08640f05087a0fa1adc3e28166a10b07ec0fc825ca107372c2098dcc9fe312f41e68404833f0a1c1ac819f0451102e7f890810816102425983c709194206212842709193fc625e8ff0a0ff07d40f88f3504963c9283ec7c704361ada83dc6f320f3111435b4f2383ce07b4791507783d607c47915075809207f403c411381e6044a839c15d02be0d64838c59d0d6d41be0798145022541b610b86d920d7112435b45438a8614f43a65069809610ac03c5067a0c202a436c825ca0cb0d440ae506381b6060a830c035014d21164948844a0bf05240c5489d924e227282ec7b910fa221440a88111256235c2c285870e3e1a343ea505b816a05fa82cc72d0b111a2e34587d51256205443e890f06861a64397468b8d161a3c397834312262484440505781e2046282ac06d0ae9414e27885590a49414637d84d0a09f24ec43e504d92762372825c80f127911b626a843d08d941263a585a89fe73fcc2d4504789aa185a80bc61d0ec21afc80b504585820be2821c8cf09e60f6c40a88b90a2541062ac8612a07f1894321503d8f261d3281dc1a5053e08da81cc7c50892169a81bc7bb0dc611043f387250b0540d63e086d508921f8439b85a6912725141de88139026224a819c2c70e9940c67fd88dca05f1f4c3478342a05b06e403c502b8f8a13e42fb844f0b4140a63e284f90bee113c2d450278eba1b0c1bd87cea04b1f1c163835ca03f1eec812487f8f76407c40a892b202221fc407893d204b1fac3f6871b0d121f3a808c3450e424042811c93d204324bc43f501f8f7621f449c83450e4e1faa80ec5ab0c29406e15d8342a0330b1c110835ca02f06a431b5015864a0eea809c4d50c2540461a3868f0f9d403e3dd88cf11a22054407892b127a1f3434487e6a01b054c10a85850e5a0d2a805c7bb0dca083c3f4869d127a24164978904a013157c3bc90078eae0c943ce50058f7a13cc2da8582a0070f1c212876707d140063de8153068d3ffe15086e507360ee43f48ffd91163fee49d89389ff3169c3a583629fef16e42894ff58b4e3fce27f85010051062631386f503be19820c3c18700da06227f8c3cd08193fbe3c687fc9fdb175c21e83f10949) (ReplayFast.packedGroup 6 0x2122413c90b104d22d648588b4901724644054895923223f2429c91910a520be48c882e90c72254431483d912a20f21e2c8e50789232647288c89183239446048a791ca229a41dc8e5107523ae4868906832f24840cb48db9242247a43ac92110e922f649088bc9137248447548899112226a450c8891201225e44488a090e3236c47f485591b621c2427c8db10a9212e46d884a9013249c4044841924e213a397c9170e5d20fe48a872e9043243c397469d92121a721e2c8970789065e4208196903f20fc0cb40599042016240cc81f00b1205e40c8058901b205c02c400b901a002a405c80b0015487e1ed86bd0ebe11bc04b8263034a18da443c887112a25143f7521d8bda0e8c0a983450e5a1eec1a3869b0e4e1a543f788d1927a24bc468858aa22b1eec88a43438f7e0d0a1a5c7bf06950d163df834486931efc1a447cd8f721f323eac7b90fa91f4e3dc87d28fdf1eec3f745878f7a161a2c5c7bd0b15160e3de85828b0b1ef42c245898f7a162231ac61d0c6918de30e8636895b012c2565205808a48128a2c045228946ae31391aaa3e7138c8f9516b809645aa8b9c21722e5459e2fd9166a133011c84c40a781ba029a877c62521dd429601b90a4a143012c85050d184364342864c6e3219142763e2909ca1371f1c84d4ff180963fc2845c1f92115067e048819ea0df00dc8374113806e044a0f0c04903c110260258408881b012c20644078096101a202c04b08091ff63e187fc9fdf1f0c7f741c38072070a2d2c7c50b49168e3e285a286cb1f1c1b245a98f8a16a22d0c7c50b41169e3e285a6a06b170481a40ad806a02b2054c0350151068e31581a287a718a41e94119806e046208ac037022902fe02280be8187011406146618c4e198282bc03720ad04ae023812a8183011406040bb808a02ea05ec045017902ae01a80aa815f00d40574117806e045a08dc0370235191631286448cbf189c32f465d8c4e19720e0c0390381072601c81c8838b00e40e241c78072071a1f3c03b07cd0f9601d83e487d700ec1f543e980760fa21f6c03b07d90d763e3835c86bf1f1c1af43618f8e0d821b1c7c706c5409e3dc90268c8f189432346498c4a19223f0c7c10fc1481e02292068c871b1c32151c38d9a470a8a1c7c5228543b602490eca00700ec801521b86e648660a9905d20012026404800aa42f03447a4521581760234909c08f0d6d484602c810b105a20621e7c4090c520f3c3a6520b8e9a040c905520f8d62089c112874d241b13ec27e8028a4171ac435780952195115e1e88457003a140a904c6dd0ca5481e06c84b1240912b625683cd080d481604780bca40708841d38298a40301140248296a3b7189c0ef91daa3ff11242d483590d6d47f635f81a9046d47ee2f085ed1a85455e3c286ed0c4e19e48ab51f98c561ac40e2825ea3ef10f426a84a6a3df0cd48f7518f804211448c751f5829606328f9c6ed23e3111426651ef866601e28f6cf611d1a127c7b151eb9e2a3ba40b48e96a3d3005400b815ea393221c44a91c8a3cf3fec47351e58d7645263ac821512730e8449c492da29224b249cc6e510fb1ee449c4815902a21f28f1c7590d761f3e3dc87cea3c3189c8ed51df90ee217e486885ea27711048024865a27621928eecffd07751f463dc87d0a037085480d51db8cf21e0c8d551d984821ada8ebc1cb053e09c2854c4f50bca161249cc7cf215224e27e4cfc91fa122b648688aca3ab0e6c1cb89ae9f9318c47e451d3873a43ea8e8c5e50fcd473e49b91cd90260ee287dc7b921f61f3a8e0c1a92381472e15d82daa393251487c51c785b623b6476890d10ed47161c582f8a38700d401c82ad042e097a8e0c7610c3a1afc150820f06ea18d411b91bf91d6248442e51bd93c246de3b491b691eb0a8447a51bb8712098a8dbc03700720afc8db51b9927621928dbc33105ed46d60f28dfea32f465c02c51b384f60a041b251b180b2465c04f51af8dde08841d3829ca35b019403482b6a3571ba432f4f51807200ec7928f510c623d1a8d4d04f111541062dc904091eb083c13848cf919e24ec46e86128c87189432148ab91ea248445551a7858e0c5a321c7670cfe190a8d2c331071d468e48688eca3431f0c3e38281075d467e36e86509037246440d8058a2ff45fc02c519d85f60c6a8cdc7590d76187417b82f5034a0d9c31a87cf231323ac490893084fb09f40f04835924e20d2873c1492311244649789110e5d24a62d890e69197232c416c9291059466602c8099232f208c40c51958b6216dc2da8c928bc7178c2e785d10ba633522f1d19519ce178c69751958bca17a4667519399ae17bc68f51919a4a175c66e4ccd8bb217746664d079a0e464465a85b31a1d46462d685af1935341e6a18cad0b72341a8c7c40909a146360238049063d462e3b089139242244c39750b18efe14948588650916322c4411c929104546260708078a30f011c024831aa30b1f142e3518387aa144a8c0c5b5165d207602c881d119945fe40d8919116545f615a8078908f2464423517b94ea29dc03c517981b201e28bbc14d00f1058e3e287c702c3058c00e8160a2eb084c1b98346a2e70ab48b8c6ef053145be802875b0d1a1f328b6c34722be162a8b5c4f9079e10128b4c31f062e03e409f812aa2cf1f1437b844f0ffa1cf42d05165a286)) (q (ReplayFast.packedGroup 6 0x4e3a9c8c6c30fa54e3e3e382c10ed20d8c358874ca71b1f1c163903ca717051c08d538984360d829afc2c726bd4e1e1ce9114a70b0b3c1b1538381aa03029c0c6f303ba19829bfc6f30d6d4df6042815ea6f7022c0af537981a602ba9bbc1691d194dd643a82dca6e7216c4465371873202d47465159873245629b7c2c706314d3640886148aef15649a68576a6db1d443e8524d8eb649329b5c2c707520d7a9b4c5590c294d9e35e9312a6cb209c418536385760da41a25361897a15429afc3a726bb08841b2535b887e11ba9acc7750fd54d5e08085030042057a9aac77d0fd54d4e0ef831ea683054c9a048b1916202729a8c6c10fa54d3e07c812aa69b185446188dca6971c943498582a6930e6488953478732083c975524b8662492a9a2c943126a4d0e3f687eb0d121c6c3e6493b82a60e5449d534186da0e5496f493b86da24ea99ac8d911ae456c4a19334a67f0b04082832105e94cf6379933b8f1e100c32e533983521d8431a533782a64cd61d187ed0fd61a54393834aa6670e9499553318e4e1fba997c6bb0f994cb61b8890ca6571b943f6524b857e492a994c75b0fa14c9e15f833105e54c9610b8260a647085c14c53218ede1d3298fc0f906314c7610b86b6a637054c1a4531983520b6a98bc4f30b094c5637c83ab0ff94c4e1ed8636a62306fc17c530f8582483c84d530d88821b9c255530b86a61d32984d0ff0d6d494e3b79252a60f483c1b1529b8de64a6a982c6d126071dbc81f46978d2e160a97ac75d0d864bd2980c08300514bfe36187cca5fb156c29352fb8d82493a97cc76f25ef06fc32252f586f61f52979c2c106bd4bc647187eaa2d31b9c8b452ef8dce240a976c75d0fa14bae05a86e704e54ba6410892aa5cf01dc972c0730af947de05a86e723ed15de2788576a5c71d4491a52e18d6a098296fd05d06894b7603780730309068604881a10051452e0ad815906b2452a86ac7f70fe6435483e52db829615f496cc07103154b5e0c38f84a5ab0a841dc52d3a156161a968c2c105e94b3e1a8816084af095c35b526f89e249ba966c1bf0da61922965c75b246a4b2685588f2a58f1a343e652c586fe1f82961c36b04260d1a960c6fb0d6d4afe46d8880a57b13c428952bb8efa156495cc7eb256f40c430a52b584360d72959c2c10e994ac63ad8559255f1f44956c92d0c2945fe8bf84dca5570e743f552a991ae250c3f552a78d761d643e652a5811a030a951c21b21354a860439060a53f06cc12e529d89e6403a94dc403098d4a663ad877d0ab24a5e9468614a52b0f2c1f252878d860de43e7500f8eb616d480d900f0b0624f49435293a0461faa948c55f0c294a3e49883ef22e94a3646f88dd101e3fec945c7cd0d121f9a944cffb0b064a1e34987e6a50b468c319528387b61af43af84f10a2622fc45c91a3118618cc29292818cc60fbc32e527f91ae161293ed0bb0f9d49ee4608934a4f30f1c20252278b7a48d426a9227126949de3e79275a2a60d12939c9350f9949c6871858280b30f744448058a4df156c292526da14e132a472c8e5123549ae331879887c71b441f1903ea4d30c8417952478d9e491a92ac3db24a9499e04580baa4cb203c48e5263829a15f2930c7530cca1e6a92fc5b10ab2455680d9154a4bb051408b525b84420d72443c3a3110e487292cc08b0185495e33291b18d7a46c292ac5b3242a23ca929c1bf05e5494649e90e311e5493e85587d4a49b1b0c3ea501ba1c6203c80d4ff787b61564278875f1fed492e3b482f4a493048c41ac8351019491e3b5903ea48b022c05e524381f20572920c5af087e23fa91fc5af244548f68268614a47718cc91cc513246f230447752358b7a48ce36087cca46342ac3e8491789aa245a917c6c10b6e4894916d0ab0f9948ae06c80c0a453038c0c252279022184a912c4f50b6e488e21f8582a44313cc90dc4410b05485628988bd11a548263aa91ff8ac61e628fcc6c10b7a43f28d9c4f90b4146c61ed8632a33f1aec3ea519b8abe1e628c7c215069545d64628524a2df035c060516d8b6a406a8b4c20f11d5132635584c8a2cb0f1c20451638cca1e628a8c55b0f3123ce21f88f2a2831f1c8ff50e9805a46c2873c7b9233543163e29164a1631efc8b6500d873e4032345c7b90d1540be3dc902ea153084c90d50a7808a4852846c62523f141fe00a918ea0cf187c8585037a31a45a280dc7b922dd404602490e89fe71f147f94fff807242327f6c03520cd24ee3dc9010925f1eec7ff49278efe4502490c6e5214d102e025840a923f07dc83f49198bd240da48bc6df1fd9245630f9208921f1f1c8d9490d8f7e406a485c61f233d09f6024827c9213081c87349078f7642a2480c7bf22e923fe3de915091fb1ee48b148f38f7a43121a3c7bf068d18ce30e8632821700bc08546518c3e19420d6c031035906ae01881aa87bf00cc1ef43dd80660f7204ec02d013902660168098813700b404d409f805a027a091c03f0245073e02081ce83a301040e841cd80820732087c02f021d0f8601983e0835f00c40d741d38082074a086c02f02190fce02183f287eb010c1fa43f780860fda3f5c7bb0fd5194e30f865290b724bc42d48bb925e22ea474c92f11d1208649d8820903f24ec40f48e5927623ca461c93b118520e649d88388017242c00548499216) (q (ReplayFast.packedGroup 6 0x37a21f1c4e30d961114376864b07c6132c26391850c4a1d1c39d93a70e320c0c06b905f276f377c9dacdbd0c9e372a9d3c7f90f62082c3438305086215449d3848ca30b138c22286ed07c6132c26387f90c961b2c43287190f622e0e5c187c1100d41de0b081029707082c3d887f9008a4e5c35b808d051202ec1d7807100da034c18382fd069e0d64343833b09261dbc983874d0b1a180a432c0d70502468485343e38c96138c36584450dda0f8c28d9165091a21945c18795100a1ec4321871920ee461435b53b38f8a468430184cca0ef1114325851b22ca124406e8303040e18a431584091b2201d420793b30986062c1828dd31b9a36f46e48ddf20ee36ec6d28d7d008200cc3188133019620644388672a767192c28d844522ca124406e84cd01064ed25c1c6cb09c6111432583e30a36459424886ed276613340418b8310ca4ee49db820b08561a1c31286b727771f0c40353b98d96192c28d91650922020c3e086b70c52102421593b78e324ed614080baa7671b2c27184450c960f8c28d9165091a1fe49d3c807183b17043014bad9ac219946ac4b83888a1b2c27186ed00e201bc06980dd099a1c64485d3af0d0d219636584e3088a192c1f1851b22ca124424686ed0d62021c43284cd0ff222ec4858331100e2e0c830807127412e0e35886cb04861c6421593a092171b2c27184450c960f8c28d916509221bb45d6890b17061ec413c8718975b01bc03680dd06762e2e3d8871897071b2c27184450c960f8c28d916509221bb448587b10e32081c9d3490b8d96138c222864b07c6146c8b2848d0dda219426687f911761ac440393a1183a10ac38c48bb8fae1eb440348658d96138c222864b07c6146c8b284910d621acc37680d30512429a171d1650096082c21586870ede0b8a1f1c04b0c96111436584e30dda2e2c1f187190cc6082c21586870c4a4ebc266890b0f8620043f986b7011a0a24699876f10ca4594171c3cf05c61922432c305011a0a24699876f041a02c402583ef088a4e5c1c883210a9e42e42778bad044a066c10c87770c920f5405d80d3092616ac43287510f36248c48e88f7101e194434487cc90cb22ec5c18c5906d6219245dc7770eaa1e6c491891d11ee22ec32885130dc2158c5fc4865970621945ef4bad811a0a2410687c3088a4e5c1c883210e6e1d2c27c920d241e08645d652198d861d6c3e74bad816202ec06984930b5648649d98bad06da2d9a9d9c37906d631f290cd3b3175a2e7c5b38b970baa48629d9c86518022fdc5f78bbf1a7b175485448658dc20a841398865077134ce19d806d0175242e27186ed0d960f8c38c84450c962e2c215820b0d0e4ebc266862500964e5c18382fd12161f043b58d330d6e483c14483ae9217192c105842b0d0e0c14183839107de198c4858445275e13343129397064234f49da86b705124eca9dac64b0f8e1d0c2a791651a76319424687510eee0db42d5879b24ca1f429d9cd69075d42e6906854e9ad3023435982fd060e012c9cb80bb00da034c19d84910ede483c8b24d3d87220fbc48580b1009634f42a787430d6e08340468289241a300c10c8d6905422ec2485c77b21f2433c4854d698dc209cc434886b2172250432890f90eee35a29d7c625088a1fe4403876b27431f0418382fd0a8634ca1f1cb8b0c96138c3658445272e1bb438983e300e2035c06e8307099a124417e87f922ca0f1c403939f0f824e841f443e38e26192c36584e30dda4ebc1f153b1842a09ca9d7c4450f861fe43f984cd27470a049d1916509224eb604180baa2cb10948b253a3840e012c222939707fe0fec03c813f0a9e1cdc3a5874727424e8c9d5c3e909214ea646d893e87c72e2c40387c1040e1c4c02584e30d9611149cb86ed05fa3074197876d00f2109484084910fbe0f8c35b8279274f090c15b43e38d96138c2229397009601e4212849107c618ac3588d9105f2045400e80f320c20d8c9cdc2ad075d36760c881aa9b23092c0e14c1d85fa0c1c40387c10c96081c389829f09c61b2c22293970dda0e44190833b00ea05140a48d3307fe4e7c61087df27420fa424893a30c56071460e939b1b8535ee6c88d7b1b32367402080cb006645fa9cdcd8d05b236ea618cda305b237ca60ed39b186230b460e8c290cca158c72a53a586d20dd454553a38a861adc266824327314e8602586250c8a150c35b874d03361334046920c98430ffc3e08445092612343f0824f273213346108542a73f1f5c3b583e9091934ce3e0804b079e45943eb848c9717012c32584e30d9611149cb86ed07220c8440288030f621eb438c829f171634cc8f783fb1a7a4e6e87c894510260efa699c4450d96138c376807101ae037415884cd092245941e38d3297170cd427186ed0d961c64103804b088a4e5c5c583ff07f601e406b80dd056213342488d338a7a0ebc9c68c218c4a0fa25c5c3310c96138c37686cb0e32081c0258445272e0e44190939b17160ad48f790810b56308435d8b22984330843ac90fd165530866998c210eba43f25c5c29f0c9611141c89399099a102c2d58b8aa73740fc1f19164a7330a0406b82b697174e6c1bc939917222e2c9cec75921f94e6635d9398a737473c3e991e327331b0c5c54b5b86f20db41bb8b5aa72f00ec01a8490a72b1fb48188616a7270ddc3e8538f8f0e) (ReplayFast.packedGroup 6 0xa29f8c73d0f6d4fbe08e8318a7db047484b53eb8f0e0cc484b53e98eba0dc43e753e7a0621f9a9f2c1470ae94f8e9f08aa8a5ef1b4c97b530f8f8e4c3a9f0c5bb0eb61f32092c023003a049485c489981ee226207dc0fd01f61d329efc08301a64184054908101764f7622286fb27994f6e37a8294892f4f64406448f8d3e1aac248448b892e1a8c247447b891611ec35b4833859a08941b143dd88220f0c086883307b922660a18114912f212c44c48578c9e073a1fbc64f039e0fdc44b8856a0f30fa41f286d120f14f6642081cd04ce02ea31cc63908fe0f9a9ebc817105a0432384c6a50d6a124a37fc7090dfe1ada3dac7b5086e1a1c32487b50d8e1a1a41bc76f0c91133e44b88368993132426753d58de21ff242ac81910aa0aaa9e9c0730af54f46036857aa79701dc0398574a3e31bdc8f852d982964b649e553cf8d3e1aac2494b7da79e158c2af8b7ca79f2e042ac8b8ca79b1b6498e4833911220ca9e5c14b0af54f26827888b07754f1e078811497530afc5d453c58f221bd40ef865ea7871a8c35a825ca7831b5c3b687e088eb11d424286b6863b07bc018803f026244ca18ac31d0e7e0c529dfc0ff0e994ef6075810ca30b46147b453bb857e1d329dcc19d038920a60298057081e0fa41f2862d08b206b4414809ea767042c0008098a6cb01540298003000e4d929d7c6450ece15f29d5c0f302294e9e18683010e9920a64258828a6cb02649b2810c8c7b18f41f453a188fa0f92076c0ed02190276029805704d601f40e7809d104621429b9c085015119de2b983c722ca19dc1f452f1859600a28c2c1771dc1420604180d301791fa67fd904f0fd137f6446888b20423fec3f44d698e921cec18d4d4b8f7e34f4475888312821fa269ec7230e5634ce8608c7ba0460d0a60ec20103892ef610181c297531e1c18b4ba78b62174c97848bb8eb616ec3e8489581c2417a200c63d07d9002637684e30d9622ec38c87b100121f049dd42e3816e0eba004c4e30dda1b2c1828445112a131c02584cd00124e5c35b808d08020c1c1718493091a034c8b28dfd21710f8e1f18d0b0b62340a1f1c5bb0b6a34fa171c6ed09c6111444a84cd0d96002435b8289098e22ec38c87b104161004183808d060a0f8c69982e316cb13e42a743e38dda138c2228895099a1b2c00486b70512131c45d87190f62082c2008307011a0f8c1718d3287c716ac37684e30d96111444a84c7099a002435b808d060a012c9cb90b904321bb427186cb088a225426384cd11761c643d8820b0856002435b84010d0e35a4144820d0cc60f8c1d78391064220045d38b651aba2ff46a68d171752158c15085d51f652d9660e8bbd22262d9260ec36d0ea230743e84ba79a9631ec6b38ba71a7a356a81ac8db0f3535a614484451ad1100637684e3088a225426686cb00121adc144808d098e22ec38c842b080219d49d580d3017537f610c90609bf72d8c1bc8c769bd31de42af85cf0a4935ee9b983b8984346243194c1d926224ac46d904f0f3623e6393834291771bb42718445112a1334365800910c9225600486cb09c61bb444a871910ca138c37686cb112a1c643fc8009088a4e5c265804b11761eb43d3890b11f21f1c9d983af07f60ac48f748f98096081c22286b704f223e417e8543079d22ee27186ed0d96225438c80091176242e1838303235522ee10387f9088a201c3e086b704f223e49d788ba91f301c421282b70486124245dc4450ff2201c47c88bb274123e6222840b091a0ffc1f44895888a1b2c27186ed0f62082c44a84cb0856242c27184450dda2254265842b0f621c4c00484030802196432d88f897070514173833a91f3111437687f90d9623e41d787c70d6e0d3c1ac8807206a180a47cc4e3088a1bb4265804b0ff21b2c9cb82970446087c3598029059623e43a685010c0523e627186cb088a4e7c40348958dda130c44a8303116f1e4433048958f621fe400484e30d9611143768b828013111436584e30dda189c31287470e7600243d8820b0d0e10ac9d384c680130f8c27186cb0dda002438c404d8dca085443e40098c4a18a422280091bd212642228303001223e46fe82070c4a18ac22c80dd1b2230743ca88b720be377c020842303d619c444a88b31b9a1374027804d230922de6f08dfb1bfe36040f8841f019619c426e8871116d30763158625040e364406e844511f213343fc804b06064e5c22c8499100e30744848079025a30846f08dfb1bfe360401881f1083e00f48c24c218e6a081c313844511f213343fc88070e92307406e804b0e761d041e78c21090e4e5c03c812d0c5618946c88459093201046bd8d891c7639346f980cb0066106c0f2917e9af701042229397040e012c06e84cd0ff2201c60e8079084607ac6bd4c1d888a0fec60e90809af7081c22284cd0ff2189c403804b06061cec3a487410e6a116424c8075025a05140a483cf1842121c6bd802f1b9a46168bf80cb1af937f610386250c5611647238dfd1caa07ac2108d87019613744598853230a36446f693a3832207428c2c6250c5237a6248842507d123e639d87410c4e111426180d72745002618182070d621d2422293970932132c263804501ae0a049cc87f9075e499c1b183810492417c403879523de103c6ef8dbd03d619c447c889d10820744004819107e6)))) (q (q (ReplayFast.packedGroup 6 0x2aa433191fea20b424c375878b22094ade95b880115714adea02930f0fb24adc55083250eea2abc2f0933b156650748a3533ba56e2a841928775155e17843139433155a4e349bf8aa911a6158c46d933aa61f4adc5508775155e17843649407261e451c3f38ab30dc62a9c99e86630cea2ac447293f9150d4c3e49f88db256e2a843ba8aaf064a500295bcaaf0bc21b241bf876d0fc22aa42b192b7129a25448a3935915660e443c7930ea56f16ac95b8aaea8b716ec554541d927e236ca00d4012675424ea2d8ab921262aac2e68aa9283a2a84a2e8ab50eea2abc2b183252676246ca30cffb28bf0e749ac545d8b9a201455b8aaf06ee22eca18c92b1ff6451c559915728615076554945b1572424c55585cd0f8e0b04a2e8ab728be1e143b48aaf0b76507454388fd12563fec8a38ab30c4e1ba433c85430cb950763b4909315561e14160945b157217344a689510f8e0df4a0e9307268a053c46b924b219a03cc55684f9223a432c3a6545fa8b6201aa2ec2c11552516c8498aab0b9a25344a887c70d9220141bf876d155e2ad43f085630b565174559878f2866483c2e2907b0c095176a2d8ab90b9a4adc8a353ff8cca4ffaa2dd093155617342fc8aad155e20044018ab7156a2aa4a2cc5b10ac64552a2bc91b0f394bee3c38318a44b48942db92faa8ab49f43f3545191762aa2807c4f50efa403aa14c93d101e501ca1449278c3e249a849c51b0b9a424c5568603155e13d4a038801156e16c44018ab52522237c871880f258e160a849c51b28a2181c22786ed15721df455785cd129a25443e3839d030e1fac49e8943101e20448499455154a1b2c8a58aa9257616ac7fa91430d6d5156a039235156e201455a929128a716e45545093889e1bb42e69407129a25443e3944d1b8e424c5529235156e1b2440286b720fa2ad411380ad0abe4a4473484650c31424e6e3844f0dda146ca0387c70d96138c86386b7150e089c9438ab7100a170455a85a7092612342af835527be41847b287e12126132aa28caaf0b9a501c4a689510f8e1bac2fd8aa71002200c3fc8ab7156a061ca2687790abe489c55284490d965144a2994550b4e056c92c90cb218e1adc543835506f23b7c7a981751d1551565578ab50abe1de428d85cd0b56164455485730aee3d940b58f12a8a711240ac82cf06be169c1b38aa90b564ac2a28c4490a360474a28812b02b2169c55485ab0aed5146039806d027e05046e98f651e96431c1da82b71e79513e09e812aa89b1d2c2c6859b1fea0d92a25c7cd2156486aa24c5ad1551233e467921aa86b1e24a1a54478ef216c42af87cd24ca1e62a22c78d2065510e2fc87fca883432c81950dd8b52115486e543f89f2152aa1ec1b327f550ee201878f0a9547463be91d0a85350a43e654398b363fe2807d00f155150de3c39032a86713e4313938d0f1e50cc55c85f9286b0ea49ea5433955e1d9455a8aa90ac61db455094070eea0c943ce891b1ff64aaa9bfc78f155e25344a887c709de1d2c91f920f15522a942d686d526fd50c69c38aa6a0f7189c83d537f8c4e486c2c18aa708764dfaa17d221155950b61ea8632a0671f1c819542b9ff6451a87ec3210dba43f434786bb0d862ac4543942b156a0c9455082bf0ede06fc1798aa906ce0df455183970fd224ac45d8aaea85750ac331942f156243f43b386c70c8a1b0ca188a86a8570c843bd86dd280e50cc33f8ab10d7650ac8d18635285a0694169836706da2a84551876905820bcaa19d0fd0d721aec3618ab1150e1d9c3229431837e2aa45508377155e22ec4958ffb0bc2451aa17c665156a201455b86bb21fb501ca1683b1285243f2a16d40723a550ae499894123c60ec486053f98d7e0c940d493f8a80724fc46d9402a8532aa42dd8aaea677501c3ce48e5955e501c4008ab90eea507499d893f11b623949e0942a91cb2abc4008ab90eea507499d893f11b6501c3eb88e5280750043cc533ba18243e43f586db0dc62acc2ec8aa7155650a4388933a91cb2ae4a0e8775155e501c331940311ca1a2435e90c1156224fc32288db037e50ae550832528021e72a01c5ab155e2a942e08aa9155a158c2e992b726b123962d5941d0eea2abca0184d309aa2a9c3769429128620442f088e525222aaa472c4590b8a198c22785f72536131c55983ff07f619941f288e4a85343e43f58ab30b9a17642e98aab155a113c94d54038cc61dd455794030d261b6c36e86e315662a9ca1487eb0bb24cec555541d872e2a8c10d941ca853198c2d58941114a11ac1ea903f15620f6c55454038eea2abc1ce90c12806250aa13c8e90f31239681f8ab08ca31e644728650a8072044a015425924a508e40894218baa1852a0fd0c10d2a0d0a283c87511b6244c16e85070f39472e19291caa83b0e44812541b8f2e144aa0cd3a92181505e8d188d488df504c23754158c6611aca09c8a711dd504621883ec894b0fc486485ef128222b4252540f87e2419a8d4d1a9077150363e1878d2775502e1098342a80f501c554540984262a1aa03c75b156e1d54a02c8051569500e2d5861b2803158c55453ff928224fc8d188db0c6a1e6c934c1a524d14ff639f82f2a7f70b0482282f3028a045281ad035127d4fe631a879b11d323a448e5285a50a248a9fbc14b24514fd67fd90c0a7e7099413081b3043a) (q (ReplayFast.packedGroup 6 0x7841819322a92f005402e80a899831cec3a3854b0d4e1abc2638d8d1b9a372c6e994891982376aa4ac2eb1c9d524e1d98dbe9b03010401e8d80a923020c05f548fa1020a5aa46d48d1c22079c6ff548d83ea07ac6fa547f885251faa3ccdd31bb6183c6e65467829a10a42be4d8b9b3614846c5542f80de01b419d541d80ea01dc19d4cc1893a147466052e5827a060a64acc99192e199464a50a581e60462615c6311855420e31582fb038a01cc8528d68a06b10b4a414e598c4a189c105868700ea0cea727c6250c5650c271bcb3b0cca2ce2608c325158d212e425947907020e0c70d88011821386e70d866528cd386e3138b3a9c33413c4394c118c4a189c59d8b39158e2d0456e87770ea60e5c5edc325206a43e2425d4790f2a1894313884b17b610cc60892e50d0d33d65658665159130563188dc898231f7c1c186250c56212c5ed843328f21e542be8073038a05349c5862907d230546088da31c7651d467a8e5899ef010c01f8dac99eb14445604c118c5218941f48dc91b76390c3188ac897b7305442594790f2a0e0c312862b17b601d403b8435085a0cec0e2811b0fbe30446ef87971b812f6e42594790c4a18a41f48bdb0ac638dc3888563070618943158cf5038a1c5c72a8ded0c621ac431286d704be1f7c72785ad0a2225dc5978d9f2852450a67ac38300e6046c6cf87df0a22393a5edc6290c4a0fa460a86d70706212ca4094790d4e1ac467b806900e638642af8e1b1bbe1e5c67a8c191b92370483a820704060c146de8dbf1b76371c14a863104d22f6a70dc7111095386642594791c2e1c4472a4e178c4a189c58b8665162933de314862507d21e54313862b038a1a1c67b8e371bda39543188b1499ef157c31386250f2a1a1c6ef87971b8233d419d813f183133d6312862719ee199467a4c158dae0e0c425948128f21e5431286270c5618a4a1791f5031a01d4039813d0286071434387df07d23064608855f0ac633dc60a8cf50cca51d2608cc111ca9306639d87470c4e18a42a8854f0966101a608c6251c6e37b470c8d9f1c9e18c416b85111831212ea3c879507061894313862b0dae212ca179473283a47d40c6807500e6050c0e286870fbe1abc312862907d212346088e171c6e37b47238d9f1c9e118431885111929385e3cb8e1b0c22385a608ce591c9a184472a4c0f886e1a1a425d48d28f20e0c36b87df0f2a1894313822b1bae37343068ddb291e51fc8418dcb0086303c389948b0d0e36fc6dd807303c6082c0ff80d1006215ec6e08dbd0a6e06446d2813110320c9442581aa981f523c3ca86250c52377c6088dc107d237346eb86af091a37242308325181d3046353814d0676081c38c4c0f8c4a189c6088665181d523e6e68dd70f2a1abc312862b00ea01dc21b842f067607146ef848d1b9237046dd863108c20c94607548d8fbe51de6eb94771ba5522e312862b040a071291dc6bd07b648eaa44cdc90a1e374aa43c4b9210152162e784f50b09520e312862907d15206032806f01be0394846487190e22062a3fc6270c5214cc204547d92a6255403c547b929a254403c54798fbe0e041c1880510021abc3a3862716a62b345718b4b072e43e449e902126c6053c2d381531665461e39d8749230d51de3088dcca85300dca1454759be6368c16b8e1ea8e70194033818ca8e3051408d546f9c862b02a36c3a123922432a35c6250c5251a621783e8a85f50bc0a480650319519e3128b38a8cb1f8c302546381be13b2a2ec1e1063550ce2f985f5199d50c610181c4a3271f8c2f191929c8737046dd82d71b1936ce7218e530a4236caa17d41d20bd50a607980852195507603780e101b642321a2c8d922b60d12a0ac76b0fc14bde3b792f6903b20742b454038da640fa538c7970c6229c2a00c3c707d1152622784cc8a8315042a4874ca7cf06640e0532f81ba41826f4c4f51bd143f6166822506b9424e3248205207d403e36c8262929f0374072849092971e9c3d6874c8e1f158c3ba93e70c29195638787050d6d129635a8225224e16821fec3fd1556424c9978ab90be6129455b8aaf030e201455a855f0abb15cc7c244a5894a403c55644a5a80e4cbc55c839d07fa2aac3be85f30fd624f44079287150e2514409893f118a250447b88ad129e252ca1486890d1a1aec3608ab1154a189422490c70dd21bb45598aa721fa12941f889270caa12ac21081eb01962aa427885250aba21541df500f87fa2aac9978ab90be6403a86ec74b21b94f8e35a8225044e3fca9c3c0e123e94dfe0a7933b89ea162a997d093261f1bac88352f987b650521fec3fd155d4ade7fd91ff8bea4e1a1fec3fd1551441622485a087fb0ff455092b7156e44148b5c377117544168828ab90bc2501c498892b11b63fec8a38ab322d62ad43ba85630fce1e643718663267a2a9a8b5d10515721784a1843fda20a2ae42f092b7156e1f1c16091ff156a1e143b48aa90b764be4495911f1ff6451c55986270dd2455c33c865d0e9a2a9c1fe916b285d4be62dd9407265e4f8455886b90cfe4be28ffd1051572178495b8ab7280e1dd48ff880f25c62a94365930f0cc6500c8828ab90bc247fc4078775256e2adc3f3868927c54c3e8ff880f15524be6a0385bb27c24cbc3618ab125f22a1a8ffc775280e247449e87e7228e1b8c5598aa7267a) (ReplayFast.packedGroup 6 0x1d32a7cc545025553de1f294d90792131aa7ac6c70c8953ce2c08b1e87ef02f405d849904ce0fda9dfc101277d01f603e80c7013553c60c881cca9df11d405454ed802e003c0a3843300f1232e21480788ad70434465856aa9d7120405443e181be0f82a74c7ab0f4a03eaa73c4eb07cd539625b80bc84cb052c2be425b84b61a9413244cf8246133c1fa54e3803a4182a70c5910b8d537e21883e8a9bb10ac20454038382500c0e254db81b64182186c731061a0bd2990c2bf264153661e3842507c9535e24084eca9ab10bc2ba54d3819e118c04d54d180fe026aa67c78b0bfa5282a66c0fb0255532e18783130e99532604180d30151531e078812aa98b0c1c17e874c9fdb02147f653a181e64e82a61c769058214d2a60c00f002e01e2a5fc00d002a01e2424c849022952f607b8114a767208c9d954bb88d2026aa5cc06d00e215f284ac433096614cc2024849a12a03da423c043078601620d6c057045e4d940d6884710922094418809900020432a5bc20b0d0d14e629c91650f0615caa5ac2e724b941be173906ea967021c04486b6a96314dca54463d886218f29f3c1f927cd52be01083e4a7af00bc9eb54ad805e04dc20f93d6a9572b7c5648371168d52a60a0934ea94f034c83054a5806a036c03c48b18832032c231807d11621372258c4b109761adaa50c6f70ff94f061b48393121946563a887ce9a0f17f498a428587064f0213dcd07232a09ec2df8aee84f74654588423d84f60a1435b4235846a1a3c11e549f828214dc09554998322010440b8819108a213c0d582a10399074642781d0a78f14fc07e812aa75b130490253a1828e045282ac07120a946d627691978d96125205fc08d04f602fa87bc42d27410bb61769470a123097413180dd0151421635886250c5634d4054806f01ba071412e4db58a4236d283bd08504fa0c626ccc33128e1365e04590ca9b2b30c47174d358d6234d26adc5c50fc1233e27988ce911322246f28e1505b236520a4c805029134d6131891f04c134561988e4e99eb30ac6d2489d9b1a04dc6e943f3905622741f94c1da94a46d46f9484b81a64eb2339c039006a098a175c6b10e921894315873504c20974a149076835f01fc04c41498c4a189c0d782eb21ee052436b8735109619cc17586b10e9206bc1ef82f5123e098c06e91f51c8633d46ef491f8c4a18ac60e43df828e15f20d7c6290c4a1b5c39a884b0ce651a40a486b10e9218ac038807500ee06bc1ef826104ba02a40e2801d112f045417a43df886610dc03b86250c56446c6ef83df1b22527a1efcdc31b821d2439a82f31b760b4c67a41af8ce610cc2148437081e01dc31486250dae1cd4425946902921abc3a4862b08b2124468a82f5038a446c6e48dcb1c8636ec1e18ddf0456247c31881af112e0f7a68ac6290c4a1b5c39a884b0ce651a43578433092210dc03b81490d4e1d24315938b05e6364438c467382921b5c39a884b0fc21cec3a386250c4e18ac314822b0ce636641f4807100ea01dc207842d086210946cb827d07d61164243818d1b82374c6ef8dbd1b96465c3cb864f185634546ad85510ab234d26cbc6290c4a19cc1f586290c4a1b5c39a884b0fc219cc1f4807702921cec35887490c56121c13181c51b2e0bd283bc2f50389366635886250c52526c1304d97863230ae09d93c691cb0384450c143031919ce17581491096189c315871305661c5c15a82ad03c219cc0c6813d1ad122264448d9705a6363a444c2d505ae379a339c62b0c4e07843128dc11ba637246ef8dcd212236f409c803303ee1e5c02086731b2207146b582d1019e2136899887b065519ce6e18dc10e92189439a8dbb05e60b4c61542eb82921b5c42586b104c20bac125814320c5159e03981b902350bae36b86b1109609740a487350e92189431582f5038a01bc039818d049737046e183b71b7d052636b884b0d621894313822b0292092c388820b0d0e1c4c038840f086e10ac218941d04c209741758d990ace37346df8dd31b9636346de80d1026e010c0f3885504ce09ac9d68d7c8acf1d1c12586270c4a082c34387350dae212ca0e86b10e260974175826100e201ac03187e10e920c24a4c830301060d7483b424b8dae1ac442587350fc21a9c31286270c5652841259011210a3644a4c871901b2020c1f0c4830151092e36b86b110961cd43f0814929421a9c6de824b0e2e120c06f8dbf0152020c6be829704d6239455a424b8dae1ac442587350fc205246ef81eb0082528401a86a704561c646e6820704960ad42108dbb294e06446e48631035a210c426884510922104450888910620744339864f1b96012c6e480311b861894a5480790852374c59c85670ac6205c26d83e0a95304b40a2814d1b1a522416c810e99eb18943138cf51599529e3128629293552960f881eb1bc1528636b884b0d6205241308717294218ac36b884b0d62098c10186270292098415681e11c9e1c5c17586250c5208aca51845907d2103c21791979bbe35ac6c68dcd1b7a374c01680cf013e01040f58137232d528e312862907d5386e70d8b3ca9431abc248949ea76720b49d9549f8c4a189c6ef8d6b1b9a37242318af715eb2bd43328af2829305240c680e101b60982a4ec01d0229526e24383ea9b3300bc0198d98a0ef02a486585c120ed526635386270c56))) (q (ReplayFast.packedGroup 6 0x443e366844f221d49f637285f5016a54343f75279858e0d8a930c01f0046057a92fc01f0432424292ac863126d483e93e90c0a3ef4fa48a9932ca3970aec1b7940aa2ef1f1c983514b8f8e452a2b5c1370ad5211e2088846894b089c25242eb8d420baa8aac5ad22a944f63b093f8a1431b549cf50958b764ac2846c5d92575422e3e3920e879f012c1e7500d8f7e403232bc3690cad421603693aaa0f31d6c95e50758f8e530a80dc7752a0d3ffe3509084824b019c09247b584161ed2782c58d287134f63488d3c9e07173c92f48878bda221a780c75f24a93bfe350908c9dfb07e47ff41238266048a04ec42d0139121624184849df718949904ef988a6542a42bc1eb10ad3bd62da901a903f1ddc93046238bbe47da0cbc623032d1886311881e878b18841e24ef386fe547a09dc13b298d341e3c58d069b3b07946ce4ef18d42520269ac6a11a692ea61988ba8924f1b7c4934eef8f224e026c8c2011b2124563bd891484fb07ec13e4aa387fa2a8a207c0d3081d3b5604194a69d671094a004e7d81a6524272fc78927a936ae3b792cc9b53109493c44ad884e12b2428c425214120be01c908a90530ea4812419d858a067233bc88511ae1622333c7572395195e1c991a92781190615693248c7f456c49b87d08c77413c1a14639a2be0d222c0c6890d1e34ca29cc4370af912d60c481df227912ce103917688ff08040e042ed828a0bb2238c0df015d0bb617694bc824714840778122881f020c84086fb0175100601f813310350a3e0e09303038509963b38644839f088c1479212835b036425c924483431bb438c86a30999063e2188400821f1b3438c410d81ba542202ac0d724cd00060008ef9083a3c1420c805481db037c2419372817f0f241f2409d8076037c240807900360f9a04ad4fb2a75015e3c285548003000477d84171e0a104c02ac7111df900062078dab1b520f1c04a826500020f94a00848108fa11c423f8e5f1e02015476a80571d66143477f8539013a02fc32290030afa052c76f40bf878e012c01d80bf0c761adc3a693bf03410276a0087370a5e19dc322405584ca103c1e3800107ca11f47809401282a11c40a780551d66143477f90951e0616942c09505166901562078265078e0f942408e5f021a49e4850878f012a3bbc6d58da900aa3bfc211809d1e0901560a394bd28021dbc9c5400184ca025402a8053081e000476a810f1e0a108c77f818f1cbe01fca6c845908fe026c412882f01da3acc0a393af2801063e24094d8821f103c1e382650c7202fc6d58da9021e397c06f94b329d5043e207826500023b5404a8eef021a428404ec65b1de2064404e410d896612dc78181711cf9000631f8e5f00023acc02b94d8813f024c04886b680af103c1e382651b5236ac04a80571dfe108c7828639017e03cc777804b007611c435b80910052063c04ec7151de608bc1e3809510523bba02bc0f3078e012c01d814707ca500429c8575022e11c423f852f0ede19143a680bf058654d435b40018c7e397c04f8f0508463bfc25a8265012a3bbc025803b00aa014c02b840f1dbe052c000885129b211643208825105e0434087800705ae3bd448490751de63bc411781ad0cce02740e78e7d04ce499a320c07d013639f403d94e480030154029840f104620b4086810f00020b5c04c8ef5045e242477944b5878e099404a8eef01ca3bcc11793651051027e25a8265078e012c01d840f1b5636a405f809f0c721adc0488029044a057225ac26508e2536204fc40f078e099405f863f1cbe0254777803b1b5636a401194d908b2027c238847f0d6d02fe32b84b5080d027e025805500a654dc418882700fa027c73e822f01b212dc05f8ef28c7f0994042863d81be53aa132cefd083e3bfc20784211e0a3b7c3d78264833b0b0c0144095878e025477e84210c7a3c1204ad539078e012c01d840f1b5636a431f94d908fa3c0423894010c7a1904a0a8f0508463bfc84a85391e0641e493c90a10a5e16843a6819d012a00a49df8ed50b0254ee59a8b112a0b16ec59640959b5636a404a8e7d011a1adc37a922a812b36a46d58f0508463bfc29780b1012a024437486b6812b541404a86ad0cbe4c849f35079878e18f478284231dfe4254781840f0a725004320804b007636ac6d484b5096e41e473e819b2a7a00a4048953aaa7b36ac6d493bf2a7705c476a463f88fe18fc1f35539878e103c1f2863d09023c142108efcaa6f03b40868ed501d254d60488028aa6712e406c84ecaa631bb4222952f8d961adaa96cff32a57056401455298d8210fc2db846aa5671f1c95955278d9611148f99525847a548e06b90a6a57b16fc95e5521887a11aa9e8c427080d0a6e03893d085270a6c3568292a82b1b3ca0a551fa1361db435287e0aa3b25143f655118b4a169c27c8606890b1f142428085228652caa80d501091904f609e9511025614042d0551b8f261542a8cc1b50345545e8659003078e1d341668028aa2b468c31b550daa1a05faa89d0310c31544609e93c7269e169aa87c4f90bf21682a86c83b1285542e010802509fe05742d35509810a4182a7dd4fb0b5a16c458d55078ea25152a82c0a3043a0252a81cb130b7e2bc2a80c6d920c2122aa7fc6e90cb953f63748718a0cf199483354fb967e16d458953bd825e4ef284cd099278e) (q (ReplayFast.packedGroup 6 0xa143b6837f05821f843529506ac8f0a8432b56458756496ab16c5ad2c59590e378865cac8316b42ea942102a6237cb1fd0e3262d4c7636b8149263958f61c98369064a4f249e0563b8ed61b3c324563984260dac1ca8676ac6f248c3cc5585807600e432441b7836e5612b1ac3ab298558ce3c5854aa09b508482688f2ac6305c47a18e9f2c5f0354853562d8ba24882b15c5cd2b21460e3aa88bd11b61e843ce86630e4a460c81f4f0189e63c02931d41d24c54bf627892fcac47085c99191452102588ab14c6a30b51589e8a281db21bd589611086ef055a48048e187c5074e4d7c14a815b02b2076c86590df2579588e0cc825eac431124249561f9262587645e8512ac3716fc57d56199262236caaa55618d864a1c150820f2ac224cab0bc7990a1618caa0dd1b107b6506a81dc67527891916363871920761912b0ac55b22a2579eaf38512ab2b06fc41b95952621029622286ed0d96131c8f98eb3014a1242b09c7932115584676a84caac1f1cd43128896814b028c05280baac1b52cc056560ba1564a9ab04c2c32c0f1abc3a655f7874e57dc9af55dd86da5772162c21b071d0b0e16182c4ac0b06743a656038d321cac1a15601889e1692affc153166d57f60d98028abf704740e5831eabf330ac9f555f782b2056c3c382c7231a46dc3b4833127d62ea48659033185613fc17b8199005157d63c3876906621edaaf9c36506c20b041c7531fa63e057aaf8c5b5262d551e2da9546a7e31cdc9f855efabd63d9aa20c1590b365102af6c5b5166d57ae1a88f5aabd30f6ca9055e78cc60f5481f55e58f061972af1c7390e7e1edaaf0c2e50711577e2da875b2bbb1f4482c892aabb7198c9e255d9829e4b0a82cd04f223e0db42da9058abaf01240258660abab1ad412f55d38b6a5732ae8c3d50c8d573e1929554ab9b17ac91055cb864a5712ae4c14f26bd2d66ac88b58a5d70e6497555c7829e55b2ae2c3990771570e0cc81e0ab83491414c55bf8f1650faadec3a92545552e1ea954aab770ed47b355b9805e00cc28b5563858e558aadbc3a92a7920a610d8828ab6b054cab5548185925202ad9d15f26c556c6111821f005156be9df815ca46f48dc31b53278ed24c9aad6c1050a2956ae1c98215068d56a62878f82ab4f1afc31955a5a8264d6a41fc513118220fa77ecefd05e1568e27c874ca6b716cc9ad51518eaa4542ad0c21306d208dc8ef8666aaab1d54aaa559f8df6113c35b559d86d2199aacdd11f209e4162accc3e90915565e0ef83169fcf3f9c2318e76ab2b0f5408285169ebf0edc7af51518ef24542ab0c85f047118e631c8ecca3530dac8d491caa73f072c19083169f830b0c9cf45078eaa141a766c5b32ac13b267e08ec91d994e7e10c939eaa771a8c35a826282cf54ec0b35593807200d412d55918df20eb47f7558f82a62cd233bc4f302a616cc21f86772001561641b95850c8956361b58a9cab170084012815cab1336ac97b8efb0796561297ec77925f9561e6d592f72b0b10c41f25583888a124aac0d3bf02cd4c463b79310aaff0ecc7b3506b8d9641aaaacc5b32ab155f63c791aaaaf701cc03682b6aaf33d04784816d1db555de36288eaaaeb081c15b4ee38366098a747ce8f02ee3b8aab9cee702ee3a52ab8ce8b1dbe05dc7ae4fc19d9a14342888fc09d973a5c77481771f113b26764850b1d9555be7a78edd02ee3a2273cceb11d8605dc73c556d84360b041be8362a5470df4951556b89e617ac220858aaad308841b05567a7c643741b155658dee441aab1c3a906ca1ab4883448988f2122435b535d87564d72aacc75f07b65564ab0c4f32ac1487e8d188a5243d558621f8588aabf52cc0544ec79d8e3ee42878fb6aabb086c93c555ba12202141315559a82e18daaabc0dd015d541ea83836287930f241f541b7836e00a280cc3a72031435e01090d6aaab1de42ad879caaa7051c08b41fd83fa0782aa8c6f9220d553e06f9508aa9b30ac17b554b89a6122a936c6ad0d621ad49365549828204aa9edc1df27b54d4e3c893529f8b3d2c1da8f3c9d9b3f14766850f1f85551e2798588aa8b0f442815125a24a1ad42d255438e960d4c2d351278f8e0d943a693bf02b6449a8a2c295228a0a72aa0c1db052d54fe05e8292a1df43bc0f0553da04a1ab47f7553b8042140aa9cd3e321ba0d92849c64921260702a9bc2c726be13e40ad84ff206e076c0145129873a17cc89455358d961bb422291f3098e3b547598490aa3f0e742f687eaaa1b111436591f31daa124aa85c39d0bda1fb2938d1d109ea1794938893caa0f498444b53fb810a02b25dec36b151d225e160889701e641145de82f4912f0b049fd81c300e6080c44b51d78dd21c648eb91aaa7fb1cc49fe529f84324a7aa82c2bf03665202a75c1df25760c7c18b802529cb04fc09554c783be1e449e283170cc60c843cd54c38442426aa53d259018602341b1549188921b2c8a55481843e076c0d154398d761d6431a50e188921692162c74b058a43842d4540188aa00a29fcc4ff08a616829eac449218d4ebe21f85b725a64a9a9cfc1b303454e0610d825ca6cb498441953218ea61d6468c530786ea0a8410791fca6070dd4547463b92561a5431d52cd8436409295ec2170d9a1ada858c5ed02a61fb43f586950d261c9485852bb83124f14958c42b0809) (ReplayFast.packedGroup 6 0x1dd43f5893d20421f04377969f0892170498e96112a22053cb4e561189c65844b37569f8eea5a7c56e56af9a5a4a1c5c44e1bad360e743c98e1b09f25a24b5884490b82169c2d085cd2d361dd43f5893f11b65abc81586d5236a5acab5ac6250ed640cab59c15902b61b543ba84490f8a2b1c4b983252882432c3b5969316725aac40f93d50dd22ceab58d69b2d4e5abe70d84f908925a242e085a7029e16842e686d52d361dd4142876d0fc20dfc1ce96ad8fd624f4810969dad3a2b729c9cb3f27262b1ab52cb3f254e2ce2b50c7770dbe5a92b1fc7c50dde41b270dd69b2c7e1dd4b5096890daa2cb456383252d5a0e04b558ac7064a1f049af814f09e61dd43aa87950bda547c49f893d11b6438c3cd858b0876386cb4956ad858e40643e0951f127a438cb55821b02920d8ca98814f2ad62c0ab55c3fd152a5aa61ba892e9af70c946bd563f8eea5a84b448b2d0daa1db41bf87e10b560b1c3c9896f12e617b4a8f9177127a053cb1f4d7b86ea4c1c1508d7aad435a84b4d96a795ba34f4563541fa096486a69ec3970eea1eec69e472f8d321cbc489915b127e507a69ec32505760da4b5385070d331a6469e56a786d20c941cb888f07755a8e8e58ba2ad430af4b4486d50eda5a84b5156a58cca194ab51cb410eea2b745968aaf0dca17b40a98887266a0d9c98b85ab0fc15a86b4482bd16822b741ca87750dde5a7e59684f30f8217b4a8f8153266a162c49e843b20424c74b4ed2c315295a2eb458c7907362ee2b4dc2bd16815a66b4c85f50bda335ab4ccd450bd6339a31fc63f12195a5e1b68369184d5a56b4a8c2706ea2e82b4ac37706f22d72b49c6ef22455a462f6929cad1f1bbc95e568d8a9e153427d8406ad170e5c1c98bfaad130af429cc795100d049e0938538ad0b0db41b58ba0ad071f0c37c9122ad03056c0ac90caab97572c5b1567f87322ee2b30c09f2b5d4aeeac885fb257558663e186f920d9574e2ad8be0aac313a41f4515986d22b1a885d5ab26c62eca193cb89064e442c943496d86ee2b1a15ec801057a2cfa052c4e301490af615e956108921bacae9883112d90b16162836492db2b1c5908add06ee0c94aaa891d101e409c8f18a95217a2ce2418c755158e2c8419284f10ef25554b3f891c864f333c5c4915917c10af6ae995610dd61d544b7897316420af456e832712624a1c54a92a3292255b2193c77909e21e3488383a92bb90af6ae98b210ef2156c278897112da061c3ca857305a21d541b683952c3216ac34587d1057a24c449b9661117a236c40988310a2655548a8841d064e0ca489983bd1eca0a941d68aaeac33574c59087550f1a0db419e897312de558422486cb0dd61f0cb0c928723c62a5459c90c50c4a3bec04f850102b958663c6877909e2112437587c30f2a24c449588db209e454470d906b041a0d1c0a785a50b9a1fe49f655d3aac211242fc84f90b52053c375878b0ffa543c2d5875512de25cca488add06da1f44495904f2b565644557556190025a0cab08b2d29f61d545638b2106ee0c94b0c87d0aac32004b418b2d29f65584375875515ba2b1c1bb87d11256447cae99681220d5a0eb418801030e2cb4a7d9684ad0f0d5435b56858f2a15cc40085c71642156c7c1568390022cb4a7d96831256447cae996811002171cb338b032a1b138ca86568391fa599c54a56818bfa2c0aab0c801067a55841c4836d067a171c0b08095165a054c78e562bac564c5aaeec5cd27d9558619e8801012a2cb4b3395dd2ac22a52b3fd0210f7e0da415d83952c062442b3ec6750e3159ee192932d2aaa2f82ae7cb892b9e2d7274fc0b51d3d59e61b38377180e20a45ae5677872a413c82c8c23265a2fa260fc7950ae6472c7e6855b183d57163c68755250e24dc409893111b623141bc95cb058e441c1d485cd2cee17f4b3c95552b8a2f82b3cc321064a0c646118c1f023a156c3bc9130acef1d549438937102624ac88f83792cee0c94b3c95c585425712b3ccbe92ba62f3ab3bcc232ba6304aae5cbb9180e0a84ae5514d8eaa4a1c495904f06f24532b3acc5f2b9e301a8a6c213229a0e548e58c22ace7156c7e65671816a17c475653ed91b623142ad93ecab630e541a3539789fe1404ad886b6a36b01ac01d803500ca46d49cb53eda7da5552b37c6cb09c6560ab30c8db117a1d5428a879d0652042a9f6c32127da149aaeec7552cc257745b1566191fa24ac827911f12620de4ac8878d075a173480292210d3659848a68c5f299e311ab30c8db118a156c3bc9660aac31d54943892b20b21d549438937102624ac88f8931117a24cc42f91a30d860de415f84f30d962ee4ae982a1041e55846238399077208dc04b8321034a598c1ea85130a2e1e5c08295a705ee1dbc638566d87de0fc40c48d5cacd70e547e75669a50e1f343608b6caccf20043aa8095167e2cb4ade95dd15b959963aa86c10f9a24ac88f8ecd029e55b482c8adcacc7138c2228490acc344c4aaa9657823a595ab2fc42d07d959761ed8c70acb7054c766561f987231c4b2c83db2c3d596663b92a718e14b361c092ccacaf0c8484b56558b5a174491ed23d2c5958d61bf963485db0bcc17682f8ab03027cac0565388f60982b28c2c707520e0495a564f830e3e0ab26c5632c81592e2d6923d262d541e1bf94152a0d59261b58a94aa0f))))) (q (q (q (ReplayFast.packedGroup 6 0x472a432c78b28850c9e5d683270a930e54b3f43c98bf21bac7f74327975a2db46fd86770eaa14e419383c90f7216fc3609233126624c4495893711b6413c40995cb0a9259ecae79113176515262fc84f92c06442c0a790290b5210ec2a48b5d27822d5a2a4c213239623ac5d986e718250f2663b8ba117f23eec6134327857e37ec15e87550f2a1e341e4832710d215cc2a48b6318ee317c5dc86c5246613c42ad820f054224ccb0f8fab10be1fdc3b787130e2e19122a4c7950ae60af42a48b890ab6154e2e58fd48a931fe43ca85730cee0af43aa85532cd25abc5fc855b05423f5c7138fab0fee17c4386871710ca1524672455384261efc4998931125624dc46d904f1026580c9618343029e1cb42a9955507720a845f04553917a217c362867706420bc45cd87370ede16a45fa843b089e154a5cdc75505e60bd40d28105046e145415095d290d31e3419383c91bf619dc3e284f91df621a45b18bb918e2596436282a1126224dc17891cc90d31e3433b87c509f23bec2fc82bd0eaa2e6c5d08bf91aae1b141ed88691136236c17891b1103e198c6ae9643121653647db48698542084c434888125d64b0c6728c07829e40a2178c32107b61d5444d88bd262646c40d2879705e2041428c4b9b8eaa1b049198933126224ac49b88bd209e204c1dd91a30eaa301c5cd8b57283608543968342980f580c8d187bf0cee13e43aa821325860d0c0a7872d205216a4a0d843b17ea154e8b48cde864f37ec33b87550f2a1bac3fe85fb0bf215cc7e6855b1a5a317c5c48213064d0f266fd8677057a1e542d585bf18ee2e845fc87bf04260a842a983c90ae634b42ad8e271f561fdc3fc870d0e2e21942a4967119c90f265fc878d0f8a13e4815950f1df6339422a8d57079202d406183db1d45154e36285ab1c42459c7d38ce50e2e10f43738fcb120611942a94bad96da1d545d68c070b7e48cc49888db183e31cc33b95910bf20e54b3a4c1f983e31ce1ca8c78983f0afc1c886770f1a56442e685fb0bf253ac1ca8c7318be1ddc27893ec980f0e5463b4bad96da37ec33b8755194216fc91989311256236c8278bad180e307c1d696a318f1307e6fd86770f2a201cac885f92cea307cae74c079852301c5ae9591075a17e460f4bad8eaa2db433b8dfb194216fc919892b209e24c446d893323463bf4aaa8bad23621e6c3938fcf075a31e4a058ba29f9f1e547e78fd1100e397c33a85f91a4d2eb63e287950cc64f147e783ad1a5e357c27c87931df62eb27e7c7c50f2a3f3c403878d2b2217e42c68d291df6599640f8d269dfb19dc3ca83211dfa0eb44034efd857e201c3c69591062e425c2fc813b1df932863ca8d632b220eb42fc85732ce634b25b6cdfb057a1d5461c8cb7196a2db49438937102632845e38393226d328633b82bd0f2a56441d685f90ae632842ad83951f99591e08e854eab8b1714142559587364e5a33bc6770eea2cb49c993aca4d30a844979269046d4e4ea8f85ed24a14b26b588a948cef2d0440092c90cee571410d93ad2b2a0af413d8755058e0ea41b2814f165a3b3446b89352725571696493ad2b2a0e3a9a3c2a1268d565615e827b0cee0df459682bd0eaa5714ab185cd2b2a23ca964d2c91681530e36487e0a59320049d68677057a1e5413d92c9100e530c59682bd0eaa40649b58829029e5992a61c2bd0b8609ec33b83a910525a547e752c9a75a4b2433b82c107220d7c0a792a329860af413d87552c8e599676688d7126a59a41cc8bf8ac8f0e645f452c98f2a201c96482bd04f64eb433b875526d620a4ae2c14f1d9a565646b89352cd22cfa964c677057a170c13d8d451a860ea441496ab1f9d19de33b8adca1b343644794c238da6565233bc6772d4e308c96493ad07062a54b1c8b2c9ab719d499e4c238cee4b249d68c2309e616cc99a4c23857a34f46ad8c2288df1af41ed86c90f821bbc156931d042e10ec9e18261034a025c2379312a75b0af45784d5b8eda1b246ad533582a617b499a8584a59319dc95ec795229b1f8c4034d1f8be6347a33bc67716813eee19296468cef200433b4e2991ae23ca33bc67716820e24b33838a8cef1e5440396650cee5a54b4b822b2cf231da33bc2bd04f6170c3ca914d1c5219dc60383251f7650bc82f8f5a8cef0af413d92bd196a350c5fc8215072619da95ec7550fa259dc4954e298d9a1bac71487c32b220eb495e8217055a45cc13080d32759453637592c92cd6453463b95c516c5453619282bd229a591c1c98b6d17421b048fb514d97f245345ab566b984e301c8a68b5ca5930af413d87552b221734b358c7718ce30e49649668acd70af413d85c3075a59aab32d6b71bf60af413d8af1167e59945964dfbad0a37eab5bc2bd0b8609ecb59c1871eb525b64b68b3ead630de459f56ab86f22e4ab4fc5c10fc11a5e48990e30d2d5a7637684e30e311cbe3dd872ead371dd456383252d555a261f78188a553179495489069bfb59245578a95042a1b941508dfd07794e5e37290c09c37450c9cb85a698231e448d542bd9c360af4b4d8b210eea0e742f987eb127e236c6089554857b5a2436a87951c3615cc15e876d030e5a6cb4e837f0fc217043018b210be6156c7c2569d9642156c27882bd073a1dd40c387950ae617cc3f5893f118a14941f7969d075e3d92b4ec2bd073a) (q (ReplayFast.packedGroup 6 0x1b34b1290871d4638c21e4cadd08de0f244184bb387922b1a237c46f15b92e6e2df92328a7317e4ac8450785f60a5a237c3c922b211bc7e5846f0a0e1e4c33b84f907920c9c29c814917362ecc69e8b40976713e43e28bb3185208543728775218224f4810910b0686053c15c90290e9a304c3b58d4b0d7a30925cdcb9b064e19dc0a487c5042e1bbc15691c3263a48042298455178e1f643a64bc785924bc25cdc677064e0f24333c1490dae1f1410b959f0dde0ab498e920104ba098433382fb291d199e0a486d70f8a1dac0da874d059637f229cc79508de201a283c3c9057a32dc69e8c0c88df0f248ac83950792141c1c4846e8a0f1f8c60f446f8cee0f2415e87950b96419c3b883270d9a1bac3aa82bd0cee0f242fc959108de1e543df87c50c4a14e42ab926317362f1c19282bb1f7a384c61393c1110222f443a88db0a0e199c3d08725034a198cae88512984f2fe4360963124ed2f1e3df8bb3184e085491986c11256413c8859603029e35ec814843b25de304a5cdc3c90cee16ac2df902b213a309c5fc8ce524b20c9474f45398eaa0af433b8327079217e4ac8846f0f26349c27c96330a9e012ca6c830502520c3c82b8ec7064a276461385bf246624ac827910b029e35ec35a845308aa37f40da8e2088df303465a8bc7064a243432b888122b60a7c43a89370cce1f440d285ab2786543a1e4c3270cee1f1415e82bf0a721db436b8149050a0e0c1e4821b254655b488e81590b2a165c84394c50e060bd4130908526e50f2615e83270a720e0c33b8b9b07920a142d5814918e61d5459c8af107b611bcb45875516822abc59087750dca13c42ad90c12c3a24fa5cdc2bf2b0e494c9888025065e045229cc3c90a71242e95e8adc8a930e5c43f43c990020c9cade83c90cee1f1415e878d2b1215245cd8b3e8a930af49d68be10cee061c2e587c5064e1e34ac487551df215241f587d11aae0f6c7b745499266468c15e93ad17c21e542e583c90ae619dc3e283270f1a562415f87551df20fac6508549199e349c59c83db23623f8433187970cca156c7e1890b1a51333e15e85cb0cee1f14193878d2b121fe46588fd899431e34ac883ad257617342fd8cce97370af45cd875506da16fc62f84f10ab6587a5cdcc3906da32d232dc6cd2b220eb410b82ad22e617ec840826087930c9c33b84f9079205245cd43c98cee17e4ac884f9057a0c9c3c682bf0f2a172c65083c92056543c84e93f907221fdc35a8455029e057400781291fae1554a3384290636101c2be865b00da13b4087829f155e2b7493492bd86da2cfa934d5ab209e44828e6c0d924cd0fb6a0883ed085a1c62178c6bd05e13f5e2fc84f90f1a0afcadf854f1c42012c09495fc9bfb1ad422984550ce600a2193ca950f2a49a41938dfd071e1f748e68573070a19dc3e28b4116425a6c7eb855b04420e9c9af86ef0c4a1adc1ce85f30b3a3f72934c3271bfa20041c751cd8cee0c9c6fe838f239a0e127ebc7752d362b1c59c913d0cca198c7eb51cd8f2613e416387df0fb24e348a1835102b605648c6896f219546a63c5874ca0cf1f143c585f92a1e427435784552b5d37f61938dfd06fe1e5454a914d1bfa0c9c1bf90670eaa2cfc5a08b21250e1e341d484f10ef224c4aee8d26a0cf19dc3ca8ca1100d3f5e9e28b3a9bfb0c9c1c587df1bf932c66588af09bfb3f5c1ce906715ba37f40a78a952586456c4a28b210be64d626fecadd152a0e741938367057a084c57886c51a960e74193838b0fba19dc3e2896f12e62c0c6fe844f0df6386a833cfd7073a1dd4193838b0cee13e463986af228616840a785cd2d593f5e5a0832710020e2a7ead15312013f4619287752d513f3e3628d4a9f970e541ce8c789f7700ec01b8ec89f6f02d41cc8ea4836f56140db4bf597ea59c466f4d278dd61ff2667c7551f6e16fc9198933126223dc46288db199e0c84aaa96651a51333e18c8317023a072c97e8ccf1a525a846934fb79a5a33946ae8d5709e2156cb3686df20cd38862fc84f90f1a56fc2a7804b02520c440d180289af713e42fc85a897c3540c59f4327864e19dc7108be11af62a5433b90190eaa0dd45908ac7155e25bc4b984f10ab61de43b68fab1682530c372839b0b56430449f88bd11b6145499f95549f570b1c88e936b07521e34a20953c9af735ec563837515292f8654a8e2110022d041ce8327058e38844008be116821dd480c93ad0d8a5a6c3b68aaf164217cc10792690fd63fec42c4be19c4220045a0839d0cee0c9c7108d7b09f21e4cb5a880120325a6c5f04d7b858e31cc31586b12c1e0d8a5f0c677057a2fec5f08d591af630a2710d2c91c413bf63ba95949c430c9c3ca8e21100d3bee2e5902a9c4340641d48e211d470e645574e21830e3d4a650c3a907910c9e56e9649064e2a52639c7c509f21e4c6504327864e1e542b981871642156c7ac4c71807200dc17c432798e21d5415e86770f8a0c9c1cb8d3d09f21e4c6398e211d45352e371843d1a953a8eb5383269c431f1477d8ca10c520fac7118cb187b62ce2650c76d277531ce3ba8c0d0eda0afc77d874d1962189c35f8cb327fe43e2638d2bd064f0c9c60fc80116812f863e284f90f2632dc3b682bf1df61d346ac862907b60fac7114bad864a46a25cdc76d28192db637c886496bb17eca504869a09e) (ReplayFast.packedGroup 6 0x57f637593ef0ede1d3c39a8a970d9a443cb5b95fd16095ade5798a97089241f2634d3ef0ede31a42dd8399222656f45ca52b98d96598a5ddc2bd17762fae3b4876d100d2f8e2f092b897772eec3b78b429777158c9f7876f0eda1cc43bb96b70dd65ae46938bbb0baa176c2ef8beb17c6309c5e856b98ac616ec3a785cd17765ae4190879d269a24925ddc5bb07522eecb5dc36d255a22eab5cc5cd0b761ce43988319023a5ae45f588650aee2f8ab5cc5cd28b15ade2b193ef0b7656442e692ad27de1dbc3a787390fa20d9c1b6964515bd309e81585cb184e421ab2bd4910b95149e3a78731118a236c29396570f395ad6aca90232b5517a637185e90fcd5a6e220969aa7df1dbc3b68b4690e34fbc0be467190e219c295cc39d25715ac6479941726cd5abe2d69420a52f16ec3ad85630eea4a5ab56c08b24855aae2ed9368a08f177c82356a98bb64252b53d2e30abe4ab2b51c44f0bf61682939c7850f6d48b636085af0e4a1c6c916923ea3bb16bc86193450fd6235c39293fea19b1d643e6892d0c2d2e9e1ce91dd26b1238e47190cd174e1fb446b871b0d1249cab50c5f522295a7e19287570f355a6e3719270a08313542eb9040ad2f1e1c3db56958eea1f9ab49c5d325395a2e2e996858fda3bd449e567fa1765652b3ec4491af559ee38c86c9100d59e61ce8ae6acef093c086567581ae548c37680c0896710bc01d804501ae12ca942c81f0cca4a12ad2d1b107b65692b39c4d30c3159c622284e30919434605693fb044e0d8a848c21b02920e0436487c721a24244131966d8e0652ca960c221258159aea4e932eacd350e48c492a6a4d31bbc10b82ad24d109363778217055a09341305269a4d20a5ab33c0eb27ad599621f88eaa1630e8c85856638f8e5a4a836c7c520d956361b6958cab3f1f14acf506b8f8a41aa092c05f0249529e36394a6a6d71df49b553678ebe4d9a5cdc75b173559663659662a3631d7c8d853218ebe4c8299cc6bf2671125e0208496a1ab1f1c86a55178096545a1fbc1eb07ed52660189498a38f1afc99c81a9238d594e35f8665267223a6474881eac931af4a905623855a588aa04c2152811590e3c49642ac67138c263434b87220d2ab18d0e311fd14a6021803f0a5140fe45e88db207d5776aee92a6ab0b1b3cac2561f8b8220c2a90c3db2a41587633a8646ac2b17342d0560f80da13b2b01c66522a223a490455dd8cca5772a90c4d52a4157f62ef9226abcf1b2437787c102920a1415682170706594a457c66311b64822436c8af10d957769329208aba7579c90455d184f61852ae7c215068549d61b692750fa14eb61b68b548f1f1e3c9d655cb855a043aabec81f2afa2c5aadfc369158156261b48ace99f7157c67d55878dda132aabbc4d30e3154f63319208aa6b10b41f254d9a67a3532a53c6e92cf950b638c848d0cc650b2984c6ed2611519e12e8261036600a46fe80850b4d510e30e86bd0f7e1b9410a88eaa5d74bac4404d558f823552387c6e30bba1c3a928d2510fdd507e9ba85e9283d50463a986bd0c69502e10b825c8df71bec99150b1a43a408c8585401842e1bbc1568294a7ff174c91f50138bba404a9f6c33d07094eb62018554a6eb1b8c2f487eea6d71b8c2f787ee97ab1b945ea424da9920a5a11fc23f049a1ada5eac6e317a920fe30e83db107d4cfe05a85f51d4d40fe3aa903ea63b086c15b53138b8a541a0dbc6c70ede06da988c581241d3f5e2228fd6a5fb16748a54d558df64c72659cd5507b632ca978c6e90f1e19d432e52ef8686454c3ea52eb90ea0b6a8dac6cb23694ba63748676a36b00ec01a966323694af6103908e87a70ffc1e952bba6ea24c2940c4490b823f2c39b85a0a4af008c0ae509d89f216a492b909ca4d3532412f52578892172a900d081035a124a650c2151941479e227968ea2eb084c1b9863f22a60d0a8acc7bf042610f4abb51518eaa495a885c6e30fcd241e37289072096474234bc7bd0fce24fc34b893ca10f138ca9a5085905e0c6a833d1bf23f940fe2789614a0030aec16f4fd9829e17342d24fd78dda138cb088eb309193f2e36a969e9c330aec10981a90692386416f4fc38746472a7dec6e90f2219da699c3a10dca08546994ec789f24e32751c09f02b93a7e48988d30b0538c635a82989c4302c414e4e13a09e239a694c7310635333ea9184ca99431b9c21e890298e7054c2da9001110a456c46b89370faa1a34aa34c29a2ea24fa613d02b0bee02942e54c258d5a098260fc6c7207d304e366825e981b4fe4a0085a097eb076c8a24bb38d9a098249cc37304261b0c49c48318892543a33bc7790ab613c446288db0a4a4a048a8439f873e02d4752463f86e64862237c3710c7d0f2615d92e927d10c9e827931a86270e7c8fb42bd8cee20c41e483270292443c3aa867707920c9c10d879508de20c41c08c0d16422ecc19295551246468c2ad8573057a1b5c16383632ab606949668187203205243e28607294e2bc49b38bf50ed650542ca96b5298a0c4cab74c0d8cee11bc41883c9064e0e0410d82bd0dae0b1c1b1955b034a40643aa84f90f265ad4606846f0eea2d02606caf116822abc59c959523ce4d9a418c795100e11be19383c92ca20c9c1e4821b0cee0af4163878d07520d9469385cb17c2167410d82c707520d940ac815b0dd6))) (q (ReplayFast.packedGroup 6 0x1bac814967d1af62e345038a0b191613662ef86172212135c26c856510992e3621d86a30d760f6c8b6846b0cc655da530c9fb2d7a0db45a291e3126a20442dd96ab0ed22c9a512c0b51d2927ee5c08b452d7a1aec3b787690eda1cdc39a873313f629845128c4918d6315cb5185fb089e16ec9f0893510225aac63096c50eda1dbc6134a25ad7a2e045a286bb0ed228946828cd90b764f8449a88112d5634845bcc3a9299d28965a296bd0d761dbc3b4876d0e6e1cc45bc8b8d144a2d74b5185fb07565b1a512c6eb198e289451185bb27c224d440896ab19a22194b2b950e971b113c5844b79ad7a1da439c87372ada4d745c6844f198e2de42dd8bd2971b169c2d485ab0bf62f4c5bc4a6197021bac3b4876d0e6e1cc46a08a6114be338c63a8b5d2d4617ec22796570b5127ee3b48b3d27de2e043758b452d7a1aec3b487350b764a9c499892b126a229441c88112a422e346358c3b20d62e7c5df8223043e27ec4fc87310bbe5aac30a8c610aae17e4b3e924321712e7e61d85bb0bbe5aac1cc80b518c205fc0a7967c971b2d14b5e86bb0b764a9c49988a52a4224d4408892b10722e043b48b9f17ba16ec2ef96ab073202d49a4817f029e55b45cb967d17192f7639b87311956177cb558399016a185465181810aae17e4b234b9fad7a2d142dd92a7126a20445c086eb0ed22e7c6558bc907562194b558ca2973f1b2cb5e8b450b764a9c49a881117021bac3b487390e6a1ccc39896ab173e2fbc1d5964526ba0ba404f931e973f1cdc39a84492d062f942fc914110c92e065a296bd0d761ee430e87692d962e7c2208d2b17ba2fdc6868c570ba24a9c499892b22d2447c5c095c70b0d2fde5cf87692d7a2d1435d874f16ee2cf25eecd2b173e2d14b5e86bb0ed21d3c39c873117ba2ddc63a8bf719f24c525eec4412d9634345ee8c570ba24d74953814f25a534ae3b496bd2d962d1435d874f06da1f54acd892a99f31734a9e4c99a54e24c445e8933114a13cc1ed92cb2a52183c2894b9f8ed25af4b658b45173e054c64c960b19f234342ea8d078b0a1cb49a04cf982a658aa64cd6cb254e24ac82c904f223e34345ee85d520192e7e5cf87692d7a5b2c5a2876f19f2331c6868c571a0e17f42ea8bdd014a4d2464c8b812b8e4eba67ccb9f2d7a1dbc3b487350e6633e41d48c75189217542fe92cb187654c4052828923e52f4e9a48bd299f3533c5844b9f8ed25af4b65874f0e7234ac67c90a9173e4bfc77a892b11be447caf8814f1fb64d74acb50a989e61da469596bd2d9642a45a24b9f99f25af43b4922f173e3c0c5c6522f99f21da4b5e96cb0dd62d1439a86cd1a564a9c495911f200a10ec83e8fdb98ea3c0c6304cf98ed234acb5e96cb0dd62d143a7873519f2331c27a8fdb170242a462b90f3245e3262854c1532c1616127edc769198e34acb5e874f0e6a1ccc7ed839507320de462b8bdd2d920884a984fdb8ed234acb5e96cb21523f6ab65c5b10b6a34327edc7691a565af43a787351fb6331c62b83792d92444c36584452cc62f72695c5d50bce34aa7edc76915c61da42b9857f0eda5b2c1d58b3d0b8e3f6c59356cbad7a1da477a88df2b2f2cf4b559596a27744ec2da924ead9333e49128c98ad8f02942e5439f873e4e0c7b255b5a2be56d2052c0a5210d3f6e2ac8fdaad8b172cb479086a66313c499856c392824ccab60c4f307b616cc28b56bf854208d27e4cfc91f354cc62ac851291d71eec371843d11d6220c4a0933106855af63b6876916a15ae62ac8d38ad23053c81c55fd8ef65a42acbd34917c954f627985b5289550d649a8811208d4fbe3b48b18a73f1db439b92af8b965a8a8b6c5bf236246243ea4b7789e616b42e8944a968b1dbc5bb8769168931a61b695ab22a646525bbcb770ede2c52329c93111b624cc47b87770e9e1ce43988653273e1e6a5ddc6ef20d52dde5bb93ef057a178494b4b95889e16a25bbc2bd0ede4fbc5ca8b770e9e16ec2b185cd22122b7a5bbcb950ede2b7c3a7876f27de565c5dd8e5f18d20e442dd86f106da1f44498892b126a24dc46d904f1022204c1d68b7697a311242d44b7786da158c2dd86150c360ef42ef84d3053e2f4410a934906862ddc393953d021d44261b692ae98d3565c5dd8c690ede2cbc3b695910de21dbc39b96a3089e16a4884916d09c6172a8b6c44f099a015438c86cb0b95442622787110e0e133426392671d66034c653c4910b9531a62b18c6927dd2e562b193ef0b762e5446e8ca71fd7173430a4b959776565c37891091729329eacb943517752e5688f95fd27de565c3b7876d0b8e2e545918b2f22760ea4a678b04972b158c9f785bb1776565c378876f0ed21d3c39a87310a3619dc2b989311fd62e6c97f916d0c02329c8798b94abfb565c1d4856327de16ec5dd95970de21dbc39888652bfa19dc59155fda7de1d3c49892ff2bf95ade1ac914b2ab606cc86f5629a1562e6aacbc76f16913f5639c87312b2d18fe7ea863ea61b2354456930c97772eec5f54519805e00cc28c4bbba7de2eec15e856318d317548aa4bbb857a158c9f785bb0dd62eec3b7873718d20e4c10a836d117624c44958935126e236c827881110260d0c1a38727029e482433191130c2a186c1de85cd09a60a7c08787192c522e52634c2bd0ac64fbc2dd8bbb0ede31a41cc911315be) (q (ReplayFast.packedGroup 6 0x10ec2e6858a86972f4c5a282e90b624a9c495911f1a562b5c2ea85b102a6341a174cb4517a62c4c5db82e9173e24d44088cf10eda0d2c6618c9104f6411a1a5c34b19e22bf21a5c935102224c446d892b05d22edc26c8bd316262d1435d8beb0c3a1d3c39b834b17863284373839f192e17e4332904b191d2f0e2ef8fd517850d2e17484d917a62c4c6788beb168a1d3c39c8731075a14e4a75834b191e325c2af919a869716f482342e996220ba41c88bb717a62fac5a287370e6a1bac835820d0ff211242d485a1029e16ac953892b209e0d2a174cbeb0e62349c2fc844916261364587855f176e0e543b48beb0e62349c2fc85730b9a2c4c5e9874f0e721cc41b691091f9a3d942d582e9027a0c625dbc4d917a62c4c6788d2b17d62d143b4874f0e721cd43988c5118821bac2ef8fd5186a41ac86688650ae6313c2af919b15c253ac5db92a51f6d43361d687f918822edc05a85df1cea313cb3e9259245d3f5635d85bd09aa4332678cb4517a61aec5f584d90e6e4b2c6788cff0bf6113c2d49289029e31a45ec4cf197d649ec96584d917a64a245a2874f06da0e548f18931126e236c40983bb06420eb4a678fd519e24b4c681528997d61cc4944527b96222fac3b785fb014a49ea965cbeb1a561dbc3b687370e623144b518b5d0bf64b2cb6352d38cca412a965c3ad17d54a261d68b5ca507054c98d872d0b0949ee9cf8beaa48713d40a9858a92030dcc480915323c548be0c38e989ceb146c2af85731ce9466e3bc83f10dbe1942695c76d1a562c6a8b4c35927c534ae6958beb0ed21d3c39c87350e620ea4ade8b5d1a4e17e437591692c8a4d7411082e90b3a0c64b31934f0e1a01b4ae05169830e2aa42b983991eca44445be8b7e986f30dcab65111a50e444489b4d2ba2d22aa43b68bd317d62d1439c87350e624c54b22935d0b9a0d9c0a791e31256447c58883ab29f64ebc2c38d2b08764ae28b4cbeb0eda171c58894fb1626061c1cc91418baa42a67b387f91f1141e63fc85d51f11412e3bc919aa01b02d4ae685eb2619282e35e91b10b72282a320c6cd0c8132863df8ca09fb71a7c2634eef8eee16ecaee4d41a362468c49185630b724824392923a9a431cb42894ce38d7654f264fc61502fe16acb484c858bbe1852641cce3236130deb5b92a2978b1ad42464bbf9a82185a5b5c77924dd280e2ed928293f749948ca439f97d6049e26c8127057a049c649434b86da0d1a093c39f177e2d143b4876d0e6e280c61a8bc5024e09ec64892a702a624ac88f904f0b0a453c695872d0d360d2a093c7370ed2280c5e28bbf186a13641cf8b450d761bc43a78127191e1de42af839506da4654407888d11be24741de86190f320a7c2698663021e4f145b582a11785049e39b876914062efc61a8b45073e1aec26c861d0bf2049c64186e78f720db48ca892b2b222f0c63482150dce053c4fd8902978b17342ed85df191e049c6414a0389b20e7c5a286bb0e621bc4aeb8bbf0ed21cdc2b185bb149a24d44088d210b9a17542ed85df0c36134c5748a03193e23e46424ae98b9a177c2ed959115d2049c2278c37178a16a40a78c689a430e7c2dd84d90ac62d145e5d2ad14990e7e5df84d90ed21db439b8c9b187a0af461d839f075a59046568d210ff22f2c9578c8d016a3ab673a94b925b6030474c4e759f0a4e0c7564d218b9a176c2ef8ca5024e32321cfc4d90eda326c5df8c3d057a30ec72f85cd073e32b40a9964a873f1db426c8c9b0e622efc61e8c3b0de21da439c8b5d10ca32342b994eb072a0e7c5e54bbf8eda2be45df84d915d616ec15e4bbf977e2bec1d48aeb09b22d1472f85cd254e24d44088d209a8324b49534d2b8b0a161c27a8441191e533c6414d21857a343661d8614824f4cf43c78127287534162ad8cf987b62e6c93d90788ca3199432846538722194a671d1891735336637684c699a317b45884cc78476033411b466d8cda07bca1c4caba23e4a22651d62d209617a2645c1df28012e5e3ba836d172d31d62dc8af89877158c15e4bf78eea547a5f7c6bb0eea19948a38941127e24f48d188db101e585c9534be587fe131a5eec7e32cf12ed637186e517692e5e8f1892b1ff62e5a5e9c76d16352f269e28be6977f1db43b4914c973f0db48f14b97872e1faa5c0c5e116b30e5c34a4a618bc24cca528c77d164d136626c8bea949b1aec9f04a0ba8265482503c3a10fd927ee21d85a891f3100c3c7929b1dde04a487f484d8b6a401446b93448d2b1fb43f5869511f114aeafd852a89b31da459e876916325af45a289fb06da478c49b8813126a204449988a523462e0437586bb0ede1da43b6874f0b760e54b5583bd053e213469084d91956170c1ed952126ce2e3466c85fd140e1b343858b97098e13341178eb326f239d2503c29f07da061c7b744d9ad7a2d144fd836d23c624d440885bb2d561da45c0884d1a42293452886eb0ede0b443a787350e66136466c84e3088a54c4a6785fd099a0a2405244d9872a0db48f1893710260eec1de81f30b7624d440884d8909b27ec1ca96bd06da2d148f1893710260ef414f85bb1256413c49988a50dd61da4168874f0e6a1ccc53085f910ca21340a795ab2b624b0c1068b5920d61b3435b8b8d075a2f22426c39506da478c49b881307760ef40f9829f0b7624d44088933114a) (ReplayFast.packedGroup 6 0x44e2667c77722c5330e371969499771bc43c495d6995b3ddc24f8f7c99533e343278f78994b1bb422787c5199e1c6264bc6792bc932463b29436991f011c0258554991b1c449234c89a1961f14052874d09fe50f40144c858c1e3d8a63dc3a524f931a605480af0d9a52ca465c04b1195313e2228481078e132a61bc0dd01ca1c22613c6d70fc12fc62dc964897db17ecac84beb8396388225ac2c703be4d7c9a984b5062e2f9e09f934e902b4f0440a930690fb1b9443e4bd98b6e48ca5e9c35106312f3637b84d0922b43e486789149797109c20447ef8efa17cc3f74bc38e421f3a3b6c77f0ed92ede05287c50d5e1154b024b9f8f8a581c2d44b8f814a1f1427c85f90f1658246bd472b89e21df439747238ef61fba38ec61d0d7643ac8f1468b8e521c74391872b0d152e3631386250d0d2dfe3e48806968b084c1b9839710fb21f45a2872118f52d16860871b10f9198635e87590b6e1f5232fc6610cbe0f349584ae985764cb41b8875d25d5280e10281c2936b0b341128364920b1b9489b911111161c6c9fa476f845e35aa3b6c6df21691da608c90a5270919de13380b501863a22336c0850051194635d939c85d30df4174463b8f8a568a2c0c1a526cd15de39687250e3e0db42adc3970a5f1604988863b0f9d149e261829289b330ec6b085591a75126e9d68ae687e7029401c803705ed0e7e2f19190865314bc2b942ed814a0bb2174c0a5058231c461b41518fbe3f4a093d1532b9d0296168874f168a136419482e9014a0af409385ad0b9e156c278877928422384b258577117a231446d8151023e144c28a8de90f320f5c1ec810b0cca0fca093c5ad0b9e156c91e40a5873e126c5f5876d0e6e029495780a509b20ba4194855b0ef22d143b6874f024e149c67c8c891dde0af2293cceb191a1994a139150824f136417483290ab61de45f58b450e621bc409382bd0b72280a052c4d905d20af4194855b168a176c3288beb0eda1cd43b78b0b0bf60294b0c908689371db459a873117d6126c26c82e906522d1437882bd149a24c42ed86768937136417483290ab62d143b682bd093635341f18a4d0bb64ab224dc4d905d20af45a2876d1dde2cd21cfc4d905d20ca45a2839f057a156c2eb8650873f136417483290ed22fac3b682bd073e126a28cce9502ea3b9a1cfc5190652136417482bd0bae1da428d85730e9e2d142ad919b093213c43bc8beb0ede1cdc0c387f90a4e238482086150c320e7c2d584d30d9611242d3848d24023acc74a849f1ee9146619484d905d20af42eb87690a3615cc2ad92d68937175c28d84990c0256445f880b51ce90e7e3b6839f19750d2e22296328653136417482bd05d22fac26c87690eda1cc42b1834b065226d42b9849b0a322f9c6918b5d0732334c7b280b5270619b224dcbeb2b22173426c82e90ac62d1424d86518b762f2a24dcbeb2b22173437c834b065226d426c82e90ac62d1430e876d0e9e1ce439a87311a462d74a758cd31a6e1ddc33286df2c0619449048ca5123a2494224906d0d9641ac4089683171e083430c8c630d7e126c3df8904936b1364174856317d62d143b68519136a2ba4ac885390b9a35343bb8665241224945b9c811012a1852574c9b50a322faca6784d905d2158c5a287690eda1cd439986eb10ca2fc466d8d4d073202d43bb866d2c064a940618cad011e54ba4dac51917d6533c26c82e90ac61da43b687390e621bc472f84b510ca2fc466d80b5073219b406080d529723d92336cea525b63a3228ccb4509b20ba45268935102216ec5f585630e623fac693432997d60eb41d4834b09b20ba42b18b450ede1db439b8b7f0b76293449a8811173e18542e68b73176e0e445f587f715aa0ba42dd84d9168a3bbc5268933234624c445e89371026158c49a8811160e1d3c35d8b8d0c3614641b683bd07760a7c068866d06522ba44da917f10aa506c3969174971b0f64335863295d30db426c82e90ac62d145268935102216ec30a85cd1266229435d8beb0ed21d3c39b8c69029e16a42248b8d15d12dce26c82e90b76158c5a28a4d126a204430d84d30c2a173449b88131262236c35d839117d61d3c3fb8bc3179a3114889836d042a2dcc1de92ef053e1c9c935810e97872d1426c82e9149a24c445e8eef0b761aec2b1876f0eda1d3c05285c317862b845f68ca906da08541ed8d2125dd2f0e26c82e90b76158c5f58b450ede1da409383db1906198c99e96430ae63acc7f04bb7814a4aba5cfcb4509b22dfc1748a4d126a20442dd856319092dfe5f583ad16fe1da45f587f90bbe126426c82e90ac63ab405a876d156d2dfe1a58beb075a1dbc3b687f916fe2e7c0528ca5184e32b25cfc76d16152dfe3b4876d17d61fe43fb834b075a13641748b450ede1d3c39b873108b20f6c6a086630cca2dfc6758cd32c86197c75983110a9e52e496d80c11d1e3dc25bfd2af29b2348a1a5c5d505d22fac26c8b450ede1db41a594590752158c7808901176e2dfc5e185fd173d2f0eb208c62973f0eb40528b9e976f590461e4b9f87522dfeb208c4a9203158cb2a434b85d213642b1965505d21364a2c876d16162fac3b6834a8dcf237430a434ba99e2ca2174c2e9168a2f4c35d8d2b17d613643a787350e660d2c629815306da0e5463492771202478c5ec872d16fe24acb47911f2b22)))) (q (q (ReplayFast.packedGroup 6 0x27ec1b3831c93f7028435886a113f62a7c44a826093f70b846ef86b10d422a7c4f2c71304c10c760c3831c8edf070c1728260863b028417086b10c4a1a843158ddf1b86082c18e837d0ede071412f476f85c21c4c6ef431d81420c8417086250c4e0e3c5d28bab17620cc435d8759175e1ddc4fd879a81431ac435080a1030e279418e825f1b7e1dbc54f431d830e2794050824b17a60c74050818713ca092c5e982e11bbe1cec3a482d107124d7c85a831b20ae390a5e9c035230e1cec3a4862b0c521cd4a14808505ee00a41c480f917a538561358dbc863b061c4f280a105c218943148e15100e526c3ca8ddf1b7637046df8dc90e221ebc0f783b51b9a374c6e380d1083204e4a4c832b1b7a21ec188831d1b49385635787471bae169c5aa95ed16391dbe3b78dba9a9f07fc0f049e5814244144f287350e920bcc82b888915a1279688280a105c20d9c6a7824f13ca0df482b8ad10d5e1894350862928ea1c545aa8e1515f6537c2484e158c4a2d2435d875d22da2c726b2c437171927966a780a113c9353e88280a10e921cd4aa6838e99d318945d88c3319020dac6b28de694ef01c40378b8c83df07bc0f98de28143201c39d873519d21edca4587130142353c3a4873505ea050c12540a18e761cd467487b70e2618943158a030d0a1a0c53b8039230e1ac43a486a10c4e34ac05083191ad207841458e1504c252941254e1584aa357e0c380e681431cec39a8ce90f6e461c38986250c56280c341948b0142353e17782e10e92189439a8b5521ce2d22050c0390e921cd417a80f1014133a653b8039230e1a9c35087af0e32247c81e8fe494ef2ffc9fb8a7697ff1cec39a87110f6d29de170853b8e22377a170c73b0d5e1d1c31387350cc62d5417088070f6e155c6178a7709a61c5c5ff853b1abe4fdc6e08dbf076e478c49a88110c3618642d596151a9d14ee3ca87350cc61cec3db8717007210cc8c386690a7608ac67482d11fca0bbc12a93f71b8236fc6c68d6b026a21e6066832b276621e229dc73b0e92189431581c3105e01bc29d4ce988661cec3a486250c56071417d8ef10a7701cc18d853b03164ed265cc0390d621a8413081b901be01e25ffcbff0e76198c1708735100e1edc9fb8a7697ff1cec39a866305c2201c61787b728d6305253bcc2f100e1cec39a866305c21edc8c386a70d421c64882814117fe32e4a358a76997318943158039040245f40e14a778d4e1a843318a770e3114ee31386290a7610225ffc73b0cc60b8439a88070f6e1a9c3508719220a050461780710ade10bc0c58c15220a1d2439a891f207a04ec17a4b5f8b7616f464e4a77a13e305253ac6c10b7a1f4a3cbce270f2e38524f2c73b0e920ab4159824f21da43ac18b40a1a1961a8431493f3014240b2170c2e1100d278e5d7866517550b8633186a10d4e27943d983311a2a2d5453a87590d761c6419086b116be24cc49891a310ea26445ff8a77006a278c12f8377135628f40d48ded0c6e143c1704bff80762ffa5afc7590d621a8494391e306ce0ddc12e8b5e94ef264453b86630d421a9c4f28d1514ea1c648f780e3182929de35386a10cc6279438c842d00e2345453a905f182929d633186a10d4e279438c8b550c4a29d453b8807066230b46ac83771a2622ec2dd8935102233a48f784e509d232e2674c62509ce13ac65ccce9208e32e25ffc6250c5210b4a7391ee93cb201c14f832116aa189419889e517fe278c53a83772272478a4f2c73b0e9218944f28a77231a0ddc1c890cda39e478a5ffc6251692081c5aa83310e2e2ffc038910d055a43b419086270d761d648a88b41219a2d3a8a8c29f22a6302c1bb9150a2a70a7c1b691518f9e44e649b8813078143363d983351a2a1cec358874920be51e48668dbd063e0d9432780f9025615146e5510d853e0c846178759221a4a1c8f1837716bd443649b8813221a2d7c1bc83c0a21b24dc4098377078130be3128b4897ff081c31291ef12120ac415a90ed16920cc45aa86270eb244346178bab17fe44de9439255260d44363d983311a2a2d5435891a5221a4334812510d96b6370a882c73b0e92189c315831904fa35a260acc151b753f96afa83310e6a1d24312862b05ea0bcc0a391050402070c7f282b500f215bc09d51058d4e1a8438c93f7049543ae35886a12736097a867c6b10d42097c15682b321d9433631286270c5236ec6de86310c9e37246e5842510a200241f34e359be608bc6bc4d659aca06a45d84d4f9abe16c46a74e059c7a38d42318d7285b70aec1b882da9b27364c2878e04a16b07fc87650ab8c4a18a4a6f50418fbe16827f2c73b0d621d2435086270c563f9281ec6250c5609247f5c20103853fa618882989fcb41dc6b44d9781f2365a7dbcfb716793f5621a8b8c9fa72d4c5a48665169d3f3637792029f6f0af46884f7781c255d27bac4330af93abe21991789d5b0af459e4e8f8d86465273ad0ab11750b16162835e9cbf0e3c80c4e21857a28c26bdc37b28f935863ba85d30b5a1d5461d8cab28ad350661d879c9a774aec3ea4d378baa161a48bcbc7207922ae48b88ab124d34ae341868500f1348e7f48eaf093e3f92690c4f92209341e27c910c991f1e2c27c8c8e979b113c5e64cf9a28e2b825ecd0e3101e48fc38f8bd899e3018c02f857499a71bb40258045088a) (q (ReplayFast.packedGroup 6 0x1d2418f4487a992377c13f8dbb03e200c46e684211ae6206c4598459090e51ac6eb84211ba618442704d738c4a010c06d4c1da8d6374a13fcddf04fe37040fb90351b9a1084312862b0c5251ac6e98139160e36444fd8d6b04560fac75980cf08b2372c02190e8960f1a9c350871884ff377c81a8dcd0c4a18ac1018e4f292a070c16882e51b1a51ac6e98137160e09fc24394c884ff00bc11584210d621a846b58261019e4ecc60e827f1b792c1e35386af0c4a1a8431594a3092636440874b058416423a334c2ef2915147e02e818c80fb305403e851f0cd1242624c85dd2d3119a6313849910a2372c24f8e2480fb3054484807d0c4a036e7598dca80fb305481a86250c523054a6f86a70d4201f40a1909f0e3101f606d8dad1b36391431286291bda35cc0178e1308421abc35380b10996032c01e86250c4e116403e946b160e2c144128e3f0cd204dc40d4e138c4a3acc71e49098162305401d873b0d4e1abc31286a10c4e1cd41f78e131c4a42ac81a84cb1c9a51ac5838b0512be199458487b70e32446c4844e27825e599a712d0351b99384e1f780b10d4e1abc26984cb0a3e3054a3583ef0c4a18a471294df1c2538966e983ef0e761d1c6d285510a422bfa709c627160e1894582873b0e6a377c9db866516120c243db4deda2360f9a6d9d11b290536be35d875921f536b63128eb281b7036c88c9482999b33348c9451f8c4a3054314911b07d114766d98daf0a3a147c6d64daf9c7e148c6d74dc9808e03e43364d938fbe171a68bc73b0e8e011c025855087c70f8c6ae8d170b5a35326c7c0452601345612f838e9a27120c2e54ce981e2432a57ac6250c4e2bd2665c48308e132e6a4e90609797050c9144baf808a2eba2b6c6270c522f2a2b4c569187615b2336c62b0c5200d433641fb83f609fe13f90ec993b038c82f4c338502499a618c1490b9530be06a905e983b01040f58816923f1d2439a903d05ea247a60ac1871b91224e44990f898071a9c3588fe921692f4e6d281691af92ebe01b862b0c52022c07980288813054c2ea85b125bd101e3138629081217dc2034bab963a2d542dd8b40971718c45b4cded0a1e363a5afc6a10d6219cc3538079056a043c65c825c947f52246c649e585ce51c2474c6311bd914ee60a8dde863b1d7c5e942e19b26382a050d3391c26472a04ec09d100a2d7c47480a1030e14ec3128b49013a052454f86bf16a61d4c3138b4f0d4e1a843158719140628fc19089e5103e0b8449187df23460c7431a4a3f8d4e1a8451f871896bf23a438981871bbd2a1621b8208947f027412587df1bae1c446e68fb70e761d24308860d1ba6376c21b8b8d00e607fc2bd8537063508261048b8c93f718943158fea81430284474c6250c4e3f4a218c3250cad028603886270c4a01bc34380a101c2377a050c0710c4e18940378687013a052435386a10e3238440508a9e863b36fc1168dc285c31abc350848d015e2e92050c6250c5601bc06f81c31c69027640380a10f6210c4050833118660cd41998d15063a0b8435386250d4227ec6d18c311c5e23a438c809d0f6638ec5b48e5493f710c4050833118660cd41998a85063a0b8435386a1285227eca5a88e9003a1c6451f80df298128fe03884e9015127ee35887491c5e0d8c1b48c80886302842188d99100d10c6218880693cb1894313820b183910c6218831d01421894314833306620cd404e846d11d2537c4f2446d8d4e1a845c54431863a025c01a80a105c21a9c31286a10862368c71d89e506ce201c19888e90e321ecc06f8e550a1e344c51f8d110d76478c8f7893309d213944528b5f193a11b466548e981ba093cb3b88e9070d279605082e11c5e0ddc5688331100d10c621880a091d34d7caba44318f62201a18ec0a10d621894350862b063a27ec5d5832d0862070c17282610e262794050831d13f62eac21882e5034a0c8417086271c5e0db46178ae111d231fa4f2c62b0c4a028418e89fb17560cb421881c305ca19041708c8118060e4c4f283af1c65279618e862b0c4a02844fd8bab065a10c40e182e50d421ac44f24b698a1e3472218c0a1063a27ec5d5832d05c21abc31286a10c4e2ebc6748b831c4e1a1c7ea843109222da45d88c81197e0dac711cd711c46118c7124b698d5e1a842488b691bce35c47118e2508c62dc411787131c052da61b6837916d1389e6bc8df31c5e08cc5d8836d16d133a65d7831d13f62eac3a48735238930762188686975f1ac4350825f0e262eba5e9c6bb22d92ebe35886a104be0ab418e89fb17560284867822b05a20b846f98dff183a36740c88843108207345d78305073238ca5d7c73b0e920ebc18f4bab81420b8435886a11c9e39648dd8387175e33a24fdc31d01420b8468a833117560c7405083310d421ac468a91bb01420cc417089fa975f2d6c71749fb870e2ec45ad89fa975708ac1c38ce906f227ee3d88e2e91d323a4a1c431d81420b8418e935f203241bc4fd905f01420b8435786250d42189c6ef8d6b1b1a082c3d88687086210dc21a8dc9092252246e68463193927ee312862700e20ac47e680d5175e377a18ec0a105c21894313831d045627ec0388bab175f1ec4a5b4bab8d4e1a846ef8f7701c61c624fdc22b2aea27ec1c782e520be2e966b58dbf045e36ea4fdd05f1ad6370c1188dbe863b) (ReplayFast.packedGroup 6 0x16c007800d002600ec034831906420cecade9635133a28ec36187510f9e24c446d881f0f3628d43319305036d10163c682c726be56441d5806700ca00dc0068013007201a4035890f06320cec0528a190bf617e42cd80bd080a15e482f92b31f9a1c4c5b48dd294334d7c007800d02bd243e033800f001a4d3c5b6815e91871874481885923f9228693287a0913f1d7c91d4843a6720dbc83347338f26029415f863a896f12dc399807890570f6c80b47338e6617844b747338b9a56444c6466d8ed656122b3c0a5057e31c2267c2170dae19ca25bc5cd2b22011402584cf096e28ac828844f14aa175453444b78b9a564426784b68a47012402286b50d560a72267c4cf0a4617cc2fa8a188a47012c02385cd0f26155427c84e18bda17d450d44cf809601142e69051089e17b42f08a46896f012c02385cd0bd617c452a8d0714890fd61ce839517810f769c580a529790b863e087c7071107467568b1283232b740e88ae707ba2b8c0c88ad905c22b540528abb07ea2b943eb8ad720562b6c27983251ac10fd60e88b7f07bb064456c82e115aa07445738add22ae2b842f083dc83232b740c8855915ad06460e88ae70efa2b742ec82e115aa1bb40c88ae30eca1d9c1ee8ae515ae2b7c57084f1149a4a3c64b419195ba074457385d9014a2aec0c88ad685c32b740e88ae70bba1d3c39a873305c20fd457084b715c61d943b38ae515ae2b7c9138ce30b7629345698adb126a11243748679192e1b2c40886b72006184c26987190922253c12192a0896f0b8456e81d115ce17740528abb0eea330c49f88db200d0fd656e81d115ce17743a7877b07ba2b8c661893f11b61e643328adf0ed62b9494b8ad687bb07445738add0eca1d9c5728ad715be451c1e1d0bb14990b8656e81d115ce17741708ae30eca1d9c5728ad715be29344958ffb17ba4452170cc3b15ad074656b8add014a2aec3a7873110022b941bb82e111762b5449888db10062b8c1928c3b2aaa1e743d08ad90eee198c0e842e18dd60ddc45d892b126e447c409962d15b60b8440187fd15c60e4480a42e18b9a17e484a8ad883a34cf457041918eea0c94aaa891b1ff6230caca914724de2a8cb448ae080a31af497c404f8b962f442e34007800e061c6d24007830e001c3a387490c4a18ac0278051000e06440278db703a21d1c00e86af07c2169c3e482e11b7e03246be84b7003a0f846eb94871b961cec3a38ddb0aaa148ca7942e18e8e1abc00e83e10b4e375c03e83d50c4a18ac6c887150a7620aa0e8c00703a236da027c00700fa0f5431286270c560b846e6804f0cda014c024804b1afa03246df8d910e2a14ec9db8a6c809f0b846e680070c4a18ac079804f1afa03246df8d910785013e03e800705c237340768dd701e6363428880e9018a4dcc22c804f096e0f746e543c380fa03b46eb8d8d0a220f5431287150a762c52170c0c507850646062819105c237341e1c0cb01a235f46df8c3309c10b8600380c5032254240a4807d01da375c17080f31b1a144458d42e18c4e19b40298049009629f46be93b701921c546df4191800e36dc0c881d180a62f4a0c8c191000e031403e83d50e8e1d2400e810320c2052417081d10e2214ea170c01d07c2375c0629061029201f42b394ed1ba6142c58d41d18c4a2d1a0c8c0070e8e1d24312862b00a3373406580d11afa36fc04180531daa3644081822b03a236ec0fd8dbd0322014406282d1108636720e8d4712209014e01a862b0c52363a003c90f019a305460b8b6f0ada001c7038da7019a382c2908dbf018a2284066807d07aa0b845874007a20a243c06380c5000e07ec82f8d7c800f441460b8715182a2dbc2b6804f00a60144062807d1832417c6e98dbd276e372c1e1852107ea133c44f800703a1306688280c520be36925b7c73b0e8e2dbc2a84b6980fa18945b4850f1876368c6c586311a61305e48780cd019e03146e68e0920be441260ac90f182a033c6e680cd270e382260ac0c523ea243c06687171b7d2dbe2138c18921f061c6b54843a7b2210a25bc4b70edf189c31493d083e3078c0fa81f703e2380435886250d4218ac6f1876f1c9d0fde1fb830919ed215e5ff8b8c90572c548c08b4689672c3c58b83f115f9125e0238ce8884b07946fa43f7808601046fc427f857a305a085c73b0e92189c31581e105160c62078ce551b6a391206dc46504622dba03ecc151b6601f460a86250c5235f4a6f9035160e036c6e68045007618ac314810b019e35ac041802901e2441406d80450c5218ac01d8dcd0216033c6b58083005203c46d2946b1ba609fc6dd81fb1b7a064406b8ddf0842081c84784251b9614841fb4487872e2b82085c27f03f6036c6de80411bbe37342108dbb03e200c40858819109e36f46ef81f10c4a3acc9db93a2821751ac6e9813319e9036e6ef8dcd0842363406d8d6b019e2c1c0858135026e37042598dd2821709fc6dd81fb1b7a06440208ddf03e200c43128629102e208c2438db702165342243c1fb1b7a035c0458496821711641f540db9b1a036c09b8c1c81b70114314862b0076020c01480e91b1a37346ef827f1b761d24312848701a236fc0fd8dbd0322212c133828109c2365c4878d73021620ac420885701b535ce6c68dbb05a20b647218dc3040e04fc127833b100a0e1a270c1fb0e76))) (q (ReplayFast.packedGroup 6 0x266e4b080350076470c4cc9659236a266c4d0844916ee267a4f3c50902a225e68e18805135114264f38509130e05448ed806900ce019403584b7030a409c4958ffb228e25e2502c221074e4f6a4eec035007200ec7c98e711f5e08cc3ef8fa8934725d40a8803b0c85207e97a9189202d142640281508a0b00ec3218a72899f00fc713415182a2268c2678a1b1262236c50c850882a3268c40f818502a2133c3a8877500ce019401a803b00d201ac25b8a1b17de4a74499892b23463fec66185050cc64f145258a212cb228141ed8d0500fa405c520873313b914160c28151099e01a4033806500d612dc3ba8a1b12563fec3f583911262236c49991a313461d445f7861d103e08ac3e487bb2b4e1e6c3cc83210a0a142c48982b9298e0fcc5ee4a1b82a2207c36184cf0ea21f3c1b390190ace30624d1c81f030a054426787510eea019c032806900d64a1c498892b11b63fec25b914726b2330c1c883971346198c3cd8325143e1b1c50d4a1f93ea29ac5e08a1e943700e401d903b106e27724d1c03900764f1453589978d8e191a40fd1c3030a054426787510eea019c0328039007601a4035881f132e268c32388370cc619d44ca89a5064a1e6c48d84b72855265e40f91c3143606140a884cf0ea21dd40338065001a01a403584b7172e4a745f789a503be265c4cf8627235e0884acf80bc903f470c50d8151099e1b1c365881f1332320c3318665278a269250dd1c31339207e8e189a2899f054451c875b030a019c032806900d6470c4d38379250e24ac7fd904f096e133c1108b5913f1133e377818502a228e43ad91c3134e4a1c4958ffb223e0de4361914714f2189c2678a0911e6293c95b8a232b3e1b1c53795db22d9133e3ad8035007659648358a232276293a0a8c97f02a2207c60e81850eea286c2678999103e267460e8185006a00ec619899f2cb22db46518eac94373074336881f18e233a44ab81851a7a286c51a4ce9a3862652638cc1d0cda207c2b3837f0706265c4ce8cf51345307660e881f903e45340c2481f82a233a44bf806900ce207c168833b035200e4638832506ea3e52638c037007200ec1928f971d8a1f7c7cc851112c1207e40f897e98671b5401a803b18e1207e40f856713cf019c032806900d651f240fc753030a1dd4033806500d201ac68389cd06fe279c1cb84b7057e1fac1f9893f0642236c3cd881f1865341e033806500d201ac6838d3128fa0dfc3a981850eea00d401d82bf18760fcc190879d2cb2246c4f48e211ff62da2698c9d306fe27b2683c22b27da286c67ac2bf07e60c840c2839700d2019c032806b096e1d4c0c287750fd624fc46d8d4099d319b44ba4c718892170424a4c338cc64f145024151930e05444b045098ea606143ba850894371d4c0c2877500d2019c032806b096e28641cb87eb127e236c284c79b103e198c50d415182a214242dc8eac82a3019c035857d186625fc61d866d00ce019401b8039007601a4035897528fa0f6c0a88ecf05b23e72619c7df0acd14264bf8067006a00e40358c33050a3ab42be8c3b1f4239dc284822f128d30ce33691c300ce0194034806b28fa00e401d897507b63e7c0d48946983b470c4d445098b72142438b8fb09833409c3e783731395243e190890e982f00fc9244c1596d242ec9714bdd94f626944ee81a92cd12f46809903119852f069af82c7222e077c3c8903696db470c4cd4b698bba330a5adc5dd0dc65152536c61d231529268a7869b250529160b881691dd528ae74c816d1cf528361ca958d1ea525be79282d91e8525a61b695888b1f3c3c29cc7f91e2d0cfe78793771dc1061619f818513190d161a28584830b258429c818512de16b40338065031a17543ff89870b8e45542ab80370076149a29cc969030b1e04033806b030a15d43ff8538830b1e043ff896f00ce01940c28539130e25943ad85bb0ab2176c88490951f0a3e0c3fc895706ce1644ab44539801e00342fc909d262a0572293cf6f2b523b0219fc33f131910161928ec8867f101419f800f001a0572284c035007616e47f38fe0867f258419f840513f2019c032806900d6470c40089a714fe297c1b686c324321d6c498892b118a564425b850914f2149c5118b77149e14e4521877f0ab2154e1f890ae8a4f17ec82c8a4e867f10144b08c3b1c42019c035857d1002470c3aa8037007200ec03483ad0a12154c365858f13fa26a453d87bf0c3e1ddc29382bf106e0fcc53986870642199435f92850f3a0cfc768452793fa26a41b5806700d2149a2a9cc3b1c42019c035857d007200ec034855313fa26a453d8a0d06d61ddcb018a730d8e20dc293c33b070e27841928fb88a130eb4ac893c50312077c28487130a4d154e71085bb1876154c488c38b0acd154e1c38b5b0aa5163e034806700ca01ac25b83ad2b2230ec8e186f9006a003401c803b0d965964284858f0c8e02f4488458f8b7600d401d857927c224ac49a911f1022184c2698491091610ec2c7900514963bbc52449118d9600d401d87110e2638c42484509875a019400693c503be1c4ca9f433f9e423f7c48e8509067e244250dd3c5146d2866190832513a6243e15f83f2880b10144c644cf8702133a2bcc6bb0d86268a25ac751288d10169af83ab121e101451c83ab2b221e3425a8a370eee40641b382c700ce) (q (ReplayFast.packedGroup 6 0x16fe1bb801300d2019c032806b0076190c8bd86bb02a2272404e875d103e16fc4d587d5126624ac452904f278229944ff8bf1193228a48878a528acf1d7489b45059c42297a22ec80108b9117e3b0931888bb004c4c644318fbe3d32202cbf1215a58b211cc0a5281906de15d8d32802710140db8013086214143ba823913c2159c1b3890f125d08e633689750862019c032806900d608e41b3845e847306dc1cd84050a0a1dd4aca89410c3a1afc80586c9041e0a8442f8431045605448d6806700ca01a4035823908ba117e2b3947c88bb10ec01a803b0fbe12544ad845f08ba2772282c97f002610c440291bd14fd10c6202822b02a246b40db82a10736083c37280130f7600e41ba8fd108621dec28287c10cda1b244028a6f14f21afc40a81a90c4e1ba446189f91f1e3e4421d834f0d6d141653f8a7b0a0a478498381cb10b246e447a4431836e10147e880132b2a250442f93070862141453f44318cda20145374405836e004c202864708621b2432986570ce6086c4ab4657880a06dc3238567132a269c3ba9595127e236c8038c3b1339194e4a38013036e101432384310d9219cc3569593053e00d401c953b02920e842b3866d0dca054401d865313b6277c3ba9595128224fc43588c5276202c4389871709222734a21843f087a275c4e78ca5099a274c1f785cd0bee30ec85789d48ca70a7c0db83a10c8e1b9415d865706d24f041928d3311061dcc3bd886b14f242dc0e58713235510c64d48a7f2b261b3414f86730ace086c4f0843113f9191e2028013100a26a4ac986cd0ce61c4c38b8647043627f2323c805002646f40db821507421b9400982bb06d24f0469988830ee61dec43591d714f510162028013130d10161b3806700d6191c4a38381100a1f7c2be840512a606dc15d8d330eea25fa202c06900ce0cec01b803b13f2272c20289ec8c8f0e0c4a3450986da016e1d0887c809b1df44d640138a121b043958151007200ec026801312ca016c32186c70c8e267c4e98a39137226743248663146e0dec81387750dca194c907405b80b606de0a8894c80b70134395899d00261cac51a806700ca01a40358d7b041e1b9428487bb00ce0194034806b23c61c7449991a300b6117480b947c80b7478c499885f0a12083c360872b047606a44e94013809a142422c8013106e1f24488401380b6003c0068013036d20de3958151137225d41cd82c107e60c840528037007241141b3872b219a0a844ce404d806e00e402680a5106e0df48224837809a00ec6d585090d82054441b8929135e27d4372839b0eb2483c3ba91b713f124a628486c10e5605448ea887d137120de1b38566809b1424360872b106e24a44b2899906da01324ccc6cd13320d9c339821b06ee272a4ccc72b12ca24a437288370a121b043e7920f12561dd43be8a2d1ff6268c4bf49658eba274a494c72b02a226e241bc72b12c914263958509106e28044ce892912cb05441cd89b89253266401c803b12521aec4e9875d146a190c323899f1472198c51b877517b524a64e9803500721d744948965127a203c3e687cf0b560d9ca9d91b4925300d401d965902a21dec4dc8a15146228dc8fb89290c4e1ba44f693d5145d24e63748c96906f142439580390076266441b899d0ace0d9c1be89390d7628d249cc151137228d48a489ec90fb085443e45098e5626c40528a010a1228d43ac815113720de4150839b127243344f6832105820fca4d8c6c30e5605444dc89d30dca1d741bd839b250e483c49589b10efa3fec4d18a2c936305444e9902712563fec51c8efd137126b62ec87e693271b1c4cf496582a200d401d9397218226c4371965913651cae4b28993236e2694495904f1ff61d6c0a891d521f226f44d789ad138a0db434a82bb0e5626ec8ab89b30bba26fa4decffb02a2475487c86e52b2a1fb43be89bd042a0db43f449bd93ee27bc8ab89e90bba27ca4c9c97f132626f42b3499393ce264c1bb836d1395279e0a889af1a7a26b24dec15106ce25344c9c77502a247549cb893d101e27624b2c965058e05444de856707e60df41b3832113b224ac49b8ffb1026264c4e389a707364b524c9c77502a256544c991ff136526f601a803b137a0e6c4f389331256468c7fd939721f21dd453c91ff0efa288c5219659267a356c5048663236229ba4f3c75b006a00e45cd928713b20d9c1bb89cd132a086c80749d991763ab24dec06900ce0cec0a889c7135a1dd41928377132626cc8ff893f127a236c40790072652155c2d58fba93271dd43ad8151006a00ecb2c89b10d822e6c49888db0f36555433189bb267a474c4e2496582a200d401d8643236e2694495911f1ff625944e189ad23fe26cc376965913620f6c40f807d13261b3483e910f087626f480285d3137d269601d8643134a0ddc8f188bb14ad26964ed8a4d13b125964d195950efa25924d1c9a30ef656524d1d3330bc217d452d91571439267e01c803b2c39266636586cd1331266eb1488f292f316d43ad86c1249e23ca40fc3db0b7e207a0c2d04f1ff62e020a8c151236e0612284c03900761b44324418582a214244bc899b0b5614244d192a712563fec8e18151030a019c032806900d6267a4cdc50912c2268c3af8151030a019c032806900d6279c35d91c313362e6c4958ffb133f12dc8ed91471349) (ReplayFast.packedGroup 6 0x466a4c9c5d323b926363ad953c930f1d6c89d497f8eb62dda4bad5ed16a925963669268849b1b3412648ab8dda22aa423c6b3108d1176048845c92c31d0c03548578f8e4b0221ac43510ad0b6e3ae82da92131f8c484465f8d56197a4adc5bb18e9255e3af96c092a71af4ad2472b86de1caa4a8c6bd2ab119b62ec866c806f0b0401b494d86f23a3a4a3c3a7178107960f294f087a713ec1e9492f8bf62f32494c0a525a1244605292b285e7029417942f9814a0be217ac0a505e91dc60528770921f17e464748f58d9650b2461c6ef2c4520fe3af883e912f029444b48b1813e41ca455c4452c2122863658fd690fb1d6c63948478d4a49b2421c6ed2a4d20de05290e6903f1d848e34745874a4cfa395c7611c3111be3ae846e8e3b1a8c6fe46d1ab763cfa339c033108d19b62dd929886f70dec568465da06656ba32bc2bb24e9194e37684e30d9611243e285c1205659bc24683d500fa4f7ca5984cb22ca3acca5380a728291926407902105764fa434783428c8f0eb437c93228c670e04a0a455b8efa156a2bcc31f062e03f4a72450586fe4062264c6d520f50f9e006815b0d56113cb13418b801a5a048a14019808a012c00c84c90316180c227958683170064815818b12d50f963b287e0831725cc1f2801920560f9c0c544e1931225749718982831747a40c543e78b5e25720c5c05f00ba0114023818b23d50f96669801993220f944ae84e10892006402e80150036018c1f4950087cb25cc4af80190036018c22c83e709aa0f9422c805f00ba525c282846903163daa282c05f00ba062c735449f8e621cdc2a843e5808a0f9200cc95f003225cc24f85bb12c5127e24f89730bba1384282860712ba017400a86d12c42418427c9039029e189402592f12c7e25ec4a8877b18f5127e4b98019008a16f426a83e59d56017c02e804b031632b200cc97300320f9451385dd0c4a1384513805f00ba062c24f87330c0d0f96312897309c201740258049002e00543678633050a41840ae96212a221aac39988b700c6181c2d19295248e198c4af895d12f622ac4b34019803250544c441c18096011c2bc401987ca191c54084e10032006c03080630d8e190c0e080128af313e42bc4647900a260a1f2c97307ca289c4e894150c8e30ec50b464786ce1dd43238049008a3fec0c28a6113d646bc4db46479236401a1f2c9730bba138402f805d07ca181c0c5849e87cb1e5402f804b008e018c27c857d2a3507061f281c104aa5882319c37f282915e63c2855080af012c02384f900ad138630284e11321147e02f851e89c3017c02e818b09c2257c24fc04b008a3dfc74c849f1ef1159e3088f7e8a0b012c0228d22898b23cca0b91b088bb0034112952a87e7131426086b685ef029417b43dd827e4f1c9d342dd86ee0de454442958f2618142a541e187e237a20a8c5dd221502ee3a8875d21e102863d387ad277d01ae0a383dc80d30034b40863a80cf0eb464540658ec20dbc1098843238e0ed4050403b801a1d148b0912280730dac8e58325279100de052837d05e500ae1d386ef04420a52009c6c70cfe0992008c31904fa0c6a007c75b0b6a493caa3400d82a22534007800d12ad003e015800f007636ac1c9897500560afc1f983210a0a0db48f1893710260eea007c00d00561174488400d8026263400683a9005605440528037007241141be91ad00ce0194034806b28e651ec1cc8f38801b00ac0528037007241141be800d02a226fc15089a0801b0ea43c6802b014a00dc01c904506fa1bac3fe85cd236e0b04282815100ce003c0088069001a04ac18f81e1132615e405d85bb12c102ee01582c107e60c840528037007241141b3850502a21f4c49a89371022204c1dd8399138e4a444dd400d801a054403280bb005602941d4878d28e61bac3fe82c10f8e141422e8067001e17e40af83650d62426416e85c723d5141622e898686271ad424842dd8b7616c4517403582ea3b6a015c9530026263401c803b006a265c2b3806900ce0cec323802b006a0b74008815103c2271c53786bb0a0a0c4c4fc45058f1a0ea48d342dd82a2271c1bb86eb00d6189c4c987890cba29bc8f189331256217c82793072782269c4fc86cd20fa0ea488382c71fe2151418c40358ace054403480670676191c01589c706ee00d401c866305ba29bc8e091e3134e24ac366904f278227e410d871304bd0b760a889c70eba004401c803b00d21b1c4c98649147207843988739062e0e441d489f9167a16ec237402b86ee1d7419285050d76478c4998931126e468c43a88db1026194c331879b267250e431987a10e4e069c20d82dd026e1c441dd83c102a2019c032802b001a02ec0c58e89242e00f413688548ca70c94282806700ca062c7a84505807200ec2828997064a0ddc0a889c300ce01940c583991e8a0eec446902127820ea44fa45058a0a0c9433183770eba054432989b90eba0c940a8806700ca00d4006803b0176062c1cc8f471cca44447448711016a22c47a446539876228445d464780d2019c2b3833b08ba01940358a7f064a28ec0c5857d0b7f30ec7a5456788ba004c2b388031505159e01d8643002605440338065006a01a4035875d100602744e4917b147a1aec2df8a110d96596451489a514ca159c4958b771356413c52993c1089227fc83e87010921)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d9c0b58f149a673d247b183b11ead34c608982c5071134ae35086b104c5348e883838884a7090c12986b69a3f1a8435882609a0f54040544c258d464b8234fc69f18491e863e1966084af091412b479f8f3e1c6c3d04d059e820ed47b44cf587524dba676c6a32ba90b4e16b8eb51d6e0b4c75c4ce9826a4f5a251cf7f1d26128c7b946cf8d9e424a4b7d403277225ba656c2ff0e9a1ac46564ce3808200fc76c4cd586ae1d325d2c53b174a2a5a666c07d04b635bc7018e111506378a661c08b099932b614c90ec978b1a945e24103820626ba64cc16b1e19291679d8f49076e3d5a19fc33f148a3a040ba8ed280b30d343a640058066206c41284692976001402c496f8c561d3216bc96f05aa0b5c7934b8f808a2e3a64bcc97019e032c72d4c979cd6031c74940d3808a034c03c4c8f8402081c17b41779d0e3b6c0bb8f409843478c3ac8c209917088c9098296845f08bc54b4a81845e2a02644c1ed103904be09b812f1dcd320e31586a10e920a3c17b4c75a9d204aa18bc78d057e0c5a639c5b1166d31c6365967098671f043e281871b9e377430685c71bb115ee0a0857a985b1ebc38c4c1d8f861f143014c198ff2201a608c6a10d5e1242606c041007a3a12600c1ed1f3127d616389f497fb13cc6b0478f89e61e3a5f8d3a515760dac5444a45867e05bc0b58e7a94572fc45228a2a97e33a0476981771e2d1a5e288846915d51a46348869697df1b7ca074bc386e6084c3618bc306852f7605286270f224eea5edc9b1218d2f463ae91f880771d2401d4bcd8d5e1a9c2654b05809610ac5824bc981be10b4a6b456b81f6513a075c52101d615aa1e4c7b907912f1e1ca914f02a656ca2adc2bb06d21d742ad4bc1814a4b125dbc4f30cfb1d5433e4229804600741144ba9835247f48df9366972f3a4c797826b1e752e1e5cb85d30bb22e1a5cbcb990b9e2e425c7c0d700f12e2e56e815316592db653f8b6d1a5e179c6a24b81888a1bcc2654315808e012418a4b778ebe410c76647638ebe1d8c6164b6d8bda347a476c45f11da405a541c233150318c454b4a7f8bc2176c2ea8d2494f7177c2ed8cd48bc71784a19439f8bc60e7a53cd4bf298205921cfcccd073e3512539c289240e1ada537ca0305e51f2e346871f0f96160a536c59702bd29ae5d4882f1495238e1d185e102a6238a4d1c4f9134529962b98fb294bf061c7874a5ba7924d8a52bc0a506fe530a529c39d0da5293e65588b89433114c50c492d8c2e24b43e94a4b857e0cc417b406585760192521c0f302bd1e6e3aa8d408c6b1d4c44d88db0c6a1e6c520c1a506420bca4a3cc3b2c95229e279843f07b64d9cb58894711de183c453846a928f0f6c91c93668deb1bd411083a703be4d7c4a3914501160a7251ec2bb14d928ee33a8c1e91f30864a8c4835840e080c12d4415a96653ba091c03f0246105441a48918bba2f42324c3710c9104a627c85f702511a4634986911d3d0f9e110935f074e148c1f348718bda16123e6c6250ece1d323c7c58b0ba649fa3b9c58b0ba638a2369c5d30b161fac3f688d72695099636982648e47051ca6a458b8b16250c49a85d30b624d0a2c5c58b0e461f344a185d31475162e3c788f90f9a174c4a186ff11222ff457087eb0fda1c943b9869320324d7c1d382c706ce053c2c583bb11b20c8441e887094771fac3f6877d144523e62e98943110a4cda3c7c5d312864caa391c7cd0ba6250c9ac878f0dfe359c51d87ed0dca1b8c391478f8ba6250c9ac89350b621e3a3e6c5d312861fb437287eb0efa445440293590dfe23e45a5478f8fd61df437f91150fd61fb438d86890dca1f343c74a3b8ba6250c9aa4a398aae1492511c6e50cf22f248ab91db17a923e65848b27222e2ad23c7cd670e4734e4600911719d91bfe36e87228cfb158cae941f983f2570a228d4b3015507660ec867d182107763c886f32bae43d4201933d03ba04a43a189cf08a24a6c268808d0dfd04a699e90f503fe077420187910de6575c47c854b0f1e04a40a089b71446134251bc7bd2cc900be3ae802e946b19fc97b4a31810a0572517c36d072e430449e9021101e1f44390902e945b03dcaa9402f806200bc1b89000945313ccadc4a2785be477c11d48a9a5c622a431144978b9a3482006c00d092d288e0068eae944300346cb4a1f801a34aa50ec00d171d286e0068c88943300345db48cb801a232a48bc00d122d285e0069538942b00348b448f9801a23e2508c00d28cd2826006930894030034ab349ff801a4bf24fec00d178d27e60068c0c93ef003470d49f5801a584a4f9c00d1f5527be006944093db0034a9b49eb801a449a161c00d058527a60069490833b00340ce49e7801a54b24f0c00d2a2d129600684a493bf00349f149dd801a51324edc00d27e5275e00690dc93ab003478249d3801a45da4e8c00d2171273e006920c939b003486a49cb801a452a4e4c00d2115271e0068efe938b003490549c3801a434a4dfc00d23dd26f60068ff49377003486249b9801a3fe24dbc00d21fd26ce00690de9363003486d49af801a432a4d6c00d1fe526ae0069068805300340144079801a01e24d4c261043a086c0ae49a786a20e224d2c759233d268e3e191a893430034219915c933f1d7c64c48c38d9a230a4cecb8b00f9266635e95e8932f1d7c67149958ea6) (ReplayFast.packedGroup 6 0xd9c2ab888b11ba0eec30a8619064216ac269903909264e8450e8dfc8bd73fec0c291ff1895016606a84f90f0a068448885eb1756172c0c38f3f0f561ecc02c95bb1e9917ae1b385571cea2eac5aa9329126a204430a85df16190d063d58ec683771a8c3558c2c834338ec06ac56f034203540dd88050aae0d0467f85e10bd6451c5308d030dea2f5a2f5c68f19fd0d062f58d0f0bda1eec66291571cea342c1a08c928f77343c1b389188bd7155c1ce858b10220254a1041bb900a15bc06a81bb0bd6350c1ce861b12563fec8ff90f919ae455c69f461b86ce025499445eb8aae17841ce87d3117e155c66d91571cea353413d87ba837715bc06a81bb0bda0e742f5861b107f3bd4426893d0d271a4ca85461b99ca455c73a8d5d196a1b743bd92508bd715bc0d080d5037602541ce85ed08822134279941f0ef63574502893917f20fbc80641bb8aae393206acb1d06ce20142ab81bb1aa635142dd88bb126a204430a861b0b9a177c2698cdd0dda39d4a7b85c301aa32ba0ddc55709e606ec6b1875b0b6a10246738e751cd510262da875b09e617ac90d898711a61aec45e8d590a260f5432141bb8aae384c2ea965522aa33bc73a904d197d06861b381a10376201420447bb8ef62f8a204c40918a642c467f4409962242c462c8a21107d06ee0d088050ae20d9c20481bb18ce350c3ad87bb1cee335c13d915717d21b7469f47bb98ce350c1cb8909171621fa0ddc7bb0ae215bc1b3855710fa39dc13d81ba90fb2424220839d109a31dcada921c88130d9c2ab84090fa617841ce887d117f16ec30a8811268921f62f0855718da336c0c28e7511ba57423e9c90923fe1a3e5b989428813155c2e98409073a59048aa8773187910262d68e750c0a171c45f41a186ce155c0d08c5b1a22342418e88051a390c761ca85d50b6210243909108834320142b783670aae1a3c0d08d6318f2577c6a241a18aae384c3e98c6f1aa633743ad86ed1cea442499485c3195e173449a88110c36134ca7b80d58c8635241ed831d1ede198c8fa80d503411f4e2ab87d32652508c49a47d38aae5904640468f86ce12643e98d6318f23514b4c8987072a1a3c43e47d39cc6384cb208d530bbe5aea3e5c7d30f961f4248cc095123128862d88918917f155c2e98fb50f66396a41fcc511882174c8ab8e7515c230d41a0d0c3228d06ee1b384f303761d6c9948931125622f47fd851307aa190c1a0839721f220fc8ab8cb2907f321c1ed8cde8683597461c41bb996a31dc5318ce50dda455c6ae861f0dba1dec1a08d5700261b1c33f81bb0e32139c03c434189e61d7c1ed86bd144220fc2898341146e22fa73bc6cb1cea339466b8c470b6a4ca41cb892b1ff643e467089390dd219e40ec88cb09d61c6273ac7af03792fa61cb8a2f0fa21c9c3bd892b1a7e413c8ed95cf17d106f6365969c837706ec0de4e138b76384a738c3932b9d39ae65b86c10faa24c445e851307aa0f6c3218d58919f16b44674e6589e64854b164e6398de3204730ce752c590d2e1ff834a923343943e8892b223e3fec48c4e5d89aa4e52726c39d0b5a3934a104e5b9f8e0ed430a8e4d9022162a721c93d0da52c5e5608ad7162e51b45544e3f8d762a5a6e7c01f24ad31566208c3518aa17746e74e3d87360e4c573423da40a08f2223c16114550b86223849280b30b8402c83889c771ccc1c44447888e5662141c27905061ada71ac1711d192e062018b809c672cf415e8c929c633a4477281691e210d160a98344919f17444674e298fbe172a1c6c7330719389e58685e1160537b607c937c99eb13e481c4c21933e2d042f68b2c933f17542f08b368af31d2c2bc45b78b6e267a461c01f11851e3e2d6878e96ef1aec6104a7b8bc229ea510c5b316ed238e2d888e2920b0e6c4824a1d81fe37b24e6c78d19e90d2e376834a92c31cf44b04681921e28720ddc681037511360228a2087a711341e946578eba195a1abc357139919de24c867693db0e9c4f64a498baa292269dc75d1a7527de3e289f693df056c4f749e18f8e278201acf39006a3a1a712cad715ba16ec5724e21a2be4b0a1fac39907e9386e1ca9678837b06f41c34e198d5e1a9c2664e158f8e4c2a709c5ad1aa53846b4c8e11161a174c5804e118ba2177459b4ced955e5124556426584ca33b47ed4e0b9e9e0edc7ae4d059a0a3d3a704d0811096532476a84451aa90996676825f0d5a131a0ddc1bb04c9381e78a8ee902da3e22701ce611cba05b4737416581e605926fec38b0712095417b4df994e6429a1a2c4f3068933560c58cd49beb164496741678b36059a6f6c08506a605726f4d58d15160de45724ddb8146040c36c82470d6d2f4e5e98db69a6338546be4117850245ba07ac11701ea34c26eccf091d0e05a476d4dcf8eb2489a6dad5f30715211e4238364945b24445164cc3a4c247a40af89b7198536ce77481751d2d36b69fc90d6815702140554dab8e8e013a189c6a50625369e16090d09b47441c1c54d9d8d421abc2464d9b876a3cda6cbc6a10d5e125216ec2dd153a0dd45674d8f86a20e2a6c5c5910b9135ee15f82f482071d243a381029ae73bb47c6816d1e3135be7338e63076e39926b3cf3f1eb60edc7a6442fab22517205fc42f017d35862ca85c684a309448ec407780ee4f4a6a0cb5115c60dc45664d399dd2)) (q (ReplayFast.packedGroup 6 0x3d141db8f388143201c368963f01421f1430383af09c654c435686cd2c42090c08787b11a6618447e28f648acf159c7c2460d8f8a44ba050c6d10c1a201c36687c50936213443685e310fa21fc38e80ff01e6028417a870490ff1f14b4783af0b0121f62d195110a021c72436c7c5089e580437685a102023a8a426d25f03661c12306c6cd0f8a11242d085a5020228c475186ad08c1182e305860d1ef51f4e0d982ec8e0b25a471246d1812a180c5b68f8888a31c2c06f84508d27490446b858a8d23182c7ac468f9eb218447ab468b86da2b7230dce9902ea3baa158c701056117ae3669100815b3b540568471011213322b8caf70b5e2cca2b7cb190b5a2cca299c6d11e99134636586b5044e2f1424a84eb20c1118624987010d6d104603e846908c235d201cc395007110262e985ad09e61a421a2c14d227d0d060f98c0085631c2c35b42af886e10cc38c41bb8dda1342034c4332a65016603e841d0822391200dc805003618943138367037601645318a3314b229743ad86bb10060ac202cc1bb0ade006ca41807d0e9215c403480592286062c9d087af0f66061c2998dfd1b2e540c68785111b1901660348059003501a60dd856f00361a9c35887490d421cd42b887850b8e172c401809d0f5e0d1403483670d621d241b283910c4a189c59f8b3b1b5e2ce20ddc01b0e921e141578341228606ec00a801702ba0d448c641bb80361d1c15786af068216842e691432742053c8158803013a15bca4187490c4a15c41b3855703161ebc3d985331bfa365c4ad839d037621fc62a434180360abc0c38341008e011402b859117a50d062e585ab00360abc401809d0ade520c35386af0d621d2435086270e6a15c43c283670aae1ebc3d98345081201a42e685f706ca0e4430d861309a61c64608903d0bd60d044a78cb905ed186e46f88dd101e3fec8a3901f222a33aa1a2c38b07120d1438c848309d6097c0dc80788a671a9c35083450e324fdc6eb44098f0a015c034909c8563474c04e42af8036171c02cc095030e375a00dc805003601642b8856f055e25cc1a042af855e200c158856f0ae2016400d838b06ce0ab412483411382004c531895914d2479452c42af900a006c589801b055e01245318a4723c2297440195fd14d10abe02c856f0ae20d04401801b06ce155c20482af1a862e4c1ce875b0d86186c8e9892b1a7e3fec8ab96a119ad0abe2ab801b08120abc30d892b223e3fec2f6869320090abe02c801b055e155c20493870f8e47ec1ce85330c0a171c04a8f888a671bb48ab8d5d0ef61b749288cb50d96210c27184450a665494265440986ce35146b18409174613cc2da875b19ce493449888bd0a260f543218d5907b632dc2e38c70870f17b41ce883e855f201400d80590ae215bc4b983448483456ca8e401b900a0abc02c85710f0a15bc1c384f9122217ac02e890f00ae006c2fb801909da1c1481c835520d5006e2b7857100b21e14157838709f224442f58015014e006c2e5838f08921f1c120824927aa19540099469091d17ae1a0838e870f200c04a85c7055e1f1c3c2806b00b215c42b787ab0e2e4e1c1c3801906820e3c83a82c1191e2e3c7654581873a3da21c3c531286d0ac63c284f912220e3a157c803100a016414f85710ade0d9c157938707160acc15682b506822e3c46583af008e256449c8397070e0ac402b85cd10fe053c19f4387912629f2157c0590ae215bc71d82ae863b057419f42af86ce155c9c38387055e347462d831d1a110e1e15982ad056a0d045c783af056329e4023833e855f0d9c70983870b024ca449a88110bd61a2c15782b100f20c7452a468b875e1a2c5cc934917e51a2e9948931117a1d6c27985130a2a0f54082864314d517aea108c6e8b03384c6408d53176213cc0a985d5072a38842c2438d855e0ac403c434587160d0615982b500f106861ce818522410166401805881ab0aec1a24059900a016406a855703422c4c3c284f912220d9c1c7910f163a17841ce8341071a2bf42f080bf15d50e363e2836708924f5436d87ed127a250c407881123c618542d595430f9a2c521a0c39d0bc233240dd91ff2c7e250c5ef8811107602d464f41bb8bc2332464d91ff09aa544a05fc6c10b7a13544964059900a03541a080d50bd63bec02c84f90f8a0d9c1c6839d017e1d6c0dd91ff127a203c5cd8af08377311c64386c123a6016c67091db179d02fe3c2856f196a31dc67286e30bea1a2c5fc91db1aba187c37f8941234645645d086cd2d1e085c05f81bb0c86518c6ab858104bd1a2e21e85f50dc6085405a868b1aba187c37f88eb127a1af48108d570d1e573a345d1e11272072c1f7827510da12aa1c6c0d50bd63bec02c87c506ce358c6738cb718f21d6cb0d86c1072a1a2c3ea8933125622946508bfb0fa65a3c1c647d3996e02fc0dd864309a626646ac45eb80b2035427c87c50f0a0d9c2248e750bd6068459f8b0323fe24f4407932923c616ac59c95430f991a3e15c87cc8bd72d0402cc0d50aae146c02c85eb1df617841ce87bb0d1e23747fd91ff228e1fb45118cea8d1f155c4ad86148bd7016406a84f90aae11243658e750bc20e743dd85eb2572061c5ea87ed1286204430a86190b56134c6909039161614cc1a8920123d917ae1ce85e106ce17ac34747bb873a178445f468f8892) (q (ReplayFast.packedGroup 6 0x1eda117cfc91f3608bc7394a3394663d9251ec42d252928ce789816f1d29288e7418f1f02ea3b5a510c6a30d561c6250ec0831096076c0144a118cf2353a502c7870d1d27fe14183ae9397120c619847a93831a7c08749998d4a1ab438c496d82da05cc770424384863d4c6cd8f42925b1e9c3d6813f299906c60d881a282cb02140b245f18bc634bc2f88ce6923336cc7b3490b8ac6156459348c391862c62484c5631187157c58748bf81be11c4950847491633c5c0b58eea91231efc5cb86111d2a09ac798488b8742463a43ec46516391216242906090db1b54b1047bf9e7e1efc79d437b96aa0dec54f47bf8c223cf23a2c7a90f461d32368c0df26e51a467b28f670c223d8a20bc4171fc51a3e05293ba8ccf3e047c586111f0d02ae06f80aa8cbf40641fe44e5acda4cba259c6ef13ed067e3618e3e8143067c05087350d421f8404a860316da395a175cde91b85067e05086af0e8e1684303818b1b861cd435087e11bd2201c0c5809d033e0ab41d788a51b8d067e03e83d518e2450c35886a12ab6067c0dc87470c520bac2368a110672139427394c0833f3ffc0428d348143067c05084a5900a07421f5cc2b043d067e05087c1033e0fac40286c9178229fc301835b1f0a3e24380871704f23d042c08e0b285e0c0c80c90a71e6633b41358e9886b7159c1ad43eb814212940cf89b902b20284a0a87c1100a1b24a618bc10e621cdc85284b327f6197c13c8b7d0bc20e74333868f27f23e247618e6f07d61a5c7b8468f8c0e1bb44584667a1fa39a47a981c704663ca232fc0a129861cdc32f85a1089e29ec7c2465f833e26e405086c90c0e1674376885713fe0ff41cc8f6489671b245e094152122443c17d860714f64fe42d0865f1f123e14761840d0a1a12cc7bc45078f7e28f226cc5591e0111962dc8afa88a31a3c7ad43ed8b72158c448422d8d223d6a10fc2bf06624c9c3c39084833f0284a0a87c1100a1b24a6180a5033e08b410f8d2518ca33f426c9640845b067c3018a7f014220147c48f850abe15ba10fc60314fe3d747c48f850b0208b42b383af16fa1c5c380968f042e29cc28393c2833f028440294c3014a1cdca0a84652b16429425283eb033e087c13cc4d904f233f210fcebf1eda3e0c2888b1c833f505436484a5100a530c39b84652b160fac05290a50e621f040cf85e1073a087c1f68f5b1eba3d4c75c8f550d1e22fc34b84511ccd0fb6402822d16fa0fb433383ae87db3d9c75d850d161d087e75f8f6d1f063d647c28f650a2208b445f8bbd16c1067e39b8465029e029410f819e84f3157c2ac8d1a845b0dd41b58c04843f17643be855f0ab2315c60d839d25264d8a0cfc5d91eb23e14303859d0dda1adc2ec8f850c0e1bb43be814f073a1fac7b28943075e22fc13c8289033e204441d8267043e0fb479e8e95181a18640be81c71eda0324791811f1e5600cc20c822d10a9129694086530c0d11962d385a3089e181a185c66d151d0286050830b167e4b2454a84a516810c2e3688465137205640ad80a1221e181c9fc8029061625b43a285e31eb90c2e1668a1b03663f0418593fc893706d4009446588ca028424d8dfb1eb521363618b448c172b1c51a8b38899724f4810880f17851196050846509362cfc5d58a95094b2c8458991292176486224dc46501421b44366849b094a182c436887d029e1d142658adc8e8b34bc67385f11eb9182e00f82190c1a182c46180c3109a31e46238745177121361ca8f528c1708641d780db8dde0ab406d86408997178c2a444a59a5a358c2f98f5c8937119436887c510991196050890a81b74204aa040a18da21f1406d846513720564050835b094a3e2444582b081431b4405080db08ca26e47ad81590f8a27542ce86070dda126c403860b0e1a54944ff966309963d9cabd94f91b65182e4dc87c51ace3cfc3d687a719aa55fa24dc6ed0e2e1c2c4ff957f1e7d119606d80a11bd23d6a19bc339066e23aa1adcf831f12183c7be40db81421b443e2849b1372056406d86910ace129440387170562113c2cf82dd14f624443d381ad9c163d0206dc6d1093626e42ce86070dda036c34781ad0e2e1c2c42b89cb1ea63cdc745826d07f9036e36880a1093626e430386ed0b3a27541ad880701b61b2c95c906b091a58844258c4f08b9036e0ac93fb05ba24443d380db0e1a24a442b957b0229036e5228d6f0c22119406d837915190d6e368849b1372181c376859d13aa1f1440387170e160ac44e5835b1296090a24dc0a1093637a434845678c16159a348c6911eb923ae27584e900f121fe03a960e88a31c04228449b8c0e126c34784e310fd126e0508de881b73dec73680db1e79028636880a1221e181c24d8a7b1f11126e36880a1221e26e4303821b100e126c2cf94370f5a2eac2f185671c16232e38b8f408937181c3e282b11756178c2b340a18142126c7ad48bf8f8a181c8f383ae914b0e5c1cd8aa28937028436888a51f1222fc1d782170c1a178c24d48bfaafe3e0c79f860f0e2e3df2452c0a10da21f14303844f2d1e0ebc1fa8f6691270864014488b889e29ea43fc95b163616f457540a181421b443e286911eba2136303844f2d1e0ebc1fa8f528e3b578c3c395f523390ec69d39696814302844ad83b08e0b03cc75143b19c4a0db458d424384860ecc1d88f348487) (ReplayFast.packedGroup 6 0x374c03e803320ae369420088b3007e00143ef81390b9611640b4885509ba35f413384991cf9064e11580050fbe0cdc523866906ce16ac331813900fa00cc3128b3f167225c435d87592cd2205c422841b05a200dc0d58add032a064c1ca92ee8837189459c8b3f0eb21aec3138b3b20ae0d9c3a48bd323a60e24425935d01390cde19b8005049600143898a46866f001452387110fbe01f41ea86af0d42329c0028a470c4a18ac5e6800506131d2417b8a3f28dd0796695807d0c4a1a42075cd9d018f51dc65040059b3201f444e81e5066e17fc3d88dd31b1a28fc6eb8ddf083603ac6e48309089a35ac6de8d7d1b0207ac063800481d701f46e9841b0f2a2dbc6d2856d01d6372a2ffc33703ca01f41ea862501da1ec45fd85ff02922e925fdc71703c917fe3d8833703ca03b403e83d50d62189435085ff04c22e964278ba4950301f43128d711bce2a0471749c780c6017427645ff8e2e03b44e34337900a0cdc8a180951bad0a5614a85fe8ca336fc0668d6a866f20140f28caf0d621d2419b83631b8637a438b8d1e866f172c3a3804f03ca32bc38b85ab0c4a189c40c83910ff202745be833712f625dc328898896fb1ac43508e4f1a29206635887490d420d945be8db483cb0794a3b8818929f142c2888d9e90330794236c07d07aa367465041e588da32b4a3c87b103ca164403e83d50d5e1a84a7085c50292298c4a7950883cb51e42c88d931b861cec35387470e821cd4a7085c50292298ca848ed5109e01bc40c833d203207945fd8aa2995b28fc589446d88da1ec46568c3180fa0f5435786250d4218ac6588d9113f612446184cb19b861ac43a4836300fa0f5431282f917e2052429d94aa995b1f7c23685cb14c6093c8d24ca180fa18946588b12909f01f41ea86a10c56080c14748198d621d2435082f904ba2fc20f7cdcd01a236fa0f6cd2b00fa0f5435786a1092218947118de715e62af40d48a8c83cb0c0c65641cd994207bc0f68de4827304e46e94043808600f46c2404180fa106420d8e468007010403e8033102e2064411884f039a07940018deb29a635b24e3c3330662271a51fc07d07aa28fa64fcc9f0711029e35386a1014e1c625e6c25514052a0ea4f8bd294df1d24312862b02921f7c53746919b76370c6b58a831bbd101e10282f30225034e3ef8d8a80a730ac2e380530ff21a42029ca470e761d1c3418685080e15443038bcd00a604440694cb380fa0f546604caf9a260524665413982723702650c1ef1c01327e357862b0c52056c4f349c7938e0e3a64dcc89285132666e981331b4902be0a480ae83cf07b40f38de0992738dc59e41bf837e1a1a644c01700be04524d5d67b01ce26acac3400d801a028c2e488070bf204ea643cc191b6914de35386a10a6d32060318061171904c66e081311b4931deac3865929ba266262ac59b26ad1a463c690968a8f1ccc2e2453f8a8e14fc488426d84da1a4260ecc1d18a91c1635686b30d4a1c122bdc47d0b9514de29b857a98db1f148384c698ff24e22612c60519ea181a34fc69f04b6309485e81c498ab180c89686068af70abc2bd4c539e163a240b48edc83fb07f418c4c51812616740af4c4b9ea6326476f4c3d803e005400e821d1411094638182509873120ca314c359d423bdc0b48f1a890b1b2cb104471890a11c2619d56114f119664cc86592b0d30b637586ed0c09306e14483f2939327241b24c118eea50643ce4bf98f0a2fe2606c0750d0d300610d92a097f734c46df43458f660d125fccd610a9d2fce3088f4a82371f0406e9557029231a208cc11b023201b4a71441581be1052092c785024922fe38088be97d706f4365847d29fa21425ebcf5917ae3d72534c7c72d0d25b6357896c84b3091c12c86b693a303bc60b454d8a9a012c4e8412f825e29a40998eb083bb189c0ee4be9883e32225eac14917a91dbe3b78a6297bf08644e7427f84fe2cf2092c11b02324e2c0924bd78c1e3d5a5eac21b0dae1a7c61286b6979f0e241c782c5136a1d241678bda8acf2f542b38bce97ab134c1ad87df1eba183c7ac4bcf9efa1f7c7ab443188623d0a5e2c1a90d7e08ea5e1c6e31cb92ee67fe8b8a862b018402f833b06292e861cd8b8b1ffa4e5a373c6e32729154e3bf85528d1b32ac37344b5a09612d448e868d2c612e661d082412b9d216e42d891c972f011402581ba815b1bb476a91f301592e3e30f86e1146d292e36182a1041e08da36fd5f9149512ae36f83f1115a23dc2558beb0ed914ae1f889330a5624c25c5c39b226906d60da948096fb578412f479181fa5512295c8f7118a14ac3b641fd83fa0c7a291c45508a6148c014467b8dd21e4433d810f084e53fa2d1d1e30f9e1b0c54b43c98eba0f22244c04f0b4502260579061117e11ec24486cb011212325b9c22126392d1623982b0945b1f1c5164afd87024e2253fc381184d222e811888a94fb17048704a798892465a535c225059a068a137c26d04de3e8a117c22f1f4d25b63e286a30d561124aaf416d9e1a05b476f48b191623da20bcc96d1e1e05e47694a69825e3afa531c07d07aa30422d3c9dd0b4d059e53185632d710406080816694c733ec68c4a5d83e607d47df4a598e9227ec17c4a559b6e05bc6be416b9e263d940b58ee69447288c52a8f0702d23a9252ac16b02de39fa523c7350e76)))) (q (q (ReplayFast.packedGroup 6 0x44a020c0e7000a1a9c3578747028a082c58289ab0529000e034800d0fbe040c39a87110c4e18940a4862b140601f41ea86b10e920d8c0208a6f0f6a000a020cbf103d9000e034800d0fbe040c3888625100205243158a030006371ca498dc280071ac43a4836303de0c141818c9903ce01041d78267000636f2081c149000a1894313811914de0514a5b8071197103d621b83de801b061c00640e9a2361a1a069d42914c6362a006c005001a01a460c824b0e921ac41ae86a1292a0974175400d80d2034c00286b118322794074800d29c236d2006c005183201a435886a1001a50a412f40e980fa0f5439d87470e82189439a82ef12de01cc07a400d800a1cec35887490d420d941c482ef0019034e034871101a600143588c1901d236d2069c07d07aa1abc35080d328521242074c00501d219a439d86b10e921a84006c25f001a0c62074c20b170501a60c3806901d21a840a486a7040e1c64076840681d31f7c034c0e900d2052c35386a1055e040c91487188207001419b40ed8e92189431581e3038d01a607481ff00d2001435387490c4a1a8431580ed05ea0abc38c841b038e071468f8077090630e42fb85c881db03a403481ff0d4e1a840a682af0836213c727820316bd01a6074873b0e920cac03494b11bea0c62034c0e903fe0caca3f8059000a01f4019873b0d4e1d1c3a487410d421cd421287190a6e03b4003813119ee040c4e2807b00d2042c22c88171046026c6b544258d4e1ac43a486a105ee0e3c12f83e1995e1c62195c0050d4e1a840a682af0af907fe00280e9086e2e340ff86270c4a14dca5b8d6881d3061c19580e9000a1d24312862b07c2052421282f5038e22245608acd159230ec4ce8e54884b03a41f081490656213c20dc6a70d421c64203ccaf03c90f8619580e929c21ac43a483630d4e1a8438c8caf04c20baa195c0050656446c19bd2dd17190cae074832b040f0524103824a8657001407486b10e92189431385c729c20d8c0e88dc306560bd4a4594ab1a8222245608acf1dde2b2a195c625000a189ca5b80711b861ac43a483630e7630644038de91b8e2d7432d80c114a903a607487df0b56171ca708b07195e061c58384d3000a07442e686a70d621d243128c19100e20641b288651b8e3f140b38395177e2b7a074cd930b221f7c2e581870e22010444e81ef1b1a01f41ea80050e221abc350849100661cec35386b10e921d0431386291832201c5e78db506ca21945ae82d1014609546ed8dfd29ba42044d78c0307ee03a40f3921085cf4eac2d441e783ce10946f14207800a1d24312862b14060be472c41eb840e1cec3a387490e821cd418293991389078e42782f483570e5c571400981ba18943158d910c4e1c4c3a3873b0a9e01f41ea86b10e9218a495e8439081a404470c831f001253220cad495049504e609c804100fa00cc0ca81ab103a374a0d5c00500fa189401e8d871b0629c46bf419580fa00cc72a8d89007a2072085c1e3021652320c5c2071705031e1738b7c800b061c002403f929e01f2002c03f230e001204ec07d1bce18c47174005818e00fc3a4809d03560bcc002818b028e18943158d910d4206541f293ab00fa0f5435786a1092a450c13d8dd68357062c82b81aa832b00140c5803f018e02740ca41cd839a07dc0f58df6839b387c0f48dfe8357031c01f9104832b051c3a486250c564e2c1798d91040227ec4d08194831700fc063809d000a1ebc48f88890e920bdc03e83d50c4a03ae29d8ac8818f027401f824a814f18943158255018d02760758005014e006c1b3807d07aa1abc3a38cf11006201404e818b18e2025430385a083171abc3a3827b228616840c5814f0b9a38945f0895b0a922c6a075c0a71bad031e17781c6814f001400d80c7000a051c08a801d20aa4f2c2ba94ed086e38a40538a62818f031c38b8005018e03ac40185ab09a6006c3ef81ab01da027403e83d50b9659642f141ab8aae06ac401809c835718940d58627228e2d0c59d8b25169a184c3be8759251906ae49e8943101e204430996a481db095466540eb818e00fc3a482f70fbe001400d84330d4e1ac43508627071e097c076848307c230e4a64801d150641fa063c03f0e92031c48f82f70fbe01f41ea86af0d420e3c1278ca6818f1a8435387190f5e001201fc7b3000b01f41ea8005148e00fc0d580c7061210d40e680ea86131d240398406839b06ac01f88050399031e0d5803f000a291c03e83d50d5e1a8418493ab191201cca1484350922031a184c00517fe1f7c0d5803f039b01f41ea86af0d42326c65341ab800a06ac523874905ea522c18441ab835600fc0028a47039a2ffca3b41cd8fbe5384388947883570014523874903560bd4a458889158d06ae01f8005148e198c0d58bff08d906ae3a486250fbe538459c89730b8e2cfc41b8c9e807f00145ff803f00fa0f54075403f800a291c389803e832b05240c9c07d07aa1abc3508ca680a70bcc82b9104807f00fc002824a807f00145ff8005148e1c4c3ef807d07aa1abc3508ca7000a0cdc3ef803f071e0b445238669039a07bc02081390f2a01f40198ed51afa00f4899887b0656370201fc03f000a0cdc5238669008207bc0e686b10d42097c0c994790fbe014a01fc04103de0cdc0028a470cd2073435886a104be08ac6e68db71b7e) (q (ReplayFast.packedGroup 6 0x1ada0c5c0030e9905ee05282c1139105e6001944482df451c3be8b2482974d7c1fe41498dde572a09cc021004e114c4d6413382ee55c41db956e826347fc5844123ac4a397a08cc6c70e31044ea30892a821b0afc18d410b80460042081c2b9058903d62f685f3163d035e00180d7047903c6ab98f8481db000c1d840eb82f222c2074c77514a1039e07380e902e605ec74040e981ce3c5c0b78e9881cf3da471a8f0e81c355b46d340dd8006532a069c0031d8d031e0019436815f275c16183888157000c2ca8e14814f56fc56b409d8dca2e6203ec045143901a62d3912480b317842c040538b5a3992027c21b09a1001e2d68006800b1cf40024043870231a2020c73d0af100fe2e0886c806716b45db400d8582286a004c1330245001e3af88a6800b14044f64003830e000c02f8063000a15f40044003800601f41ea80331b3a0034219800507be01f401f8ddf083a003400183d5006636742198041000a36342be8511029a05046e080071b4a07dc267403f800601f41ea80430067010401980050c4a189c649804f0b72014a019c00d000a4b9c6ef80051ac90036001800500fa0f5431286a10c4e1cd40198c93001a365c02080590b7616b4285803f2852450c03487e1014e23a45974069800a18943138d5107c619946a340598066014e70b8052801b001431386250066324c020804f0b7216bc029800d1a021994681400d800600cc020800d000a189c3128c93009e01f4234814928ee450c0558d6a80a7001458c404f95ea001457b400d800a189c3128c9312b600342de8b1a8067377c001807d07aa00cc021c7111b3900ce3888003000a51dc7198041082200cc5f040418006375a019c0e1015d003600286250c4e3252001c00300be018c002857d0006002668b80051902012c02386250c4e259c4c1897712f6199407840038066003447280330e2e00cc001814913f60164006874900a600cc0018149001a0514021966b14c61712001c0330e2e0164020804f00660034001800528f22cf4004806925921e5c7174069800600cc02c804f001a002403486250c560acc085873b0006016400687490c4e18ac1799057085d01a60028806801351e4002873b0d4e201c3fe830500124b246e14009a92a002469540598066003447280330e2e001400186a70fbe201c6d18005006600340c580410c56189c39d86a70006013ca3c8b3d0fbe201c3fe827d039a0af481e86af0e8e093c2e385a9175e441464b813b0a3604e2020c7130067061c02087df02920164665803301ce003202cc033160d013e0068003000a1cec3a3857307be10a461585548067003400280f5001a01040818005009e1c44312865100061cec40081490c56280c070807d00661a9c357874728f22cf415e805914de051458283f70086152c263839f0276383c7258e531be2326428e8be880b3001472c824a809f1f7c0204043801a000c357874705cd01060c38041009e010c0068003000a201c0ca86b10d4209843128ccd150256dc6f4404f800a00340208625018e201c02782ef2105013e353800300821a84358825f1b45010e0208711032501060068747000650a4027400d830e000c006804100b2010c034814913f629640698889000a18943138ac915962b34544809d0cca044a069c14914b227ec00286250c4e1c5c1a294791926365413f4069801a010438b819280870034021800300821f7c02c80050e761a9c0348d8f0ffa201a02cc00500fa0f5439d86a70d5e1d1c3138a850e2a0824a3c8a6308562cf415e8d0b1c66152c2638e0519e60fc46624043801a1c5c0a481930083000c00686250c56364402087130e920be403e83d5195e03ac002834528f20742020c00d01ba18943158d910006001439d8749049e1f7c403838f07160bdc98a9574801b1ac43508041001a010c13080ed03c9010e02086a70d420f82006c7df0006001439d8747100e349c0068d8f009d0036006804101a608ac0dc80e90fbe1a843538719195e19442e58459037a13ac47592450ede04b402180591bbe07c48748d6a81d31f7c0018daa81a71f7c35086a70082000c38c8caf0d62097c002873b0e8e201c1c58d2706a2013a020c0d30e22010453182070b95010600287110006189431380e9040a1a1c21b804081d3034c07080030e761d1c35887490d421cd412e82f91fda02b45cf83630b8e20045f88e111c59034e3ef871101a6064a070c00514ed034e06986250c562f32069c7110e92034c17b800c81a7000c002807d07aa189431387350f6a52dc020c42b1965003600280030fbe201c3538d228007000c00680e125ca2254882400d821a03a402080030e92034c0a489fb00a601040698003029227ec074800d028a59ac0f240d381d2034c0018005183230ac3a4873b063e07ec5e941139be608cc6bc40e981d2043638b800281d3000c020800d01d205244fd81e5029227ec0868cb081d3000c020800d01d1042e6c8819281d7222407540e9a9c230c2034c07d07aa1ac43a4838f1b6a323c0f58c828083000c38b87df000601040c980050d6259dc64340418006093c0c9400d8e26000e0c3800d00d2000c3ef81490082332c073c24b292a0792020cb0700070014312862700064b74074400380d200343ef8103000a1c4431386251002000c9d08591175e01045378309181a) (ReplayFast.packedGroup 6 0x2f645e8935123d625ac4aa836706da16349c789588c9f25cc48789910dba1dec302860709f2193c2d5869b145e256234dc90f132216ac2e69147127a203c4b1875b11764bfc1b3955d1291193e81c8892895325cc2e6890f1322451c49e880f128222b443586dd002e0054022815d23d231440b185910032134c47e895f112611a430980b5074a1ed4254869b0e220ac413a83590c9e3aa247ec2eb19a625244ae85bd11f924be0258045008e38c245bc6e9116d243e3e4890f12ce017c02e818d12e632ec4bd804b008a011c2ed897123d224bc4af83f11dca3a447bc81750ff23d824b8c045008e25c2487c05f00ba063400b8015008a011c487815f12e30cfc51588031831258600b8015008a011c0ae833f0ff228aa4adc6e31099016e361805b0c251a462e8921a837740a40ad8159089e17dc3e286ed0d8e064c236845d044a0ffc34891cd0375253e27c87c50f0a1f324a5c2b31ce924ee03b829b056d24b644b92f28fa71f4c9e0491f814a06740c549178db208640c949118db2064c10e8bde914f25a445348e98dd60c62472c5db1f0922fe9dc856c916317849ca48a795ca22761bb836d15751ed62fa86e3016a1ed206dc21901b511862d881530baa417452488d7126a24ea225c44b003a1a9c05184609133023c24a80bc9127271c00c48898c1a14ea43dc7c10d920fda13fc0a504fe49ca093c1270f9d21b607d85312a91215e40181d0882b4c9420a810e84130824881484f95de054c56948498b2e17221e6c021079a341a422d4c903f63b52421c2bf031518ee366863a903b1b241f0474587221d1240cd5eb23d51ff600d92728fab57fc63747d3a57e5a7a3dac4a7115a5b0a3d0c06b05e91e5e3c2841a8edf19d48d593e729e91d360b08f168e931f640694747a6b24ba449f4745829e1e3a1b8c5e107460dc40c28649125624f480f47418732444239dc4f30d1b174c346408fa54a023c06143b9926e204c499885f046e29041dc47358eea4d649d492088c272abc5518613156e0db439a892b28a11cd65518613156e0db439a8aad045a2ae41cb8aaf1ff6413c87c8b59156617642ee8aab02522a9a309c735155a2a8c1168ab9072e2abc39d843515561df42ec87eb127e24f446290210c262a942e08285150e4b0c0a78a7d1552414c1f788ab0c0d184e1168ab9155e1cd4556873b086a2aac3be8aa3072e17643f5893f117a0afca03861307060a1455485ab09e23fdc6118ab08c2708b455c8aaf0e6a2ab439d843515561df455183970bb21fac4a18811127a408449f88db118a501c543940906d61b141a18d4b0e5a1b245538805156a157c82585250cc60fbc21284d328a6184a39dc22d15722a8c5508aa91a7a501239acaa3045a2ae41cb8aaf1552054c3c746578b620db49188582845b195c3fc822d155a0ff4551816102a61cce1ca8a5e8caf08b45568aaf07fa2a8c0b08153030e175478b422d8e6608b44008ab7155e2a8ca038aa90b7644241ca85db155610d484e865715411cce1168801156e2abc55194070b9a516c884422d955e155c1168733155508b640084350bf22adc5518aa106e20aec55783fd280e0e240c38395045a3d742d585df24ea301c55347338ab22aa232bc14f0cad1c5638181928e0b1f7c40346b78d861f3a2f2c77d23a2179427a8c288d630c9460846af81d22cac3bc8b528d4f087444946a1abfe2b9a266c6ed09991a7636681948d2326dc5f28028864f0c249039172801f054c3ad82bb06e21f54007892b0d360c9a347c785139e0a52047c08f03251a1eb1c8a9e8cd3187c370869c8cbb562c09c420b96e6082a32ad22b0522120a001c00318d919460018c1a8a7f000c29f45478006151a31dc0031879105600184148c57000c60e4629800658ba313c0030e0918960018b4484a3000c128460d800629a212cc00304b117fe00188be8bd7000c5164089800602222f1c0031395169e00189fe8b03000c496457d800628122bcc0031775139600184e48adb000c3a2456b80061f4a129c00304a50ac600182b08aab000c306454b800617aa2a4c0030d1d150e001894a8a83000c648453b80063a8a141c0030505118600184608a6f000c70a45358006533228ec0031bf113ae001966089a3000cb0642578006095a267c0030f41131e0018bda8963000c63a44958006322a241c00314e511ee001856a88eb000c4d143dd80060f721f9c00307e511b6001885688d3000c95c423f800608fa226c003274d10e6001865c886f000c4b0443580061cca035c00300d510ce0019524885f000c48b44258006329220dc0030c750bb600182ec8823000cb3a4407800656021fbc00314110f8e00190f287c3000cb3143df800658fa04fc003013d0ec6001906c873f000cb0c43578006548a1a2c00313d50cde00193dc8657000cacf4319800641aa184c0032d1d0bae001910e85cf000c9ea41cf8006073a15ec0032a610ace0018842852b000c488427f800641d213ec0032965097e00184b08497000c9df423d800652f211cc003298908ce00188488417000c32a42098006150207dc00301f5081e00193de83ff000c44c41fb80064f320f8c003047107be001847a83db000c9c641eb800611d20f3c00306ad079600190a681ef000c07b41e38006428a0e6c0030a85071e0018534832b000c83e41938006))) (q (ReplayFast.packedGroup 6 0x1d8430e87bd087e0f6c2d986bd12a613148d8889f00a2239c477841f0c1e447c4608ecd12ae04dc03f810714ce002c46685e70ad1002e067802d116a209c26f80990942127448183c50422002a09bc4f30b660f6c4ab81370a25162610982bb07b620ac5d488ed11ce0ed443441ed89e6084c15d872b0692220c44291a311ae405c28885888307060c74a406390022c745898b11131a2c44031837f100a029458986c90fc216ac43884ef09ea02940f68b0e90e30b041bf80a510e20e740a7858b06c62c64408869b12125082031c9bb100a200403186030ae6061c4dec8c31f09018e4028b19136e1dd456089bb28be24fc46d90070aae5a7c331894510260c941ce86c910022c443e08b13030e2e9c1df836726060a7c9b2821b27022f540318aeb0b8a26e47a694152861018e0de860500b23d3c031941d060a0c1c374968c937733444dbc8011639263646b839d0b150e8e222846c84833f0c1d18240823319fc08c44f78b1616b49a644eba05240ac3eb87db09d5136e2ea85df18890f064008ae52b220f044dd8c5f0d8217342fe85f9188e319c4c68b12878356441e085f90bfa17344db8ad487830f0440189bb18c24b8c49a88110b7a411c5f68c42878356444dd8c5d0b7a200c4dd8c6125c624ac88f85cd244613dc39684ef133648b449b8813126a204449888db13e21b04a10861709b60f040f88c0487830c941bb969f078234ec0fa94ac93772b742de85db10065a9c57149b98b5e16cc58949b78b7a411c46f8bd915b526ce3ca85728f9716c43e549b18eea14be2d6873a83ab056c29741b183aa06c2123c2470e11259e2d68ad692172b6c56a922115ad222e44589669187074448588c281cf0cfc07393c7089926be10c8ee2935b1d7c91b85128b0f4c5c2c3843f15d526ae0e08d549347128c4c4430d857e029409d830d0a69268630186050a8a561a467c8cf2a96014a4cec77526b24ea43cd499189a659ea4c4c7930a91260e03882e08a3b036428e497b8b56459c13d488d872a0eec324888c92ef1bac34e49738f9202524b8c75d0d820ddc907496b9e82033473744b18d5a1a9406c81e48283006c0a084b092cf1b94503496385760da404e496184360e0493c495f8dae4c94704829692bb10d43034959866e184a4aac07903f512d62d887510969252607b925c837713bc90d4015802a06ea48fc015123d244600a891088970054225487b802a21ea353c0150d4d1a3e00a868e8cbb005432e40af802a02ba09cc015027105ee00a817a80d3005403444b3802a12ca050c015014123ae00a88ea871b00541c644c7802a131a22ec01508b900ee00a803a925f005450f400d802a0032487c015143110be00a842e91fb005450b42e9802a0ba245bc01514290fde00a83f6912700545004891802a27f2443c01513f11ed600a89f68d3700544fa464f802a27ca308c01513dd001600a8004868b00541a242c3802a0b0a2f1c01513d1067600a819c8a5f00544f34521802a529228fc01513bd13b600a89dc89c300544ed44b7802a2752254c01513a5128e00a89ce83cf00540f3433b802a270a18ec015137d0c5600a89bc856f00544dd420f802a26e20e0c015136d05de00a89b280f300544d84061802a26b2014c0150051017e00a807880bb005498787c30ff21fc414a86cb13ba01749518801014a1bac02f909b02ee57ca02fc015052a0b040528225044201842e383cb0a06078c07d832f065a07f4475805f00e230dca5383e88307184474941778c1a092caa2405d802a0a5437587c300ba05ea086c015142a0c62031c5e303d60d6a030c5c7009d017e600870880bb13f404f815e80af1bac0c9404b87020d8a024c77b0a5d011e3be92a8808b083c5c740198b56224200bc77517c5005602f805d0306005402b88051311005618a805713120174022804700c2260c00a8959074e0ea43098991002e252425482b705423f448f4817712aa164452b4017802a2564163801900ae262410d83630946017c024804700c20a14613833b1a51005619e801506d20dac4aa894912c2015c4c48019062a01241d795e70499005600c8315008a011c00a89910ff255c200ac33d13060c543f1801506420ebc02f805d00c2018c25b8ba6802b0cf400c805f002e00540ae831d022a35ea00cc315002e00548328057131224bc00c8983021a13841c287ff00ae262436b895906ce0c540258991075e085c0c4897b0ef61b74443896b0656257c1f8896700360702270c31500ae26241c083a70953252402e8045008e018430982b705423762086c0191306012402387870662043200cc047008a28ac18a80190ff2264200cc05713120c741bf8959008e011451585cd06ce0c541c887e326b224f44a187df2042204490e896b086a259c4b980190abe59ca18ec79500be0174022804700c2018ca3e833b064a314a18ac05f00ba060c18a8017002a0114023831c862b015c4c48045008e147c19f84a31de6201418a44a3a3d2015c4c4805d0096011403185970b2217045cb897312ba257c27684d50945015e487899112e612a43e4804b00920114023851f0bc228ac4038eeb1e663de48f4893900ae25ec4b38ca90a421ebc07844a98a3e012c02484a9116e25ea254c90f132225cc2e687c9008a011c8a3893d101e12a419f83910c9e334c4ae84e10b7a) (q (ReplayFast.packedGroup 6 0x1b9410a87e9021324ac45d8b0e80b702643658b2915b22a44361837300b61bbc1c5884d12b61b7457f8b2509c6042433c91e116421c64471827706322c7a084cad9072e1a642bb8b2701d21d448ca872f079240ec9e2893105722b0c0ab8b2281332ca4576809916461d6456c815515220dcc35b892b209e3fec49882130212184c360838b072e213487d8fc316b20d0c5928ac30fca0ae48ed93c5164e055e331863482ab2bb4084861301322c8c3ac86c115b20e5c1b690fb23c62c9449991db278a077c8d18b270cc625940d2941082131b042848ad881331b0456c80990a12184a04ccad901321b041cb884d06da2a4481d8b250ef643ec4b88751158628d459340998dba40ec592409795fe1b8c04b82bf072e201459380e9218224fc04c8aed02aa2a44084813682ab0e5c109836b1f9d02661cb86e3218224f4810893f057e1b245908137021202642e084491522184caec84b2812f025c561409b8136041c5484137963e2c843ba8795161e230c297410781d22c9c0838ac3057e2c84aca893f02122c7c58788c31361042646d82850b560e0c2e08b0f15da1e6c19082f124a62c8a083cb210eae1b941cd89090d61026e59086e501d21f9c04d89451026250c408810715b20dac5c541078d922f042d588c30c29026608380991281041e5b48805164d026e5618fd1164d0266548886b268d025e58788051a7a2c9a032c2e705d1014e88e800c809f20145a986cb15a2013c1928b49163a001c61d8b370b8211240298ae707c2061c329951124b2184c586815b016a19dc9318e9480a7013c5a48007166e17044028b5315a20c943e086cb05760da40328a9f00a623b41ea8a7880cb013c5a48007166e2b444028b5300ca0f7c3748b4f1fa6184c3bb87d280cb20145a9806515a202941c18fcb166e2c7461d809701322b9a04bc06515a20e0c40280a51f962cdc58e8b412c9a2d4a032c2d1009e2d244028b53000e2cdc1ef82e70c2658f45734053864a2a7c2ff84e506ea594c5a786e90e32198c89e8727103d013e568880516a60c943e086cb00ca505402784e3057a560c12392a1030e2c74a1794b90b7d013e032941515a220145a9875716821f043658b0d009e2c7461d8053012e233c59b962108921c4412b90be812f1f0412a825908f258ea029d4150e021bf49e78255217d013e032941506ce2b444028b53064a2a7c1c2804f0dd21bbc38086fd279e2d3c1fe90bf012e1ddc1508b1d034a08d442d879a809f0194a0a8385009e2a7c1b3876b15a220145a987570f821b2c18c8193166e014c367963b248e28ec0cc81a50cc61c443898b4f09161ddc04b8ed52d3e0a5c49183fd10be5afa029cb4108f22c7461d88ce809f0194a0a8ad1100a2d4c3ab8b41009e0d5418a83d5163a2cdc61d805280cb1dac568880516a60c945a086cb0b56170459b8b1d1876460c470942080170ab410b8c12800f2c740038b410b5a026c5738ad106d2002c4958805134a2d52005c09b15ce2b441b48b1d168216b4acd400781362b9c5688b1d09e618b43b1800716a6019454f800b0f82129461d85ad020e447c8278691278225645864107864a21cc45c891b2b3a144c318879e80172b9c5688b550d76002a032cb53131e262c22c81a90d7e0194ad0409b800e15fc3e3809b020e086c15e8e108137026c5aa86bb163a18b43b180070212086c083410996aa15fc4ba87c709e60af4a258b0c820f026c2bf85c7000e18b44508e1101362d5435d8b1d000e18b41bd88a1130e2c3204dc80515a22c74003862d16a60c942528c3b0b5a026454f81a906ea594c5a781d90392061c79687051e4d026625287c704360af4040d655161901fe61d942080cb019440a821306d20aec279861d0f7a0a9c154808111da117c1ec83d710ee21cc083885f209e20840848bc506920f1403f8155104a214c04d880a81030aa415380650d7e0ed419191cb020e220c1ec9514801f0ed411b400b8b6a003a003cb1d00162b9c57d85b307b610fc279800715a21d8410d808111aa234c46b91a3117a24d49b3851705b2198404c8b5481032bec04088f281330e0436b921e810315fc610400b95f6055c45c88a30016065c3188ad1034e18bc01882bb000e08ac3b0843f163a13cc2d9935b12ae04dc289846b019e0b64211898f102e208c0d78099010218e20cbc15711ce2bec9b38b1c82af2bec88f965b1639026e0e98620800f002c56887610c3a1ef41088b1d09e6001c5098a0f16e230fc35f81a905760dbc10981ed02ae47f4663823b03ea041c03f809b0212209416f872b10a621dc43981552346413c410863723960f5c405862104d2074a0abc36f057606a435f876110ba218444d8875102218dc16f850f0a22508465b410784260dbc15d81a90d7e13cc3b0881b101a209442083c5020e101411d885d10b2226c283904f0692055c40a81d30c6e065c1eb880883a719340e9440580fe026a1e2c21306de0aec0d486bf0ec21cac5138157013507b6279866b0846107465e89ad0b6a201465f407f86de01fc22181ec800f084458e800b15a2198c0038ba3078a10145bd849d267a20144f1449d8afe2e445c384d8800f1af40d4800718f20dbc2c443c5970a2ec42db8ba284232b4458e8afb153e06a4415895111e2053c4319307029501462f3924280172c7457d84f315a2) (ReplayFast.packedGroup 6 0x21942fc967d021a269c4538f5c810f021ca6783910dee40a4815814f0b560dcc55e961f159e178c56087c3157618fc54483370c26095c8ad8937113a4ca21b9cb7906e61bdc3c587c309d50dce22c8efa84af2aec10a889d068d021e4008acf299e0e440068ac50b62021c2e481872281021e2fe8801159e003456285b10f860af412b8187010e17543a6436f801a2b0400a866d15850c4e0098119033608fc23f4015900a2b3c560800d0f0a200c5688313157e455c56585e10ef6451cb49893d158a203c3e2902909f240ac2fb8a4d0b9647cc4a5854f15920054b564313959e003456885dd04b247fa12bc5b10f860af40a98087157502263b58ac90c5a1e542c885cd0e622b043b8825706de022212bc62d0626095c3658449091a3acca6f83e929fe01d4565866520c6199c006436f89a6003461d951316d10c4e12b8795029e1b2c2249469091a15ccaa7883107be2b44309877518f50a760a785cd0f8a18440c58abb0572224444580910af2184a12cc93d101e24fc45e875b0b763bd452688bb158a2b240568acd0ece190c44e83d501a64cc456140ad8b76250c4088d0c810f086c1108a892692184a01fc4e3088a1bcc402829d159a2b04043803f01132004568403f801a1f040fd861318761d543ba803f2b2a094c49f88af021d021e4028acd0de62b0461d8755001a0a743e084e310022b443ba803f1daa021c04482ed015a09645c094db285e52e42e68ac31f8a1d1a01fc3130e1200fc1ea85ab158a174c2798a4f0a25076636c83e50fc20a145608acd03220e4c400804f021e07643ba93971ff6198c48d920886931b8c1f885e486871634030432b89c6597a191c0a5047235ea141c70d0505030606086ed03c909ae7d28fad04d63a9a0d3c7c5034d0c661b4888c85e30e7445842ed8e1a13920b1c1630a750ba63a98cce83ab05dc0ea42d98e862442154c4370bd50a9e06f8470836308640d8429d8f82132212dc77f0a5508be12d822e84ef1ad463b42598d6a196212bcc33090908ee3de8408846f058c21c42358d961232044d2a1011106760ce891f0ad6128a116c3c70799084625d84830962097a0aac50f08c62baa089c4290ae9041e2168481295e18f2006c1d1001a200c5a0400d820e0034596839d0bda084206bc113129902c6b2286cb0075003608380b115ba0e5442b8b41001a2a544ad884d16061b7459d81291642132c894400d90ae2d040588add072a041c345800d0c26085c1ef855515e22c0c36096a10dc617d449e901b101e192459e91e30c1502c605880d70bf6559206bc00d0c2602c4227846d0d8e2ce425282eb2592041c5a0839d1b5e478c59d892b02523fec8948b208163041c0068613044215e457886c10f8a1bbc2528b03087a0554058885716820e74b5086e30bea08b44a0893d259222b4407901b23c6129c59e8b3909a61b1c06b811882ab003430982210dde041c11a83ab10ca200c8b9829d16422cf454a81cb129a24cc47b876d02a908d60068613044215e4578810716820e74b50893d101e2e6c589422d801a5894309400d83a2215c0ec8add0f8e1294083800d158e1d741bb82c70f0e08b459c86c70c861d9c3e683cb046a24f440790270f9e1f4454a86c10b56086c24d8af1012a1e5c224862b03aa169211ac22d16721d9c0ec8add10ae2d0416386e50732542c3f78b2d0f2e2c82116c107001a2b1c1bb875d10ae2d0437283990d76478c6d7920f12562cec3be8ffb12722c84b5084031605003642b8b4103b22b742528107014a0b041168797164244a449e880f046a2ce48f1800d25920bac3034235820e215c5a081d915ba0b04052822d0f2e2c84894894110be129451a8013152a4b240d28a4a801b041c42b8b4103b22b7416080a5045a1e5c5909129127a203c25291e3254e0d9c96485ab2092083c0ac8787001908b642b8b410732041c5968c21042107660e88803045a0854083836d07322d04372850921621fa43608b2d12562bc43e284f9086a076456387d1057616ac24b809c845b041c590885716821b94284884d0ab61aec54a8ac7167228d40e84211907e2c4a0f6c3090c2507663ae8751158e15f459e41d3816a184a0e4cb190b72411a0d7c5b91631069e27c943f07ba15420cbc7ff1619055e19183ba82ab1bd459d41378fc6386a084c82f05d9041e2528b3e800f2d240038b3681374b1c47f40998bb60e540c38f530ff23d7202dc05b165602644018b26813302645948ad906da2c8404d8107163d026e02d8b2b013608b459095910b9a0eb404c8b290f1a2b641b68b5d030e2bfc1ca8f53017e0e2c1cf8aec81370264594879515b20db402d8b2b0dd6026c3668b212c7a2b0c0f881370211041e2d8936d020e24aa09bc7c31642041c58f84ff0a02061c58788c30ae61a9c2dd8f830b26064a083c36d0b62566a04dcad90726085404c8b290ea20db4548838b0d860a8435b812723ee0ae41dc8ac28133016c04bc8011655016e0838b2701d20264548805b0d922b6404b839706d62c8409b844f02aa1f7c04d86130966053c961915b128a17843f5409b812e113c07496b51fb2026a0aacb27164203a458788c31a7a2b0c05287e10b562f8a083c80500b5026656c805b012e20143648b27020e184c10b832b026d016e56c8b290132016c1b683971642238c58f83df0c26))))) (q (q (q (ReplayFast.packedGroup 6 0x2cda0dac1b513550e865998b111a7a2b6a07fc0ff019d08261cb91c91f85077e00283e70b41062615f8bdd0312077c104804085af18cc1c083a124c64b9c16b8f47038a009ca3443a194fe1ce410d838106ba18cc7b68f4b1d660c1424f9651014107ae0f585271eda143475e426b80460074125806084d3496474683511d1503fe3a582c901fe221a0f5c5270a16144475f40cf8f26106a065c3c10c250316134826a815307ac3684083819e020c0658ddd040d020e0418e990192232a041c0cf10960e840678083018a377405483a1019e377435a88448743103c067c96b1cde033c38b8f7e815307ac05440cb9efe032c74c435982c60d641a1c09f14da064a17ac7b30f410ae661d823b8b5a1d543ba85d3047613cc5fe82b919560c8417a88b92b590bce690805a851f10d42b9426fa90a40fc469416988aa00a20a6c77518761cea09dc6fd0e0e064a099c6c520150396160911d014a1f1c1af83631066224c35a83430ff6062a06ec187014101ce137814d05e6039409980a100e61c2c16080a50f8e0ce43018591096e0d7c06e88c31e263a540b48ee682670bcc385871701ca0a3c494813b02660ce63e3920701b20f84060428f8e161c0416087c705e60a3c1af851d060a28aa147c7c704de053417980e5014201cc403871717ce0a3c19c82b106b200d21cfc3b31eb10ce62cb84730b890a3e903881d239900d6147803485e70b040718bcb20be0bd2137c78d04dd0a3eab883b3230a3a32137c7c7014a0b040c5826f096e13fc449845d0e16167c02b426f8f8e0294160818b01ca09bc352935706c509be07280a50f8e09bc147813f0a690a3e137880100ba170c3e386eb04f632741478d270a3a3b2a147c0e5014a01743e382c1031628f43758601095e015c34e82250e221fe460f892c84df0394494813b139909a61378e9b04d23a7210fc7c707ee0446113802881cb0b0405287c70d362624069936506c60cec1584073829a02940728339100601cc388927280e7053407283391252050c402811100e5082e05287112d2d0446271826480e7039419c892902220b04179814d00e606cc38084c710fd01ce388814300e61f1c385887f0142189423e8225051d03960a680e50d0a57d2072c0e524961e143e3823281cb23ac402814d05821f1c401821f01ca2dcc1058363030e2124050421f8662200c0a68929073e038c06f80a104be201409d821f0af6190a1cfc14d125e57d20a6c39f24960b041cf82f5029a3dd21cfc1471eea1e1c3e3806a86f7051c050432d865a0cbc02f4373872e2a2a1b7c3990c250a6614a865d123d0a0645c88bd1ff624c49454223a3424e6414086cd0821073e1118495039e0a6214ed0fd0d3d081610287c7052a22fa132c5cb0141097e10d8bb284b3022c76542538d96124202bc7c300ad091e04f8a6d111108a6114816283f73d946428f6883b32d2457d84c5166d060e27682948163060c74b40ad8bee2c32043c6eb016100fe2af9425201100ce2c588110ba64a4200ac0ad04b22b140438ad10eea005455f85e9127a438c006962d1581005612c8ac5010e2b4401985ab001a174c00a8ac30efa13d465588dd26d22b0200ac00d010e2b4412c8ac50ba62b041ce84f70ac60054566403380661f0456787c715760964562808715a2238c00640338dda00cc01f8acf04be138c15e84452cde0f8c0fd824704a60764309425f810e2b4401f8acf04b22b14019825f282a18cc1b390b11575097e12c8ac5157a00340438ad1007e2b3c019825f0ee62b0212fc08715a20e4412f861307424b3455d425f8d9a0c2410b9173055a44ac12f84c1097e532417d8264807f00340438ad104b22b142e980330d9a00fc55e8993218648b41c891470fce2b2c37286130612085c8b982ad2256097c26084bf29920994a5382fa807f003412c8ac5010e2b442e980330dda11141f181fb1576184c37283a12d0a2b02019c00d04b22b140438ad1006600fc56785b10da6021c1ce8ad0807f021c5688259158a00cc4028bf7159900ce49e90e3127e021c5688259158a174c14e8acf00662af44798ac08067021c5688805159a1dd436488db117a0964562803f09c61114638950d1156102c1ff83fb1d662b048508032853b24f40438ad104b22b142e98ef51581096604380ad0f2a2dfc12bcacf020702b40438ad102062b040068563021b16ac00b41038112021c568800d20562b0c056855f0eea2b045f185b90ca62af2056cacd015a201456740ad959a021c1b78ad0811302b4567810301122af455f808715a200341f68ac0811300340568acf0112040e4028acc8113021c56880891586157c55f8b69127e17740818ac08113021c5688775015a2b3c2e08449157e33d40a78089103a31ec3094089810e2b443c980ad159e170477c8cf51a4213e455f8089053902b655f810d158600340438ad1002a2b345b485dd015a2b02086c08715a22afc00690c90bde09645604103918a154c7de8aca810f2b040438ac309e200342ac810d1576200c56685730ef21d544008acf0f723c0c2dd8ac5030e176cb558dd11f0a3e0c470891318321644081410d867a021c561800d10020e244b48098810f00340438abf021a2b142e8880310022b345679459158104360438abf030e177c4008acf10062b340868abd0b7a50d4971410d8dd6) (q (ReplayFast.packedGroup 6 0x2340118103009e0222081c103001a00d409b813d0b56170457b84d510021b9c5a9413d830e040c045800d1f1234840d78af6826f008c5844103801a008c2ef8b09001a177c0468023009e2afa080c57307b503ce37789910c3103862fc857311863d9205bc58d0a910236400808d086a022a053c5df1c4d022e4028801030e008c0e88a7b0ae626f2030ca7b0be100d60458e1b00c2029c01a858d0fba17e404581010b321fd43da836e814f1ffc0458023012207c40444091809e0e54571408b80c200d41c887c906fe13b40458257009e0e745a987d902f1022e1c883e50069018603080a5006a022c2c894c2811701841c892f301150236011895c811701840528fcb026e0e545738ad307820dba030c36f02062014027901910020f2a01ac391006a1b24030889321fa05dc1f0836e80c3061c40281d11002008c1e683d7086a15cc53d839d04f23e1201ac8050722008c3e080610e6e1cf4045808d0d5600d47f783f4811b061c1c8880500c2022c1f184f903a215cc28087c10b2a05741ad80910561022e27c81d10ae61cf439b87c111fa0d5405581870b3e0ac41ad4061a08201841c8808b07ea20140e8802311fa49640c381590e920d9c0118a7b0fb2165c22480231d3205d477580a7025621fc2b3408b9fde1aac8204061ab2201843ef81de80c3201401187c1079a0f5c5ee8435030e19740e8840d14f60e747bc8395189a2b841f88c64806b1ad4355845508a62fd444885230a02062a011c13d0fbe04f4227808b0046164485293ab01e601b43ed86ed02c611b403992670999008e09e880503a2061c40085c10b561f048148573006a008c160889301c214141b185cd0b1a2f74309820d0d5e230c0398be31baa39b430a8f7b15f62d3c22d8467078d008e01a8805027a40a40458c2b030e20042278023022a05140308b9505861cf407583af06360a1c0ed887a80c315cc61581870f82230c0b587db075e0a0c0464023806a0294402813d205215cc0458c2b030e200422787c10046007407b8061118605ac3ed83af05060c1c046c65118a637641db8f58806b00d4081408b811600d43e4825703aa0a3a045c0350f9202dc046813d030e00d43e487c104ae35ec052808b0b2216341ee84b906460cfa045c1d1030e066c461808b1126239402d408b827a02343e4803504ae35ec0cd88c3030e113c3e0859517ce03c48e6808b1aaa0a6439f82f90406141409e865d1b9e43dc64681c283371f2401a843504ad023609e844f0f82023427c90290bee1f6c3eb86ed19b2027c1ff842e811b075404640b7a496095a046c13d030e00d43e487c104ae230c6bd80a5011a16442c683dd047205aa046c13d0f9200d40db81d104ae35ec0c38801089e1f043ed86ed19b20afc0c9843305f2066c046967b00c210ac2ca832d064602dc1b781fa836f075409e8187006a1f243e08257118635ec197830d0a3203c40db858d0645075601a924b020506de006833f0b2207ea09ec1b7100240ac01a844f0f921b24376880504ae04f414281d4827b386c3e087b50ae6230c09e41d58f9200d40c38805089e06dc36486ed03aa095c05287c102c6092c0c986270452200470d8ef92056194c2b988c309a23e0c75f8e6d1eca1a5c2d386511eda54d413b41d58b4a16842808162836f00d452b8102827b0ebc7b2813d0c52288a01ac04f03aa00d41b4880515c500d60ea80350bee20040c382d1089e06dc1d78d55070a20142b988c31eb106de0ea80350bee20040c3804f05a2113c3e0880507b23d4c5a98ae30d5e0e140db81ec83ab00d42fb8801089e013c40e82eb100a184c5a986af15360dd45d04035889e1b243e086ed0326061c16883c9103a0bac11288b70a3e0754852860d09fe36b440287d7006a0b44121847f05a500d63e0844d285e55d40f2803487cf09ac35343c9889e20043768187009e0b444028b3d07b20f242b983e7075e35549d283851eba3d642f0827887cf3da42f082791ec90f263e083c887cb13b42a043e38fbe16921edc1d11186239459343d9879a0f5e1ce839518150f3602783ca822326d4088836487970e741ca8c7e878b16f42dd8aea85af20a45718acd167a0b5c495904f0cb64f0430942d78eba48d457b41e7814a4a8c0f3956c83d70db4810880f1ce21c843e840ff928633e2056c06318b5029e07f9548809f1e540e88801078a013c05382d107662a7c10d83250f2a061c1b38b1d0ed230ec163901906c6184c0a783cb223a02b42ef82eb1c4d02b658e82d103d6498c2b98677015a3d3a0f5c2d11f0a3afc2c882d707aa07aa1e5cc21128e2cda1e3c8110cd1013e05382d1030e0c941e38431009e21f21e3c1870f2a2c749318c3b1eb21f7c02784651f050f16053879505a21f040c383c506420f2c70d8369078e0eec59b888f11b6402458e9263165630ec7b284f91eb21f6411c43cb814e2b9a1e2c0a715ce0da41e58187014e0c94b1e83c5078e184c21887d507be21f21e5c0a715ce00e454f43c98f2613aa1e3c36902a60f161ca8a5a814f0c9405385e1073a0f144ce9302814f17841ce83c5133a517c49f88db0eea1d5c3ce80a7128a204c1df829f2d3e198c1b382d10dae4e04031890901a61dac58a82fb2af9029e16880a6878b17845d343ab95ce2bec1d58b1c87670dd400a43a1966e0e8400a43ab8d0e) (ReplayFast.packedGroup 6 0x12eb3784930e122c3421d84ab118e0782022c01f10021c4c71e8613278a1c5c3e0801d05da1b2428d802316da00341cb848715b6451c1a4893d15aa438cac1924115a5010e00f88011c36200405294c30b56007c3648391001a008c19e850521fa4bcc309839b00862cda01dc6c5008900ce5998b5309ea0e6c30993c507c24d7c5a5843b029e23448a3401f8a3620142b98023006620044028b33001a157c28d8b6d003e180c7ee403380662004006855f100a173c00f851b0046180c7ee92d91ed100ce4028033003a2a6c1b5880121622d4a019c03b001a2014571880115ce259c019403b8d9200342e7801f0a36012c00a804f100220143578b530b161fac46b89452482204c57b80810c261bbc1f08221007610ec9bf83648103007400a804f100a2a6c1d9880117162d4a025c6c9001a007c15f8ef306fe496c1af85ab1002201487e8613029e241c5a98043829e0dfc052801d004602b41378896803f007c00680430b16235c92088c91022146c0258805118501de108865480971f8c00685d90efa061c011851b0c06012c04184f52262149429496af1f0a186408f8121082601dc3d987af1e9e3e340fb8ce90ce63b0c3918f7080ef061c080404b8046146c3018187001a00743e08795009e157ca10801522623e142d586c9023a01dc14d8bc1075e058422386ef1e2e4e641458289109e0af444c4043803e00342ec851b00462014599855f00461f8c0c386030ab9007e011801f10022cda00fc00d0a36008c2e78801003e20145a9855f0c06007454f861305422994abd8043213e3e12021c01d1275007e00f880100460e9c350401f803e012c00685ad0b9e010c01180628097003400f85ad1639007e27a800d0b9e00742c288d922b6007c0258a9f25862b9a025c00d0b9e010e011818702c214e200fc02300c613d400685cf0b0a447c46e800d0ab25abc006401d900a061c00f8023003a0234599401d801a012c04085af087e007c02194c9003a022400a804f164e2d4c92092712d36235c36d86e51612162c08d861307221bea040c023003e023457b404b803e008cae296510101010e40080230086053c00f808d0095022e38a82608097003400f801d00462c9c599857116a6011c1c88397259a2b8a021c01d0046012c02186028113007c01195c48087012c021801f00465714040c00d003e008c040404b8dae0224045821b04be012c1b0826304020c3c1118a2a8117007c011800d003a016c2ed808b011b013cae280148117008c59990b315c50226006801f00460e0c1c08081802a013c599857115ee2b8c21f8bc680f30cec5218322803f007c02780152bce184c00e880100460a142d5800d00f22cdc58f8b110736423203cc01d003e013c00a88010d5e0a1446185ab0706003403c823b0102007c02780151002003400e88c3070608ec36b84450dda0654b208ae680f32c3c58e84f50d19007e00f803590022d4a00fc01d164e00340118b330b9e1f0400f8b09066e184c1cd8b19118613da00fc01d001a008c5998b270ade5a6a00ec01f058e008c03c8c21003a0054027801f100a2ccc571802302c2061c0a987331e2e00d43024079803a01e43ff802302c20054027800d030e2ccc57185d502a614e43994079858e007a01ac3af1aaa0b2416581c0804f49840af80f90a99007e00f87ff003a0054027801f0f16003401187c116662c642b78027031613f42ea803515c602441b480d4806b1b5c3e08381256a012c53f87f706b1009e00e8015009e008c00f800d0ade2ccc0c385d5004e17f45848441178e59440c840278fae3e2200fc01d0046007c27e8035001a00540278b531666009c5718369216100d63e08078804f008c1c092b500c61d14025401f803a009c025801f006a201401185c5030e0f6478780891ecd00d6011801f0b8a009c025801d030e0ebc40281d1006a18147088f171f12022642789b9074100d63e083090dde0ab410b81870dae06d44d591170362076c14b895f098208441b3810f181e159a00fc027009600d400f83af042e1f0419b86d70dde0c244aa948103b6036c47c8255052e1f7c32a89832409007e013879300961f0404486ad0d6a085c35382d907ea062c00f876b07a60ffc19595871c121f5cb374089809600743e08805057a0f6400f40798eca1e140c5404b8436012a01ac027006a2bf43c9801d0dae008c3e088050e061c5c15683d906ae007c8f984451702245c4d081fc806b0ab44b083ae804f1b5c01187c102c2057c04f8381010a1c0c4d4401f8046061c3028e111ed1007601386d70706007c4d782850f82008400e821d09c2098c381823f00f2151a013c383003e1b5c4d787c11345007e3e0898907060a1401187c10e7a13f427d801f0052028c2e2401f804e007c0ce402390020224011860701161f240468257009e173401a880516122d4c0988943102220ec0708af70b82112467a8469029e416c30940e18f92023412b804f0046201458481c90019022e0448187006a022c3e4808d04ae013c4028ae300462c2404485cd001a00d45a989630dc6184c12086ef15360ec458c8af70b722c2457b8bc316a5022e3ff87f901c1022600680230112022c2ef85e1032d022e045808d011204943c287650f2e13e40c380350f921f047b48ec304ae0c3c11c854f1e9e006c16a8f5c8113))) (q (ReplayFast.packedGroup 6 0x14041801d0ff200da00ec0250f5a0014041801d0f4e00b41a6841b0c0d00b63d68005006e020a012c0170106009400e40058f5a1e9c3e28083003a01041a689490836150c18287b30f62061c00b8351071e08ac3e2812f145635cc1038e03005a00142e5859305ce1b6414880770606123c175825119c636a4061957900be01ec0fa807e800b1694b008455000a030a020c0170f8a020c00e87ad0f4e23f429b84f90b020d541a9834501564fe42cf824b071e01040cc807d06aa41bc1b387b3030e010c0788e790a1a0ac41ad8b1280fb01f40344083802e0e2400e407f819a466203ac017071101a61288c1280c70c544da806906ca114c22a804f859e00a201bc4ed018d0096175838e803b005c012870d0e06200c3e287ad0f66225401b804f114e00743d687b310061c0c3868037009e225419a87c50f4e00d40318301112201d4229843280eb22547a9957107ea16441c680a107f2069a031c7c50f5a1ecc2a180cf0b2a0282027c2c7018e40941af84ff08b900de44a87c505fa08e406780a10b2616542c681930a3e169a012c017004a200c3d687b30f62266403188a7009e01d418182fd075e033c3778579052e30bc01b40758f661eb440180630f8a1e9c03a8c2f003b312c1ee801c80eb0cd43e280e722e20fd461a847b06021e5a027c7b30f5a200c01287b11332018c3d387c50496061c51889c1009d018e16380c701a60d8c2ca80dc80bf10842118416809f005c00682dd08a216445eb4025802e009438b88030f8a1e9c3d687b30f620ccc18e80df01b2139c0278797034e13e406982ff05fa229c8f0829310a20fd4321896f045d013e012831d01c60cd419988eb10061ecc01bc0a10063005c2e540258f5a1e9c40187b3084e069c3d9807100ea13a400b818d04c900767ae8f5302e63c32008c01729c100261158331001206cc0128d7b06fa091412a8249002204b4018857d030e007440186cd0c56013a00ec57d06621e1c05293eb03c600743db813b006e5512027c017075e0c2419d80370f22171c04a8e068063005c198879505a21f142e380951b4238747068d7703e621e2008c009066200946bd824904aa09141be81b3146a1e1c36680a500221edc497801706621e1c05287b70d06200c10580310f8a171c04a82e11b4235dc7288e49031e055471c4031802e1a0c19880a50afa04ec01b85c705c200c201bc3d10a0205a2018c3d10f0e140c22b81e305c6357a008c009066200946bd824903661e1c36682bf014a15d433d82af00221aa400e40118f0e4bec18d801103f20a341574025802e00241778803036606e419887870d9a0afc0528c2b0636009411e80310d661f1403882b520aa09842e385210141009600b8147004a1edc2e585c707be2842018c2bf0f0e0cc4615831b00120bbc0d981b90d9a029411e892f00be1aa43599697009e0abc49c9076804b050c1bd4009802e0cc43c382bf014a0bdc031820b0f6e1c4c33c8683001253741e780250d661f1460981150b8e01b4116400980c60cc43c380a50f6e1bf434286790e26082c01b82bf05ee1b34615831b2112304c004857d046603dc0c9806d12da5512004c01718561f142e3809502ca39047068def1c920d046dc8e511b6200c4068800880c70cc415f82f70f0e051c089893900c60454615810a80c70cc415f82f7028e1e1c03586a90d9a0abc2ba404f88524f92025c0171bd1011600b838e8087206448c40358e061c3404f4033886a0052011c0171615007607d9548802f20040068023100a00cc00b801d1536010c5474023802e00740118a928067005c00e8a9e803f16b403f4017802e26dc00b801d00462c440318ad7177a42c200bc805003e003401a8045009e005400b805b06fe0ae404b4017809601140278015014a00d400680330f82200400b837f05722c3434d82bc802f30ec00685ad2c82005c573404b808a30ec00696550069011601a804510020034b1688d7128612640988b52808b003401a85ad09e600cc36a87c116120af4106880116a60114150861307464cd45714045801a174c584897d130216b42798459266a0e7427b8ae30b161b4c2b08565074620444a089450c26185c43588130dca09c413983bf03d202cc8bf40359002008c599804f002a003461d8b37006a0434a83403580462ccc59b8775001a30ec56d836b072e30840c281a10e6a2e8446e829f0cc603cc3094033804600cc402800d16662bbc61d85b91002005c59b4033900a01140258033009e00d2022c00d008a0e743b9404b808a2004006804b01061dcc40283d880970114006804b0107200400e8023075502063bb879a8097029427987c10ee6174c9ff8391072e229446b818901fd01164028e3315ee200457d80438b5a0532019c0232626005200fc043003e0e44006851b004600cc40081870c0601644028b528087176c0064033809e0054052800d0abe00cc00f851b00860dfc4d9839100461f040c381611f8a3e141ee816a80871e5428d8573001a007c019855f030e0e7c79e4033803e146c011880116da1b2440287130066013c021801480672d4c01981aa8087029400f88010e2e1c4c3e0801d05da1c0c364851b00462db41c8800d0abe010c1b387df06fe38f430993c5008a2a7c59b8ae7169e084c0258afb0d8a490446a88d310be236c32282e91691) (q (ReplayFast.packedGroup 6 0x24cc498892b10be21d4827804b003e01ac54f8a9715320dcc6d7406b9f86048c5a4402fa3b600dc044807b0412002600a8007a4960fac92583310c860494391806b086a0322000c803003e000401b80070012005403a80cb005e126c33f86430ece007c15d86cd001a1f14073807f042e155404d407f803e184c877807f0139032e00f8001001201d400a8007100600dc858808d0f8a032c073c0e723c2184ca36807a81cf1bbc15682170c82093419b948e8197000400f8803000e002403a86cd05f6007c01b8397001a061c0d08f53053e502c1d74009800e200c01b8009086a00be858808c800f200c01b8397001a0d9c08580090662492c51a8435020a00b404680410b16230400395f504161c4c0c38367148a1efc1db8bf31acd001e046855700fa0254279875f0a29000600f836d0d9a200c000800700ea002421a8041001a01d4198801b041602943fe8679030e1a0c331843506b6173403a8331057e0034401801f005e039c41b82e115e62c544bc8b2e805f0cc415f82ef18561b7c18d8391039600bc35d91e316ee24ac1ea8ffb209e1a5459b8b1d12fe07646388b0c805f2d2448a8b42800f00040068803003e001c3d487110dfa1ebc389802f0012492c21a804108a203240ff402f8d9a003400a802f0c26085c320825d030e0bec228824d1b8a07ba003c0010d9a0034401801f0196005400387c5005e184c37782ad042e1052017c393005d001e00f88030196000400a800d06e2001a065c0092bea0afc21a82f50193010404a8e2a805f47dc23786bb0b762c52000c6cd001a1e5400f862d0ece004c33f8a35034a005403a82bb0eba032c32591e123b6072c30982150726573c57491f708de192444083210d1216ec43388752d2e09c413a91d705be00bc14f8a5d019200f49fb81351ebe090c3378671062223ec000882d2779032e51a80750cfe190c0658149020e1902065c015001a200c00f8613072611bc2dd8b1701b9026e0a48bc90c8101fe2ee85d900464cf402d404d82c20364786401f801a013457380cb003e0134573807f0206146c2ed809b0cc612d456d85fb0299026e0a38ad30206157c078801f009a2b9c3e1807f037a0acc2fd809b15b5051e08185db0abe01fc97185bd2559040e02d804d15ce007c08186130bfa533c07886f70f86064403f81870e822a2c0a38ad325c616f44998151089e2b6c00e907882a301fc0c8804d15ce1f0c00f86f70bfa040c0a38ad30d82184c0ee8ae10dc2187c31d878b0a96083410c8a3709462b6c11b85a8828f18ec222834b05b210ba081c5fd299e1f0c1e08ad309c60af414491f081e301fc3ad8ad6803f0134573801f0197200c571401f95aa0134573807f003e2b4c45480ca803f01fc56a80f10e4a1de402d85df028e2b6c2d8921b223e237400f8ad681e301fc56a819101e22b6c2d885d10d962b5c4858ef5132e13cc469891d15be22f433e40f18bbe051c0a687950ae603c456b805b0abe01fc0268ae70f8606440c390951f061fc4081858d1085053602d855f0f2a15cc96b41478892013457387c303221e2ca8785f92cfa09ac37586cb06b22192026cad7009a016c336807e809b2b5c03f81472d262b6c0c8814d15c61e5c15f815512563fec02680312056054456a404d83222b5c03f81472d262b6c0a68ae30f2e0afc3e2875b089201345458bf10d862d6c56a86ed0bee0af42718313210d05560a38ad700fe2e6c45d8ad3009a2fc20a6c14700fe2b5c3ad80f1029a2b5460a8b6915a624f4026880f25fe2a2a0a6cad700fe051cb498adb09f21f140c886ed0bee40a481580310d960d2c04f842e828f2b5c3bd8ae10eea2b8c3be805b00fe455c8ed8ad5176a184c2ee839b26665a2c49e8adb101e10d48b58014809b01fc56b875b01e2051c571969315b6053402d85d909e21564140851307be0f5430986430dca2b7c1e1804c829b2b5c03f969315b6051c57181910f2e0afc00a83df0c2659fc8b541478eea01fc56b969315b60f7c309814715be59fc52641478eea01fc56b969315b60f7c30980f10db206443878ad5028e24fc4529396828f1f1446d903f2412016c33185f7056606f20a2c0310b49050e21f8d36827b438c40787ca826f20d414e4131a04e22ec547412f824249641b2402b8f8e0c24156802b240e3f32015c2ad0f8e0c240a4802b26be0b1c0ed833b0ada02ca04dc5b12842237c871880f013504b600287b6824b1d9c33f9696801f084c3618377001e0b6a091c1a906ee084c8e582db076a47f2004c0090165048611092a4814f029c006411f8492011207bc0f71c0d014e1608052823705b47ae40058662001208ac599121d005e00b82dc8227005c4bd410d802e048a085c01712d1040e00b88a6815f005c0574101802e2fe207fc017091103ee00b816681ef005c5f040f3802e4b22078c0171c49039e00b8dfc81c7005c60c40e1802e0b1206fc0171419037600b8baa812b005c04a40db802e427206cc0172b1d035600b9320819f005ca7d40cd802e09ea063c017130902ce00b8806815b005c1c540ab802e2d42051c01718f9025e00b8c628123005c604408d802e2cd2044c0171539020e00b8b2880ff005c572407d802e2c6a03dc0171699017e00b8af88083005c2e34037802e2d52016c017168d009600b8c58803b005c2e440058f5a) (ReplayFast.packedGroup 6 0xf442a406796ea04a45ce405b8b76178430b40498092016c5d18b13070e2e4a02dc049000e2a4c2d885d5027a24f45298a9e8093001c024805b10ae17542308b6128b2200c5b340518baa04f446f8617083e014441e875b1176266c730893109ba22f44598a29103600f6200803d0301016e0248803261e07442e68a8f28b22a6a029c937128a407a026c04d0159014646c89370f95013614a804480932a4c017c001030e00bc16880452b6e001c3fc8f530732197a017c015005e001c02485db212a2a3a024c2c1014a11d4548402f805e1e3400082c707522d745ab818716ea04bc9b8402f830e1e34ac883ad005e2d8c05680de805f40640c18044800f00bc003800106ee0de41b38049002a003415f80cd014a01445498a9b151a4b8c495911f24822a44029878d009a12a2029c02f016501461b38829016501360a78142809300bc000804900ba02ca024c377002900e602a825e805f0ddc0008015057e029400387c706ce4d9480c87870662492c3d096971856284418d400780020ddc00a800706ce55b40ac80530f1a02cc1b3956d02b2014c39e87c70af9001e1bb8001002a0de40178039000e2a4201cc0f306f20c2c54f400786f20ddc00a857f000d00be05283670c9d007e1e08ad280273c5474b81711f110026004800d0026558c04a8041030e267c7c440138012010404a8187058255b43e38367014a007c017853f1a720e441a787f90026181430984c101720a2c071868f0276068c172827e805f180c30084c3097200bc3fc8d38805f4d743c687c70a6a0ea40368846803f061c04a8041058255b43e380a523d614fc1ee86030f1a4d7429a83a92af614ca004d56d06ce003400f85e1005e4d7c30980090b762414547402f801a1784044800f0295007e16087c7014a00bc00f8036805f0d9c9af800d0c2600bc06e85bb0b7a0174575402f801a55b49a48a9f151e1a04b548a90803f1e340c5850109fe0ea40884013801a02544cf8009153e444c01b4009801a0024044800f97724cca004ca61127a203c45d9391151d001e21a8a928003000400480230026007c006800700ea042c007808d005e016c2fc81870bbe3d72017c10b0131003e00680010046174401740078002003c055801f000e016c21a808d009200e2017c01f00260e540174039801a00ceb20807c800f003400380010012008c009800f0156157c2eb803300f600e433196430d9a1bc401187c300ce07c40c3808f0c260ca451240398002003c055800d007200b43a9800900461de42af801f0f322474871804d011a1104028404d8002003c055800d007200b43a9855f0ef21e644928811000e002436680130046175c019807b0f121bc4052804d00e24fe403f844900be282c03e407f8d9a1f0c1f3805680e32494408901d0019013605284cf022a407415b40398002003c05580090046001c2af85d7006601ec33a92f680671de44ca802d25ee198c4938bef11ee1c7cb1b40098026000400780ab003e002402580ad011200340c38099009a00e4019805a801301c410b81870002003400f8395002600242aa808c80e3184c000800f0156007c009800d2c7a00540c3839503e2002404685550a0213fc35340098baa0022035cb6b00f9012661d807c805f061c004c57f02a605842c74001801a003c05980090f020002004c00700120ab410b86eb0f861b341d6959100ce191c89583f303ae1b3415681cf064e420405e810f0c82002c03881bf00e90026309878d00020024059801f009207c401784f900b615cc4848187072a176c7c280e31ec9012600f8015064a0c62017c78d0f861d44003801f06da02940f882bf09de00bc30982170df20eb4ac89505031217343668057055a45cc21d81cf07e6195c2518b0116222cc402d825b13b100be0f8801f072608541b6809500824db4495904f068e053c0c3846121523d9c58880e30bb630ec703805b0a623e0a004c01f0726099c003836d00121184599802f002a01d4237809905ae16ac07182f2805f10d402d85db212a2c62004c6eb0f86007c3098393000e1b341b6800910ca016c0c380990bb601d47b480a50fe2045426780b7056d002600f8393030e010404a8f66800f002400380138166003e3c38000800f1fcc00383ad001302b400f818701bd001e0258001015a02cc37587c30c26007c1c98009015602241508bad002a029400386c7001e0104203809501b23c72007c0b3001a007c21a809900b500260258001015a184c00f83932812003c36191f7002a0afc004400f809600040598613003e0e4c0068a9b0ea2003c8fb9195024e005449880a5000e22f446d86c7002616ec54740138e4e1cb454d867d151d003e54d8393001a1ae40cf8a8f0b76276423781eb126224ac00a891d117a413c05281f11ce213bc393867c8013003415086c30772465445d8b18800f000405680b30f860afc0848613000202b4059800d000e1fe400485d50bb6016c21a808d15262cbc06a87408013061c7ae4007857e1f0c0528d27062e0f7418f4001803e200c0068001009602b4003861300120e4c168890d22b624dc098803701122054104802d00f61d9c3b74007800202b40258803003e476c0178007002a0aec3ae806b002606940078a9f15320dcc024400fa04e24cc498892b10be21d4827800f239501ae3ae804b0b46)))) (q (q (ReplayFast.packedGroup 6 0x9c005801f09b625cc04e892b126a447c4088029162231040dd81f0803f001c3c6805d052a349c00e86010a7e05ec27e83c5030e010a005c01f004e200c00580bb009200be3a08612803f200c005801f00020114043401f81ce007a014cc3b0b761852013c80303a2008c40180ab011a240403e402182c2001200dc0b30033000400d80190042166c3c68295030e1bac2ce869d002e01142c8800d08a21c5c15387f900fd008600c80010ff2018c01080270061008640181870041009e2fd88e902420002010c0190ff200642fc801b118628ca00dc8030ae617e400cc6eb01f5004e0178088800b00040c3800500820254009878d18423e22009c01b00260014020800d030e006401080e28033006c00c82c703161eacab180b28033006c00981870032001439b874b0e7a037c020800d10da00861ad870b00ed004e0c38005004202540094021800a010200dc7c7000100660028187008202547034005803216a428084f9000a04acaa48001027e16a43e2851f11260024022801b0021001600088930032061c51580eb028a03442d484f90e7a1d2c3e280b3000a1b2c18d828b075e030428f9055003704ec9f840198032061c010801b089e112435586a30f8a03ac5158207022e023c01380af00024d740598a210ada164c1ad80f6804f046c4499325009500860c3844f0032036c51590552409006e22792070041006600d800102721154014844f089223f49af8311018629ac01080b711fa061c188935f1126047c01880db0026552400680190c250086224887f245228ac06d812b003703f407f400b80220002001c01104361f1c3668803004e00841a98351030e002c8b9800321ae498401c801b01f237b40af821f012600d404f860500d21ba40fc80c50c25006e00d80550c0500e60a087ab01e6006e30d8f68800700840058011030e0d44401821b0f8e1554001801b0282040a001c011000a00840c38351004e1b3410d80390e2e1c040018d04807300440108187000a1f1c0ac8351004e1b3401c8591048e1c0c68240398042061c3e3800b06a245cc01c859d04a200343df80b10c2500e61ad800c8043004440186cd030e016c01080f91856057c002892900ae00e4355859d02ee165c224849b059a497c05082fb0f0a50fc8f084ad01ca003201cc011030e1f1c010805b01f2057c00280570436200c08e802702761a7436d870300720d741c8814f035a05f42c8883d1ace25143f680dc80af52a43d580d28043016c008818710061f1c01087a50f661eac12582a902be034c02b405b8d9a086c3e38093010a022a02bc21b0d9a18ac49485552c4a496403240218022061c01388030d9a086c3e380210c560284020800502b20d0c38181ac80430044401821b0f8e1e1402b82bd00b64d9430281010042153202dc7850f8e05640ad844916ca13e415885910aa2278411a405780221e140c388030d9a086caad8057000a13e402d80d50e39015e008878526ca033400e805504b2153202ac0110f0a086c3e386050c76152c251936080731ce40644027830e1734008880304361f1c01c83510016009c38b824f04a21c0c05680a7057a155466180cd01f22462013c0390022200c01380550dda029a02ac21b0f8e02a402a40278072173400888030d9a086c3e380570e02027c053855516da006c3c2802680af1734008880300aa1aac37e86ed1c2201848d9801b0f0a00c4a1f8beb04a501561a986cd00221f1c04f869d021e1ea43d1856d0496167c0af400b86a20d4c1be86cd0022086c3e38339040e015c355800b0182015492c806f0232304c2aa80d880170ab4005940102320bea01cc7c700f2081c320803880f3004440186cd043601e407c80b90aaa029a05cd0d726ca087c70840798b9a55c40088803001a1784003803680cb02e400a4011802202ca02bc21b0f8e152c184812e8023019410d86eb12ee03841d48fef0d9a061c0018c5101f200444e6942f00ae025448c406580ca0df4366929f03ce02ca032c6cd2ada1f1c38180350d3a019410d837d213655b43e3926100f1015e02b87c7018248141f9955082070184303861b0c0e01847b440fba20e0002079c1c70c0501c6708807081e3073430140ed8a5a15ca073c045203101462ea805080db174c2d8806c809f0b3402740d18fee0d4417380d10089010e9bd804281c30ea416380e081cb1e5c17387ab00620d6a058c26d0161038e16380df86be002407040d18012034206cd261038903563d1820480431b6401040d181ca083a065c43f0dca1fb449e90e30b061ca4392813281931d2c07640218042112a05ec41908422dda028c5bb0eb6001c3e88935102218542b28617126e204c1de83bb03e6034402840758bb601d205cd5712ade0b5473c40b78012224a056c597003a384423b9658813b001c9b6407f800240641b7807e813703ec0e84099867a000203fcf531e7239a41188007048601fc0448137000101fe79c8e690462001c04492a3000101d6003909480e318147c4406d800e04f47214067a6be000202dc7670cfe04b2017ca8f000e00bc45d800c805f016c024802f153d016e4958ffb22520e74b50804921f200f40338b88807b0e7449b8813126a204449588391ff624c445e875b000e16ec3dd8a610bc2016c1dd83bd0aca15843f580d103e61c9415595b910de) (q (ReplayFast.packedGroup 5 0x86c00886cd018e006c28d878509f20a5400a839d23fe25044a18945115a20ec4098003003e00943099279016a188c1b3817f0302017c0ab83bb077a03bc61281f3054a305c2d584d705e10096b128008803f053c2ce817f07c2074a00dc0090032006a004c0070022002440180368013000c2e68007011a086c00887c70012152c15e84bd00be24e403d877b0dba436403e4009a8ca000a003c187003e1f8c00480070c0603d404a80411f1100860a7800480270bb447a4007800e007c3f180090026181c0028187001a1784000805906a23d72009c01f001a178400986c300121f8c0108025255624fc49e88c5101e4f843e7874f0e3e2c3c05989390cf21e0c1f78a390259009600f80090e3603a48ed802e8043007c00685e1001200840b792aa8043003400986c30456002449e880f27c229d49c885ab15d61b2ca86840b1155004e0048001003e1f8c009801b8d9a086c315800380060012004c01b0f0a000400484f9052a00540068007003e0b1c086894f0c26298449e880f22d6478c58a4009803e001c0068021001208ac588803d1175002600f839d000e00342f0805310260ef414f83bb0642061c0008095008257bc6b380090089006e0008021003e1f8c008801300362ccc61080d68043007c006839d00d9007e012802100020294069800b001a007c59540258082009c0068021001631cc610818700020b0405287c7004a01c47c480f11155009e0058b3718422bec4cd8b1c804300840228013002a1d7400087410cbd0086000801110060084012c00100560dbc309821b000e00340c380250aaa2c3405380b5017e09a457d8c2500090096006800100560dbc59b805116390086000802b06de184c10d80150eba1f1c00380211656009c5b68b37244a2bec15e8b0d0c12061c05a8024804f0004015836f0c26086c2aa8b0d016a061c303802584d20012010c5ab000200ac1b786131316086c00880150f8e001c28d800d25da24ac49b82c71072204c0188041129e0ef40ab82bd16920a8c1528b0d014e2efc05a80bd02fe27440c0401f80ea2c7200ed5c92ad5002e401800b003a001c3c6801b0042007ca50800100220b1c04a804101be5acc62a804c804317f400d94cf0752008200ec00b1006009c00e833d03a2006c019809b0bfa008200ec02700361bdc01281f100020ea4883805d299e03b4089801d0136593a012c1d10052028c01280910b5a30ecb578325007e238404b88db0bfa07740408ae080530744055807d0baa251c0a780e0804f006c046400b8132200c00d800b003f0ea4000400b804e215c00388030016007c0148c6b1892398462b402990ae) (ReplayFast.packedGroup 4 0x2664027856c800b001c00580370022184c1d2800d011a00140a7878f00f9004e003808d001a002c01b80110c260e942c588d7000601040418603002a1a4ca86805e8023001c00480ab0022001c00580370ef6476c03d40118002088400387c70022008c15e800700be02340058037272601f2008c00d000e02340058037194601f2004c007011a0024011800b006e1dd4001808900224dd44a0886b00264d1c3094015800e02340118441001600dc2f680830c12008499d4013800e02340048023002201f4003800b006e1dd49ba8001127a438c00e4011800e002c1ce80368013001c0058037073a001c0058037011a17b400087c700060224004814f000a180c02093591282004415e805f019a032c03386128023468c37680010f8e001c00580370006022410686b50442184c3728011005a187435f8753146e017cb3784e30025004600082210c26089c0028007000602246ad807b0076017cb3788ab1daa536c2a280cf23d500260048015000e002c01b8001000602240228fd10cbd0026003808d0012001c041800b006e1dd42f680032556011c49f893d0b562314871933b087e017c45583ef00d500260528007001600dc3ba808d0bda00043e392ab127a438c34d82bd019a161a001c001000e002400c803705d6008c00685dd0dc6))) (q (ReplayFast.packedGroup 3 0x5aac02f83ef0b5622aa000c007001e020c0028001001600dc001808900464dac4a0886b268e184cafb810c801f001427c878500020a54003800b006e00342f08003011201341d9800f0cbd002600280010ece034c003800b006e00342f086430cfe1b1c002800100060224041877d0012113c236861312422e840e58367002e4784039916508490026003800b006e020c3be800d0bc2190c0118da926d624e449f807b118a0fc4829807c800b001c00480ab001600dc04685ed00021f1c00180890082004430983a5002600143028c2d22ae01ec37f89410076017c365966f115631c427182bd1daa0bb4627827d0a7a) (q (ReplayFast.packedGroup 1 0xdc1ce8001001602ca000c007001600dc004802d001e020c3be85f300024aac49f8943117a2314408807d001a001c00580370be61df40018ff720a6) (ReplayFast.packedGroup 0 0x70016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38427 : (runProg 6 (evenMask 217) (s38427,get4 s38427 0) p38427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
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
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h16 h32 h64 h78 h79 h91 h96 h106 h112 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38427 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R u128 (R u120 Z3292 120) 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),(R Z4474 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1803,Z5310,Z1803,Z1803⟩,⟨(R (R Z2449 u79 79) u112 112),Z6450,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨(R u1 Z181 1),Z3593,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1163,Z4724,Z1163,Z1163⟩,⟨Z1963,Z5586,Z1963,Z1963⟩,⟨Z2707,(R Z6917 u16 16),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z431 65),Z3800,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1370 91),(R (R Z4851 u14 14) u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2128 121),(R Z5762 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 (R u120 Z2893 120) 128),Z7253,(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨(R (R u15 Z730 15) u16 16),(R (R Z4039 u14 14) u78 78),(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨Z1535,(R Z5154 u106 106),Z1535,Z1535⟩,⟨Z2299,Z6050,Z2299,Z2299⟩,⟨(R u121 Z3026 121),(R Z7477 u16 16),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),Z4534,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1837 4),Z5384,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6533,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z257,Z3651,Z257,Z257⟩,⟨(R u32 Z1184 32),(R (R Z4768 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1985,(R Z5673 u112 112),Z1985,Z1985⟩,⟨(R u117 Z2738 117),Z6992,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z506 15),Z3861,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1394,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1394,Z1394⟩,⟨Z2198,Z5793,Z2198,Z2198⟩,⟨(R u57 Z2918 57),Z7390,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4162 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1568,(R Z5176 u112 112),Z1568,Z1568⟩,⟨Z2342,Z6156,Z2342,Z2342⟩,⟨(R Z3078 u64 64),Z7557,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3481,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1104,Z4602,Z1104,Z1104⟩,⟨(R u53 Z1885 53),(R Z5532 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2606,Z6640,Z2606,Z2606⟩⟩,⟨⟨(R Z332 u79 79),Z3713,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1268 121),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2018,(R Z5708 u106 106),Z2018,Z2018⟩,⟨(R u53 Z2761 53),(R Z7078 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3884,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1464,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1464,Z1464⟩,⟨Z2230,(R Z5820 u112 112),Z2230,Z2230⟩,⟨(R u121 Z2939 121),(R Z7431 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z911,(R Z4228 u112 112),Z911,Z911⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5234,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2382,(R Z6306 u16 16),Z2382,Z2382⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7707,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3533,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1126,(R Z4664 u112 112),Z1126,Z1126⟩,⟨Z1935,Z5556,Z1935,Z1935⟩,⟨Z2665,(R Z6764 u16 16),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z377 68),Z3760,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1314,(R (R Z4821 u14 14) u78 78),Z1314,Z1314⟩,⟨(R Z2056 u56 56),(R Z5733 u112 112),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u53 Z2819 53),(R Z7193 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z4010 u14 14) u78 78) u106 106),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1497,(R Z5105 u106 106),Z1497,Z1497⟩,⟨Z2253,(R Z5851 u112 112),Z2253,Z2253⟩,⟨(R u57 Z2955 57),(R Z7454 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z966,Z4306,Z966,Z966⟩,⟨Z1738,(R Z5278 u112 112),Z1738,Z1738⟩,⟨(R u15 Z2411 15),Z6350,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3209,Z7808,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3317,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1015 68),Z4502,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1815,Z5338,Z1815,Z1815⟩,⟨(R Z2453 u79 79),Z6470,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u65 Z208 65),Z3613,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1169,(R (R Z4752 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1969,Z5658,Z1969,Z1969⟩,⟨(R u53 Z2721 53),(R Z6935 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z456,Z3808,Z456,Z456⟩,⟨(R u91 Z1375 91),(R (R Z4856 u14 14) u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2145,(R Z5767 u106 106),Z2145,Z2145⟩,⟨(R u120 Z2897 120),(R Z7295 u16 16),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R Z4044 u14 14) u78 78),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5158 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2320,Z6094,Z2320,Z2320⟩,⟨(R u121 Z3036 121),(R Z7483 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,Z4550,Z1070,Z1070⟩,⟨(R u68 Z1853 68),(R Z5402 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6554,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z276 u78 78),Z3680,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1196 32),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2002,Z5682,Z2002,Z2002⟩,⟨(R u117 Z2743 117),Z7007,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3868,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u32 Z1413 32),(R (R Z4874 u14 14) u78 78),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2213,(R Z5797 u112 112),Z2213,Z2213⟩,⟨(R u57 Z2926 57),(R Z7402 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z882,Z4182,Z882,Z882⟩,⟨(R u91 Z1592 91),Z5185,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2347,Z6194,Z2347,Z2347⟩,⟨(R u128 Z3089 128),Z7644,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3493,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1113,Z4626,Z1113,Z1113⟩,⟨(R u117 Z1905 117),Z5539,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2611,Z6660,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z340 4),Z3722,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4793 u14 14) u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2025,(R Z5715 u106 106),Z2025,Z2025⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7120,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z3980 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1472,(R (R Z4893 u14 14) u78 78),Z1472,Z1472⟩,⟨Z2235,Z5827,Z2235,Z2235⟩,⟨(R u121 Z2943 121),(R Z7438 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z916,Z4250,Z916,Z916⟩,⟨(R u65 Z1692 65),Z5255,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6318 u16 16),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3158,Z7733,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3539,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1134,(R Z4672 u112 112),Z1134,Z1134⟩,⟨Z1942,Z5560,Z1942,Z1942⟩,⟨Z2670,(R Z6784 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z387,Z3776,Z387,Z387⟩,⟨Z1327,(R (R Z4838 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u120 Z2068 120),Z5742,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7198 u16 16),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4018 u14 14) u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1501 32),Z5114,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2264,Z5872,Z2264,Z2264⟩,⟨(R u121 Z2976 121),(R Z7458 u16 16),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z978 4),Z4378,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1762 u106 106),(R Z5285 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2415,Z6374,Z2415,Z2415⟩,⟨(R Z3233 u64 64),Z7837,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1030 53),Z4510,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1822 4),Z5358,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2465,Z6486,Z2465,Z2465⟩⟩,⟨⟨(R u65 Z218 65),Z3618,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1175,(R (R Z4759 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1973,(R Z5664 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2726 53),(R Z6939 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z469,Z3835,Z469,Z469⟩,⟨(R u91 Z1384 91),(R (R (R Z4860 u14 14) u78 78) u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2154,(R (R Z5773 u106 106) u112 112),Z2154,Z2154⟩,⟨(R u128 (R u120 Z2902 120) 128),(R Z7300 u16 16),(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4048 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,Z5164,Z1553,Z1553⟩,⟨Z2325,Z6118,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7503,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3417,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,(R (R Z4562 u106 106) u112 112),Z1090,Z1090⟩,⟨(R u68 Z1860 68),Z5416,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2576,Z6586,Z2576,Z2576⟩⟩,⟨⟨Z281,Z3690,Z281,Z281⟩,⟨(R u120 Z1218 120),(R (R Z4778 u14 14) u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2007,(R Z5687 u112 112),Z2007,Z2007⟩,⟨(R u117 Z2748 117),(R Z7038 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3876,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1424 91),(R (R Z4878 u14 14) u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2219,Z5804,Z2219,Z2219⟩,⟨(R u121 Z2930 121),(R Z7418 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z891,Z4206,Z891,Z891⟩,⟨(R u32 Z1607 32),Z5192,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2351,Z6220,Z2351,Z2351⟩,⟨(R u128 Z3096 128),Z7678,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3500,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1117,Z4639,Z1117,Z1117⟩,⟨(R u117 Z1913 117),(R Z5543 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2634,Z6676,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z353 4),Z3735,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1288,(R (R Z4798 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2029,Z5722,Z2029,Z2029⟩,⟨(R u117 Z2785 117),Z7165,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z3984 u14 14) u78 78),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1476,(R (R Z4901 u14 14) u78 78),Z1476,Z1476⟩,⟨Z2239,Z5835,Z2239,Z2239⟩,⟨(R u57 Z2947 57),(R Z7442 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z941 u27 27),Z4272,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1703 65),Z5262,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2403,(R Z6329 u16 16),Z2403,Z2403⟩,⟨(R Z3181 u64 64),Z7739,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3550,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,Z4683,Z1151,Z1151⟩,⟨Z1951,(R Z5566 u112 112),Z1951,Z1951⟩,⟨(R Z2691 u56 56),Z6821,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u65 Z415 65),Z3783,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1335,(R (R (R Z4842 u14 14) u78 78) u112 112),Z1335,Z1335⟩,⟨(R u57 Z2086 57),(R Z5753 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2843 117),Z7217,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z720 15),(R (R (R Z4023 u14 14) u78 78) u112 112),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1507,Z5137,Z1507,Z1507⟩,⟨Z2278,Z5990,Z2278,Z2278⟩,⟨(R Z2998 u106 106),(R Z7465 u16 16),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u4 Z986 4),Z4387,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,Z5290,Z1782,Z1782⟩,⟨(R u15 Z2419 15),Z6390,(R u15 Z2419 15),(R u15 Z2419 15)⟩,(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),Z4520,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1831 4),(R Z5376 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6514,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩⟩,⟨⟨(R Z249 u14 14),Z3639,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1179,(R (R Z4763 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1977,(R Z5669 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2732 53),(R Z6943 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3854,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1390 91),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2162,(R Z5786 u106 106),Z2162,Z2162⟩,⟨(R u120 Z2908 120),(R Z7305 u16 16),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z840 65),Z4142,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5171,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2332,Z6138,Z2332,Z2332⟩,⟨(R Z3073 u64 64),Z7518,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3460,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1100,(R Z4578 u106 106),Z1100,Z1100⟩,⟨Z1865,(R Z5525 u112 112),Z1865,Z1865⟩,⟨Z2598,Z6616,Z2598,Z2598⟩⟩,⟨⟨Z323,Z3707,Z323,Z323⟩,⟨Z1235,(R (R Z4783 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2012,Z5697,Z2012,Z2012⟩,⟨Z2753,(R Z7072 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z566 4),Z3880,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1436,(R (R (R Z4883 u14 14) u78 78) u112 112),Z1436,Z1436⟩,⟨Z2223,Z5814,Z2223,Z2223⟩,⟨(R u121 Z2934 121),(R Z7425 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z901,(R Z4214 u106 106),Z901,Z901⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5228 u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2359,Z6280,Z2359,Z2359⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7692,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3527,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1122,(R Z4652 u112 112),Z1122,Z1122⟩,⟨Z1924,(R Z5549 u106 106),Z1924,Z1924⟩,⟨Z2647,Z6694,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z367 68),Z3741,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1305,(R (R Z4817 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2039,Z5729,Z2039,Z2039⟩,⟨(R u117 Z2789 117),(R Z7189 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z644,(R (R Z3996 u14 14) u78 78),Z644,Z644⟩,⟨Z1487,Z5070,Z1487,Z1487⟩,⟨Z2243,(R Z5842 u112 112),Z2243,Z2243⟩,⟨(R u57 Z2951 57),(R Z7448 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z952 91),(R Z4286 u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1726,(R (R Z5270 u106 106) u112 112),Z1726,Z1726⟩,⟨Z2407,(R Z6336 u16 16),Z2407,Z2407⟩,⟨(R u128 Z3197 128),Z7772,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3582,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1157,Z4698,Z1157,Z1157⟩,⟨Z1957,(R Z5571 u112 112),Z1957,Z1957⟩,⟨(R u120 Z2697 120),(R Z6886 u16 16),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3793,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,(R (R Z4847 u14 14) u78 78),Z1339,Z1339⟩,⟨(R u121 Z2121 121),(R Z5758 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2847 117),Z7249,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4030 u14 14) u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u32 Z1515 32),Z5145,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2292 u106 106),Z6022,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3002 57),(R Z7471 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z999 68),Z4410,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1793,(R Z5296 u112 112),Z1793,Z1793⟩,⟨Z2439,Z6422,Z2439,Z2439⟩,(R u128 Z3247 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R u128 (R u120 Z3295 120) 128),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),Z4482,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1808,Z5312,Z1808,Z1808⟩,⟨(R (R Z2450 u79 79) u112 112),Z6454,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3594,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1164,Z4730,Z1164,Z1164⟩,⟨Z1965,(R Z5653 u106 106),Z1965,Z1965⟩,⟨(R u120 Z2709 120),Z6927,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z436,Z3801,Z436,Z436⟩,⟨(R u91 Z1372 91),(R (R (R Z4852 u14 14) u78 78) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2131 u106 106),(R Z5763 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 (R u120 Z2894 120) 128),Z7254,(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4040 u14 14) u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1544,(R Z5155 u106 106),Z1544,Z1544⟩,⟨Z2316,Z6058,Z2316,Z2316⟩,⟨(R u121 Z3027 121),(R Z7479 u16 16),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),Z4542,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1838 4),(R Z5390 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6538,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z264,Z3671,Z264,Z264⟩,⟨(R u32 Z1187 32),(R (R Z4770 u14 14) u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1995,Z5677,Z1995,Z1995⟩,⟨(R u117 Z2740 117),Z6993,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z517 u27 27),Z3862,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 Z1406 32),(R (R Z4870 u14 14) u78 78),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2207,Z5794,Z2207,Z2207⟩,⟨(R u57 Z2920 57),(R Z7398 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z859,Z4166,Z859,Z859⟩,⟨(R u15 Z1569 15),(R Z5177 u112 112),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2344,Z6162,Z2344,Z2344⟩,⟨(R u128 Z3083 128),Z7575,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3488,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,Z4610,Z1105,Z1105⟩,⟨(R u53 Z1891 53),Z5533,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2607,Z6642,Z2607,Z2607⟩⟩,⟨⟨(R Z333 u79 79),Z3716,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1270 121),(R (R Z4790 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2021,(R Z5709 u106 106),Z2021,Z2021⟩,⟨(R u53 Z2762 53),(R Z7079 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3885,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1469,(R (R Z4889 u14 14) u78 78),Z1469,Z1469⟩,⟨Z2232,(R Z5821 u112 112),Z2232,Z2232⟩,⟨(R u121 Z2940 121),(R Z7434 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z913,Z4230,Z913,Z913⟩,⟨(R u1 Z1663 1),(R Z5248 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6310 u16 16),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7708,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3534,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1127,(R Z4668 u112 112),Z1127,Z1127⟩,⟨Z1937,Z5557,Z1937,Z1937⟩,⟨Z2666,(R Z6781 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z378 68),Z3762,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1316,(R (R Z4823 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u120 Z2059 120),(R Z5735 u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u53 Z2820 53),(R Z7194 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z4012 u14 14) u78 78) u106 106),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1498,(R Z5108 u112 112),Z1498,Z1498⟩,⟨Z2254,(R Z5852 u112 112),Z2254,Z2254⟩,⟨(R u57 Z2956 57),(R Z7455 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z970,Z4310,Z970,Z970⟩,⟨Z1750,Z5279,Z1750,Z1750⟩,⟨Z2412,Z6354,Z2412,Z2412⟩,⟨Z3211,Z7818,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),Z4503,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1816,Z5339,Z1816,Z1816⟩,⟨Z2455,Z6474,Z2455,Z2455⟩⟩,⟨⟨(R u65 Z212 65),Z3614,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1172,(R (R Z4754 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1970,Z5660,Z1970,Z1970⟩,⟨(R u53 Z2722 53),(R Z6936 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3823,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1376 91),(R (R Z4857 u14 14) u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2147,(R (R Z5769 u106 106) u112 112),Z2147,Z2147⟩,⟨(R u128 (R u120 Z2899 120) 128),(R Z7296 u16 16),(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z4045 u14 14) u78 78),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5159,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2321,Z6102,Z2321,Z2321⟩,⟨(R u121 Z3037 121),(R Z7484 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨Z35,Z3412,Z35,Z35⟩,⟨Z1076,Z4552,Z1076,Z1076⟩,⟨(R u68 Z1854 68),Z5405,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6556,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z277,Z3683,Z277,Z277⟩,⟨(R Z1205 u56 56),(R (R Z4775 u14 14) u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2003,Z5684,Z2003,Z2003⟩,⟨(R u117 Z2744 117),Z7023,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3873,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1418 u27 27),(R (R Z4875 u14 14) u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2215,(R Z5799 u112 112),Z2215,Z2215⟩,⟨(R u57 Z2927 57),(R Z7406 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z885,Z4186,Z885,Z885⟩,⟨Z1594,Z5186,Z1594,Z1594⟩,⟨Z2348,Z6196,Z2348,Z2348⟩,⟨(R u128 Z3090 128),Z7647,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3495,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,Z4630,Z1114,Z1114⟩,⟨(R u117 Z1907 117),Z5540,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2613,Z6662,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z341 4),Z3726,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4794 u14 14) u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2026,(R Z5716 u106 106),Z2026,Z2026⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7123,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z3981 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1473,(R (R Z4895 u14 14) u78 78),Z1473,Z1473⟩,⟨Z2236,Z5829,Z2236,Z2236⟩,⟨(R u121 Z2944 121),(R Z7439 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z917,Z4258,Z917,Z917⟩,⟨(R u65 Z1694 65),Z5256,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6322 u16 16),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3175,Z7735,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3540,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1135,Z4674,Z1135,Z1135⟩,⟨Z1945,Z5563,Z1945,Z1945⟩,⟨Z2680,(R Z6787 u16 16),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z389 1),Z3778,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1328,Z1328⟩,⟨(R u120 Z2072 120),Z5745,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7199 u16 16),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4020 u14 14) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1502 32),(R Z5128 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2266,(R Z5970 u16 16),Z2266,Z2266⟩,⟨(R u121 Z2977 121),(R Z7462 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z980 4),Z4380,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1763 u106 106),Z5286,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u15 Z2416 15),Z6378,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3234 u64 64),Z7843,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1032 53),Z4511,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1825 4),(R Z5366 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2475 u64 64),Z6493,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3619,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1176,(R (R Z4760 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1974,(R (R Z5665 u106 106) u112 112),Z1974,Z1974⟩,⟨(R u53 Z2728 53),(R Z6940 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3837,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1386 91),(R (R (R (R Z4861 u14 14) u78 78) u106 106) u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2157,(R Z5778 u106 106),Z2157,Z2157⟩,⟨(R u128 (R u120 Z2903 120) 128),(R Z7302 u16 16),(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4122,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1555 32),(R Z5165 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2326,Z6122,Z2326,Z2326⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7504,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3420,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R (R Z4564 u106 106) u112 112),Z1093,Z1093⟩,⟨(R u68 Z1862 68),Z5417,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2581,Z6594,Z2581,Z2581⟩⟩,⟨⟨(R u15 Z289 15),Z3691,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u120 Z1221 120),(R (R Z4779 u14 14) u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2008,(R Z5688 u112 112),Z2008,Z2008⟩,⟨(R u117 Z2750 117),Z7043,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3877,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1429 91),(R (R Z4880 u14 14) u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2220,Z5806,Z2220,Z2220⟩,⟨(R u121 Z2931 121),(R Z7420 u16 16),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z895,Z4210,Z895,Z895⟩,⟨(R u32 Z1608 32),(R Z5201 u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2353,Z6222,Z2353,Z2353⟩,⟨(R u128 Z3097 128),Z7679,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3501,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1118,Z4646,Z1118,Z1118⟩,⟨(R u117 Z1914 117),(R (R Z5544 u106 106) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2635,Z6678,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z361 68),Z3737,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1299,(R (R Z4814 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2030,Z5723,Z2030,Z2030⟩,⟨(R u117 Z2786 117),(R Z7173 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z3986 u14 14) u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1479,(R (R Z4902 u14 14) u78 78),Z1479,Z1479⟩,⟨Z2240,Z5837,Z2240,Z2240⟩,⟨(R u57 Z2948 57),(R Z7444 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z942 u27 27),(R Z4274 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1706,Z5265,Z1706,Z1706⟩,⟨Z2404,(R Z6330 u16 16),Z2404,Z2404⟩,⟨(R Z3182 u64 64),Z7743,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3563,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1153,Z4686,Z1153,Z1153⟩,⟨Z1952,(R Z5567 u112 112),Z1952,Z1952⟩,⟨(R Z2692 u56 56),Z6839,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u65 Z418 65),Z3784,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,(R (R Z4843 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u57 Z2089 57),(R (R Z5754 u106 106) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2844 117),Z7228,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z721 15),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1509,Z5140,Z1509,Z1509⟩,⟨(R (R Z2289 u106 106) u112 112),Z6002,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z2999,(R Z7468 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z987 4),(R Z4394 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,Z5291,Z1788,Z1788⟩,⟨(R u15 Z2420 15),Z6394,(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),Z4524,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1833 4),(R Z5379 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6518,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩⟩,⟨⟨(R Z250 u14 14),Z3641,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1180,(R (R Z4765 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1978,(R Z5670 u106 106),Z1978,Z1978⟩,⟨(R u53 Z2735 53),Z6968,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3858,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1391 91),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2189,(R Z5787 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2914 57),Z7353,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4146,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1562 32),(R Z5172 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2334,Z6142,Z2334,Z2334⟩,⟨(R Z3074 u64 64),Z7522,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3465,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1101,(R Z4582 u106 106),Z1101,Z1101⟩,⟨Z1871,Z5529,Z1871,Z1871⟩,⟨Z2600,Z6622,Z2600,Z2600⟩⟩,⟨⟨(R Z328 u79 79),Z3708,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1242 57),(R (R Z4785 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2013,Z5700,Z2013,Z2013⟩,⟨(R u53 Z2758 53),(R Z7073 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3881,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1446 u96 96),(R (R (R Z4884 u14 14) u78 78) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2224,Z5815,Z2224,Z2224⟩,⟨(R u121 Z2936 121),(R Z7428 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z903,Z4218,Z903,Z903⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5229,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2360,(R Z6294 u16 16),Z2360,Z2360⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7693,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3528,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1123,(R Z4654 u112 112),Z1123,Z1123⟩,⟨Z1928,(R Z5550 u106 106),Z1928,Z1928⟩,⟨Z2649,(R Z6716 u16 16),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z371 68),Z3756,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1310,(R (R Z4818 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2045,Z5730,Z2045,Z2045⟩,⟨Z2806,(R Z7190 u16 16),Z2806,Z2806⟩⟩,⟨⟨Z645,(R (R Z4002 u14 14) u78 78),Z645,Z645⟩,⟨Z1490,Z5074,Z1490,Z1490⟩,⟨Z2245,(R Z5844 u112 112),Z2245,Z2245⟩,⟨(R u57 Z2952 57),(R Z7449 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z954 91),Z4290,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1729,(R Z5271 u106 106),Z1729,Z1729⟩,⟨(R u15 Z2408 15),(R Z6338 u16 16),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u128 Z3198 128),Z7787,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨Z175,Z3585,Z175,Z175⟩,⟨Z1158,Z4702,Z1158,Z1158⟩,⟨Z1959,Z5578,Z1959,Z1959⟩,⟨(R u120 Z2698 120),(R Z6902 u16 16),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3794,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1340,(R (R Z4848 u14 14) u78 78),Z1340,Z1340⟩,⟨(R u121 Z2123 121),(R Z5759 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2848 117),Z7250,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4032 u14 14) u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1518,Z5147,Z1518,Z1518⟩,⟨(R Z2293 u112 112),Z6030,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u57 Z3010 57),(R Z7474 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z1002 68),Z4412,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1796,(R Z5297 u112 112),Z1796,Z1796⟩,⟨Z2441,Z6426,Z2441,Z2441⟩,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R u128 (R u120 Z3301 120) 128),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),Z4494,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1813,Z5331,Z1813,Z1813⟩,⟨(R (R Z2451 u79 79) u112 112),Z6462,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3595,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1165,Z4732,Z1165,Z1165⟩,⟨Z1966,Z5655,Z1966,Z1966⟩,⟨(R u120 Z2710 120),(R Z6933 u16 16),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z440,Z3803,Z440,Z440⟩,⟨(R u91 Z1373 91),(R (R Z4853 u14 14) u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2138,(R Z5765 u106 106),Z2138,Z2138⟩,⟨(R u120 Z2895 120),Z7255,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z4041 u14 14) u78 78),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5156 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2318,Z6074,Z2318,Z2318⟩,⟨(R u121 Z3028 121),(R Z7480 u16 16),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),Z4544,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1848 68),(R Z5397 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6546,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z270,Z3675,Z270,Z270⟩,⟨(R u32 Z1190 32),(R (R Z4772 u14 14) u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1998,Z5678,Z1998,Z1998⟩,⟨(R u117 Z2741 117),Z7004,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z523,Z3863,Z523,Z523⟩,⟨(R u32 Z1407 32),(R (R Z4871 u14 14) u78 78),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2210,Z5795,Z2210,Z2210⟩,⟨(R u57 Z2921 57),(R Z7400 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z864,Z4170,Z864,Z864⟩,⟨(R u15 Z1573 15),Z5182,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2345,(R Z6174 u16 16),Z2345,Z2345⟩,⟨(R u128 Z3084 128),Z7602,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3489,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1107,Z4620,Z1107,Z1107⟩,⟨(R u117 Z1900 117),Z5534,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2608,Z6646,Z2608,Z2608⟩⟩,⟨⟨Z334,Z3719,Z334,Z334⟩,⟨(R u121 Z1271 121),(R (R Z4791 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2023,(R (R Z5710 u106 106) u112 112),Z2023,Z2023⟩,⟨(R u53 Z2763 53),Z7084,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3886,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1470,(R (R Z4891 u14 14) u78 78),Z1470,Z1470⟩,⟨Z2233,(R Z5822 u112 112),Z2233,Z2233⟩,⟨(R u121 Z2941 121),(R Z7435 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z914,Z4234,Z914,Z914⟩,⟨Z1680,Z5249,Z1680,Z1680⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6312 u16 16),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7723,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3536,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1128,(R Z4670 u112 112),Z1128,Z1128⟩,⟨Z1939,Z5558,Z1939,Z1939⟩,⟨Z2668,(R Z6782 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z379 68),Z3763,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1325,(R (R Z4824 u14 14) u78 78),Z1325,Z1325⟩,⟨(R u120 Z2062 120),(R Z5736 u112 112),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u53 Z2821 53),(R Z7195 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4014 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1499,Z5110,Z1499,Z1499⟩,⟨Z2255,Z5862,Z2255,Z2255⟩,⟨(R u121 Z2973 121),(R Z7456 u16 16),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z973 4),Z4312,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1760 u106 106),Z5282,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2413,Z6358,Z2413,Z2413⟩,⟨Z3228,Z7827,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z4506,Z1023,Z1023⟩,⟨Z1817,(R Z5356 u112 112),Z1817,Z1817⟩,⟨Z2456,Z6480,Z2456,Z2456⟩⟩,⟨⟨(R u65 Z213 65),Z3615,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1173,(R (R Z4756 u14 14) u78 78),Z1173,Z1173⟩,⟨Z1971,Z5661,Z1971,Z1971⟩,⟨(R u53 Z2724 53),(R Z6937 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3830,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1377 91),(R (R Z4858 u14 14) u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2149,(R (R Z5771 u106 106) u112 112),Z2149,Z2149⟩,⟨(R u128 (R u120 Z2900 120) 128),(R Z7297 u16 16),(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4046 u14 14) u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1551 u78 78),Z5162,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2322,(R Z6110 u16 16),Z2322,Z2322⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7486 u16 16),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3413,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,(R Z4554 u106 106),Z1087,Z1087⟩,⟨(R u68 Z1857 68),Z5407,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2560,Z6558,Z2560,Z2560⟩⟩,⟨⟨(R Z279 u78 78),Z3684,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u120 Z1212 120),(R (R Z4776 u14 14) u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2004,Z5685,Z2004,Z2004⟩,⟨(R u117 Z2745 117),Z7028,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z546,Z3874,Z546,Z546⟩,⟨(R u91 Z1422 91),(R (R (R Z4876 u14 14) u78 78) u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2216,(R Z5800 u112 112),Z2216,Z2216⟩,⟨(R u57 Z2928 57),(R Z7407 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z887,Z4190,Z887,Z887⟩,⟨(R u91 Z1597 91),Z5190,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2349,Z6206,Z2349,Z2349⟩,⟨(R u128 Z3091 128),Z7657,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3496,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1115,Z4637,Z1115,Z1115⟩,⟨(R u117 Z1909 117),Z5541,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2622,Z6666,Z2622,Z2622⟩⟩,⟨⟨(R u4 Z346 4),Z3729,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R (R Z4796 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2027,Z5717,Z2027,Z2027⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7124,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z3982 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1474,(R (R Z4896 u14 14) u78 78),Z1474,Z1474⟩,⟨Z2237,Z5830,Z2237,Z2237⟩,⟨(R u121 Z2945 121),(R Z7440 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z938 u27 27),Z4266,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1698 65),Z5260,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,(R Z6326 u16 16),Z2401,Z2401⟩,⟨(R Z3179 u64 64),Z7736,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3542,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1137,Z4676,Z1137,Z1137⟩,⟨Z1948,Z5564,Z1948,Z1948⟩,⟨Z2681,(R Z6788 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z392 1),Z3780,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1330,(R (R Z4840 u14 14) u78 78),Z1330,Z1330⟩,⟨(R Z2078 u112 112),Z5750,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7200 u16 16),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u15 Z718 15),(R (R (R Z4021 u14 14) u78 78) u112 112),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 Z1504 32),(R Z5131 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2267,Z5974,Z2267,Z2267⟩,⟨(R u121 Z2979 121),(R Z7463 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4382 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1764 u106 106),Z5287,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u15 Z2417 15),Z6382,(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3341,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R Z4514 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),(R Z5373 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6494,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩⟩,⟨⟨Z225,Z3620,Z225,Z225⟩,⟨Z1177,(R (R (R Z4761 u14 14) u78 78) u112 112),Z1177,Z1177⟩,⟨Z1975,(R Z5666 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2729 53),(R Z6941 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3840,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1388 91),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2159,(R Z5780 u106 106),Z2159,Z2159⟩,⟨(R u120 Z2904 120),(R Z7303 u16 16),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u1 Z819 1),Z4126,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5166,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2328,Z6126,Z2328,Z2328⟩,⟨Z3052,Z7512,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3422,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1097,(R Z4566 u106 106),Z1097,Z1097⟩,⟨(R u68 Z1863 68),(R Z5522 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2582,Z6602,Z2582,Z2582⟩⟩,⟨⟨(R u15 Z301 15),Z3692,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u120 Z1224 120),(R (R Z4781 u14 14) u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2009,(R Z5691 u112 112),Z2009,Z2009⟩,⟨(R u117 Z2751 117),(R Z7068 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3878,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1430 91),(R (R Z4881 u14 14) u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2221,Z5808,Z2221,Z2221⟩,⟨(R u121 Z2932 121),(R Z7423 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z897,Z4211,Z897,Z897⟩,⟨(R u32 Z1611 32),Z5224,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2354,Z6226,Z2354,Z2354⟩,⟨Z3098,Z7682,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3505,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1119,Z4648,Z1119,Z1119⟩,⟨(R u117 Z1917 117),(R Z5545 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2639,Z6682,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z365 68),Z3738,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1300,(R (R Z4815 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2032,Z5724,Z2032,Z2032⟩,⟨(R u117 Z2787 117),Z7178,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z618,(R (R Z3988 u14 14) u78 78),Z618,Z618⟩,⟨Z1481,(R (R Z4903 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2241,(R Z5838 u112 112),Z2241,Z2241⟩,⟨(R u57 Z2949 57),(R Z7445 u16 16),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z945 91),Z4278,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨(R u15 Z2405 15),(R Z6331 u16 16),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3183,Z7759,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3566,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1155,Z4690,Z1155,Z1155⟩,⟨Z1954,(R Z5569 u112 112),Z1954,Z1954⟩,⟨(R u120 Z2693 120),Z6859,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z421 65),Z3787,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,(R (R Z4844 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u57 Z2095 57),(R Z5755 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2845 117),Z7238,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4026 u14 14) u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1511 32),(R Z5141 u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6006,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u57 Z3000 57),(R Z7469 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z989 4),Z4398,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,(R Z5292 u112 112),Z1789,Z1789⟩,⟨(R u15 Z2421 15),Z6402,(R u15 Z2421 15),(R u15 Z2421 15)⟩,(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3355,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),(R Z4526 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1834 4),(R Z5381 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6520,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z251,Z3642,Z251,Z251⟩,⟨Z1181,(R (R Z4766 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1982,(R Z5671 u106 106),Z1982,Z1982⟩,⟨(R u53 Z2736 53),Z6979,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z493,Z3859,Z493,Z493⟩,⟨(R u91 Z1392 91),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2194,(R Z5788 u106 106),Z2194,Z2194⟩,⟨(R u57 Z2916 57),Z7358,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4150 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5173 u112 112),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2336,Z6146,Z2336,Z2336⟩,⟨(R Z3075 u64 64),Z7541,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3467,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1102,(R Z4586 u106 106),Z1102,Z1102⟩,⟨(R u53 Z1874 53),Z5530,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2602,Z6630,Z2602,Z2602⟩⟩,⟨⟨(R Z329 u79 79),Z3710,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1254 57),(R (R Z4787 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2014,Z5706,Z2014,Z2014⟩,⟨(R u53 Z2759 53),(R Z7074 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3882,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,(R (R (R Z4886 u14 14) u78 78) u112 112),Z1447,Z1447⟩,⟨Z2226,Z5816,Z2226,Z2226⟩,⟨(R u121 Z2937 121),(R Z7429 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z905,Z4222,Z905,Z905⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5230,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2362,(R Z6298 u16 16),Z2362,Z2362⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7694,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3530,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1124,(R Z4656 u112 112),Z1124,Z1124⟩,⟨Z1931,Z5551,Z1931,Z1931⟩,⟨Z2660,(R Z6749 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z372 68),Z3758,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1311,(R (R (R Z4819 u14 14) u78 78) u112 112),Z1311,Z1311⟩,⟨(R Z2053 u56 56),Z5731,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u53 Z2817 53),(R Z7191 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4004 u14 14) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1495,(R Z5081 u112 112),Z1495,Z1495⟩,⟨Z2246,(R Z5845 u112 112),Z2246,Z2246⟩,⟨(R u57 Z2953 57),(R Z7450 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z958 91),Z4294,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1734,(R Z5274 u106 106),Z1734,Z1734⟩,⟨Z2409,(R Z6340 u16 16),Z2409,Z2409⟩,⟨(R u128 Z3199 128),Z7788,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3589,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1160,Z4704,Z1160,Z1160⟩,⟨Z1961,Z5584,Z1961,Z1961⟩,⟨(R u120 Z2699 120),Z6907,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z428 65),Z3795,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1368 91),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2125 121),(R Z5760 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 (R u120 Z2890 120) 128),Z7251,(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R (R Z4037 u14 14) u78 78),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨Z1531,(R Z5148 u106 106),Z1531,Z1531⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6042 u16 16),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u57 Z3011 57),(R Z7475 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z1004 68),Z4414,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,Z5305,Z1799,Z1799⟩,⟨Z2444,Z6430,Z2444,Z2444⟩,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),Z4501,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1814,(R Z5333 u112 112),Z1814,Z1814⟩,⟨(R (R Z2452 u79 79) u112 112),Z6466,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3596,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1166,(R (R Z4751 u14 14) u78 78),Z1166,Z1166⟩,⟨Z1968,(R Z5656 u112 112),Z1968,Z1968⟩,⟨Z2716,(R Z6934 u16 16),Z2716,Z2716⟩⟩,⟨⟨Z450,Z3806,Z450,Z450⟩,⟨(R u91 Z1374 91),(R (R Z4854 u14 14) u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2140,(R Z5766 u106 106),Z2140,Z2140⟩,⟨(R u128 (R u120 Z2896 120) 128),Z7260,(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R Z4042 u14 14) u78 78),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R Z1548 u96 96),Z5157,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2319,Z6082,Z2319,Z2319⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7481 u16 16),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3376,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),Z4548,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1851 68),(R Z5401 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6550,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z275 u78 78),Z3677,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1193 32),(R (R Z4773 u14 14) u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2001,Z5681,Z2001,Z2001⟩,⟨(R u117 Z2742 117),Z7006,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3866,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u32 Z1412 32),(R (R Z4873 u14 14) u78 78),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2212,(R Z5796 u112 112),Z2212,Z2212⟩,⟨(R u57 Z2922 57),(R Z7401 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z879,Z4178,Z879,Z879⟩,⟨(R u91 Z1590 91),Z5184,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2346,Z6186,Z2346,Z2346⟩,⟨(R u128 Z3085 128),Z7643,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3491,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1110,(R Z4624 u112 112),Z1110,Z1110⟩,⟨(R u117 Z1903 117),(R Z5535 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2609,Z6654,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z335 4),Z3721,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2024,(R Z5714 u106 106),Z2024,Z2024⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7118,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z3978 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1471,(R (R Z4892 u14 14) u78 78),Z1471,Z1471⟩,⟨Z2234,Z5826,Z2234,Z2234⟩,⟨(R u121 Z2942 121),(R Z7436 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z915,Z4242,Z915,Z915⟩,⟨(R u65 Z1689 65),(R Z5251 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z6314 u16 16),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7727,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3538,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,(R Z4671 u112 112),Z1129,Z1129⟩,⟨Z1940,(R Z5559 u112 112),Z1940,Z1940⟩,⟨Z2669,(R Z6783 u16 16),Z2669,Z2669⟩⟩,⟨⟨Z384,Z3775,Z384,Z384⟩,⟨Z1326,(R (R Z4825 u14 14) u78 78),Z1326,Z1326⟩,⟨(R u120 Z2066 120),(R Z5737 u112 112),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u53 Z2822 53),(R Z7197 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4016 u14 14) u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1500,Z5112,Z1500,Z1500⟩,⟨Z2261,Z5866,Z2261,Z2261⟩,⟨(R u121 Z2974 121),(R Z7457 u16 16),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z976 4),Z4374,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1761,Z5283,Z1761,Z1761⟩,⟨(R u15 Z2414 15),Z6362,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3232 u64 64),Z7833,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),Z4509,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,Z5357,Z1818,Z1818⟩,⟨Z2459,Z6482,Z2459,Z2459⟩⟩,⟨⟨(R u65 Z214 65),Z3616,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1174,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1174,Z1174⟩,⟨Z1972,(R Z5663 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2725 53),(R Z6938 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3833,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u91 Z1379 91),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2151,(R (R Z5772 u106 106) u112 112),Z2151,Z2151⟩,⟨(R u120 Z2901 120),(R Z7298 u16 16),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z811,(R (R Z4047 u14 14) u78 78),Z811,Z811⟩,⟨(R (R Z1552 u78 78) u96 96),Z5163,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2323,Z6114,Z2323,Z2323⟩,⟨(R u121 Z3039 121),Z7502,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3415,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R Z4558 u106 106),Z1088,Z1088⟩,⟨(R u68 Z1859 68),Z5411,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2573,Z6562,Z2573,Z2573⟩⟩,⟨⟨(R Z280 u78 78),Z3686,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u120 Z1215 120),(R (R (R Z4777 u14 14) u78 78) u112 112),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2005,Z5686,Z2005,Z2005⟩,⟨(R u117 Z2747 117),Z7031,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3875,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1423 91),(R (R Z4877 u14 14) u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2217,(R Z5801 u112 112),Z2217,Z2217⟩,⟨(R u57 Z2929 57),(R Z7417 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z890,Z4198,Z890,Z890⟩,⟨(R (R Z1603 u79 79) u96 96),Z5191,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2350,Z6214,Z2350,Z2350⟩,⟨(R u128 Z3095 128),Z7663,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3498,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1116,Z4638,Z1116,Z1116⟩,⟨(R u117 Z1911 117),(R Z5542 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2623,Z6674,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z347 4),Z3733,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),(R (R Z4797 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2028,(R Z5718 u112 112),Z2028,Z2028⟩,⟨(R u117 Z2784 117),Z7147,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z599,(R (R Z3983 u14 14) u78 78),Z599,Z599⟩,⟨Z1475,(R (R Z4897 u14 14) u78 78),Z1475,Z1475⟩,⟨Z2238,Z5831,Z2238,Z2238⟩,⟨Z2946,(R Z7441 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z940,Z4270,Z940,Z940⟩,⟨(R u65 Z1700 65),(R Z5261 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2402,(R Z6328 u16 16),Z2402,Z2402⟩,⟨(R Z3180 u64 64),Z7737,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3547,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,Z4682,Z1146,Z1146⟩,⟨Z1949,Z5565,Z1949,Z1949⟩,⟨(R Z2688 u56 56),(R Z6790 u16 16),(R Z2688 u56 56),(R Z2688 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),Z3782,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,(R (R Z4841 u14 14) u78 78),Z1331,Z1331⟩,⟨Z2083,Z5752,Z2083,Z2083⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7205,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1505,Z5136,Z1505,Z1505⟩,⟨Z2276,Z5982,Z2276,Z2276⟩,⟨(R u121 Z2981 121),(R Z7464 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z984 4),Z4386,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,Z5289,Z1765,Z1765⟩,⟨Z2418,Z6388,Z2418,Z2418⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R Z4516 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1828 4),(R (R Z5375 u106 106) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6510,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩⟩,⟨⟨Z228,Z3629,Z228,Z228⟩,⟨Z1178,(R (R Z4762 u14 14) u78 78),Z1178,Z1178⟩,⟨Z1976,(R Z5667 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2731 53),(R Z6942 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3841,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1389 91),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2161,(R Z5781 u106 106),Z2161,Z2161⟩,⟨(R u128 (R u120 Z2905 120) 128),(R Z7304 u16 16),(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨Z833,Z4134,Z833,Z833⟩,⟨(R u32 Z1557 32),Z5169,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2330,Z6130,Z2330,Z2330⟩,⟨Z3072,Z7514,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3430,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,(R Z4570 u106 106),Z1098,Z1098⟩,⟨(R u68 Z1864 68),Z5523,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2585,Z6610,Z2585,Z2585⟩⟩,⟨⟨Z317,Z3694,Z317,Z317⟩,⟨(R Z1229 u96 96),(R (R Z4782 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2010,(R Z5692 u112 112),Z2010,Z2010⟩,⟨(R u117 Z2752 117),(R Z7071 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3879,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1435,(R (R Z4882 u14 14) u78 78),Z1435,Z1435⟩,⟨Z2222,Z5809,Z2222,Z2222⟩,⟨(R u121 Z2933 121),(R Z7424 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z899,Z4212,Z899,Z899⟩,⟨(R u32 Z1617 32),(R Z5225 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2356,(R Z6234 u16 16),Z2356,Z2356⟩,⟨Z3102,Z7689,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3506,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1120,(R Z4650 u112 112),Z1120,Z1120⟩,⟨Z1919,(R Z5548 u106 106),Z1919,Z1919⟩,⟨Z2645,Z6690,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z366 68),Z3739,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1302,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1302,Z1302⟩,⟨Z2035,(R Z5725 u112 112),Z2035,Z2035⟩,⟨(R u117 Z2788 117),Z7183,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z619,(R (R Z3994 u14 14) u78 78),Z619,Z619⟩,⟨Z1485,(R Z5066 u112 112),Z1485,Z1485⟩,⟨Z2242,(R Z5841 u112 112),Z2242,Z2242⟩,⟨(R u57 Z2950 57),(R Z7447 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z948 91),Z4282,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1720,(R Z5269 u106 106),Z1720,Z1720⟩,⟨Z2406,(R Z6334 u16 16),Z2406,Z2406⟩,⟨(R u128 Z3196 128),Z7760,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3568,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1156,Z4692,Z1156,Z1156⟩,⟨Z1955,(R Z5570 u112 112),Z1955,Z1955⟩,⟨Z2694,Z6874,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z422 65),Z3789,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,(R (R Z4846 u14 14) u78 78),Z1338,Z1338⟩,⟨(R u57 Z2102 57),(R Z5756 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2846 117),Z7248,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4028 u14 14) u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 Z1513 32),Z5142,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6016,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u57 Z3001 57),(R Z7470 u16 16),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z990 4),Z4402,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1790,(R Z5295 u112 112),Z1790,Z1790⟩,⟨Z2438,Z6406,Z2438,Z2438⟩,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3357,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),Z4530,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1836 4),(R Z5383 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6526,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3649,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1182,(R (R Z4767 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1984,Z5672,Z1984,Z1984⟩,⟨(R u117 Z2737 117),Z6982,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z500 15),Z3860,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1393 91),(R (R Z4868 u14 14) u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2196,(R Z5789 u112 112),Z2196,Z2196⟩,⟨(R u57 Z2917 57),Z7365,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4158,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u15 Z1567 15),(R Z5175 u112 112),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2339,Z6150,Z2339,Z2339⟩,⟨(R Z3077 u64 64),Z7542,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3477,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,(R Z4588 u106 106),Z1103,Z1103⟩,⟨(R u53 Z1879 53),Z5531,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2605,Z6634,Z2605,Z2605⟩⟩,⟨⟨Z330,Z3712,Z330,Z330⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4788 u14 14) u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2016,Z5707,Z2016,Z2016⟩,⟨(R u53 Z2760 53),(R Z7077 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3883,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1459,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1459,Z1459⟩,⟨Z2228,(R Z5818 u112 112),Z2228,Z2228⟩,⟨(R u121 Z2938 121),(R Z7430 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z908,(R Z4226 u112 112),Z908,Z908⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5232,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2365,(R Z6302 u16 16),Z2365,Z2365⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7695,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3531,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,(R Z4662 u112 112),Z1125,Z1125⟩,⟨Z1933,(R Z5552 u112 112),Z1933,Z1933⟩,⟨Z2661,Z6754,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z373 68),Z3759,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1313,(R (R Z4820 u14 14) u78 78),Z1313,Z1313⟩,⟨(R Z2055 u56 56),(R Z5732 u112 112),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u53 Z2818 53),(R Z7192 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4008 u14 14) u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1496,Z5087,Z1496,Z1496⟩,⟨Z2248,(R Z5846 u112 112),Z2248,Z2248⟩,⟨(R u57 Z2954 57),(R Z7451 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z961 91),Z4302,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1735,(R Z5275 u106 106),Z1735,Z1735⟩,⟨(R u15 Z2410 15),(R Z6342 u16 16),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u128 Z3200 128),Z7789,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3591,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1161,Z4722,Z1161,Z1161⟩,⟨Z1962,Z5585,Z1962,Z1962⟩,⟨(R u120 Z2703 120),Z6912,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z430 65),Z3799,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1369 91),(R (R Z4850 u14 14) u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u121 Z2126 121),(R (R Z5761 u106 106) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u120 Z2891 120),Z7252,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R (R Z4038 u14 14) u78 78),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨Z1533,(R (R Z5150 u106 106) u112 112),Z1533,Z1533⟩,⟨Z2295,Z6046,Z2295,Z2295⟩,⟨(R u57 Z3013 57),(R Z7476 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z1006 68),Z4418,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1802,Z5306,Z1802,Z1802⟩,⟨(R Z2448 u112 112),Z6442,(R Z2448 u112 112),(R Z2448 u112 112)⟩,(R u128 Z3291 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38427 ok38427)
