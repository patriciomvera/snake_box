import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s27029 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3539303) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 1144026463994544204) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980291) (lf 8117261023746805940236) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243941) (lf 8560081971703559094304) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624369291) (lf 8926396500) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688721) (lf 1035951067114553440) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107619411) (lf 7010483402019495477262) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 8560181059691454447664) (lf 958547) (lf 958547))) (node (node (lf 118207768879251) (lf 1144008871808794668) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 1022405086409916438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52233044189211) (lf 7010591491709087449108) (lf 52233044189211) (lf 52233044189211)) (lf 8523604031)) (node (node (lf 10478164998020239884300) (lf 1144013269855305780) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 12752126112) (lf 1022438073504071728) (lf 12752126112) (lf 12752126112)) (node (lf 53332555800609) (lf 891795194289553430) (lf 53332555800609) (lf 53332555800609)) (lf 3424567))) (node (node (node (lf 106501) (lf 3441021) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 1026938369496236116) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 7969822179145682452492) (lf 114912724082829) (lf 114912724082829)) (node (lf 893027) (lf 8117540257918819696672) (lf 893027) (lf 893027))) (node (node (lf 9961448974183116652550) (lf 123154228772960) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170915) (lf 1022399588180606988) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 8191183109130111352846) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056371) (lf 8117450199120411656248) (lf 2056371) (lf 2056371))) (node (node (lf 5972959257) (lf 963882476215304238) (lf 5972959257) (lf 5972959257)) (node (lf 833265998702641304) (lf 1022408385213284378) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510321755) (lf 8560226080294565445652) (lf 6510321755) (lf 6510321755)) (lf 3195139)) (node (node (lf 6375858203) (lf 963870383332311094) (lf 6375858203) (lf 6375858203)) (node (lf 97926681115943860034904068) (lf 1022424880303865918) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709622460577) (lf 8191345243114743496726) (lf 123709622460577) (lf 123709622460577)) (lf 3195205))) (node (node (node (lf 204817) (lf 9060384814) (lf 204817) (lf 204817)) (node (lf 12550774955) (lf 126451354222676) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898083468) (lf 5903624714399380570126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 7010591501604692099110) (lf 1958059) (lf 1958059))) (node (node (lf 14026940559) (lf 139646433361925) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025317) (lf 1022399588314824718) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 6124994653782087483412) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 990899676335603772) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 139646433427502) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 1022425977802244128) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761933) (lf 6789122477532624715798) (lf 761933) (lf 761933)) (lf 3326229)) (node (node (lf 11208532131) (lf 100063612108854) (lf 11208532131) (lf 11208532131)) (node (lf 14430036163) (lf 1022439175163199568) (lf 14430036163) (lf 14430036163)) (node (lf 107598678076773038304280644) (lf 7010555466210603302938) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342673))) (node (node (node (lf 1384593) (lf 963872583899070522) (lf 1384593) (lf 1384593)) (node (lf 130303739076749) (lf 1035945569556414550) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632368042000) (lf 8117243010447808053262) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906676909) (lf 828759092486406192) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 9371765739143089799212) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 1022401787740766228) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769429) (lf 7010483405318030360596) (lf 66526963769429) (lf 66526963769429)) (node (lf 1144050110474928310) (lf 8117540278809540624454) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 4093861901) (lf 963869284357554228) (lf 4093861901) (lf 4093861901)) (node (lf 8523341883) (lf 1022418281623388198) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195735) (lf 7969741119849947774998) (lf 123710025195735) (lf 123710025195735)) (lf 3162407)) (node (node (lf 99517413499043) (lf 1008908578629353530) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 666609714691473420) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 8117423161029972967450) (lf 57731273252903) (lf 57731273252903)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 1035927981128999046) (lf 963882478497087564) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1794251) (lf 720652910220017676) (lf 1794251) (lf 1794251)) (node (lf 62129454243913) (lf 8191183119025716002848) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3020038157) (lf 981902375571374166) (lf 3020038157) (lf 3020038157)) (node (lf 11216124826914660876304) (lf 1144037459111051360) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569923) (lf 8191075022739054264334) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 8117540266714912718896) (lf 679987) (lf 679987))) (node (node (lf 963853893275631750) (lf 98964099989550) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279136309) (lf 124804636573718) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765561280206010400794) (lf 8117396136133673811988) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 1148555360443678910)) (node (node (lf 6375612443) (lf 9371783759039157452854) (lf 6375612443) (lf 6375612443)) (node (lf 4765294659) (lf 1022424879901212728) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 999881586957058070) (lf 53332287299617) (lf 53332287299617)) (lf 3277113))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 1144031961552699476) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323589) (lf 936825693676208140) (lf 130306155323589) (lf 130306155323589)) (node (lf 909355) (lf 747687702123823140) (lf 909355) (lf 909355))) (node (node (lf 2214731791) (lf 1035953267681312868) (lf 2214731791) (lf 2214731791)) (node (lf 12282388627) (lf 1022408384273760268) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 990869989521588238) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056518695862450) (lf 8191327247407931654200) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393367) (lf 139646433132590) (lf 12416393367) (lf 12416393367)) (node (lf 34638710399003) (lf 1022424877887946778) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241869909) (lf 8560280123490093989908) (lf 6241869909) (lf 6241869909)) (lf 3383707)) (node (node (lf 6375858191) (lf 981884781841825846) (lf 6375858191) (lf 6375858191)) (node (lf 8412634141899923931268) (lf 1022431477776384068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976446263456) (lf 6789122479731647971354) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211591))) (node (node (node (lf 598041) (lf 139647037456430) (lf 598041) (lf 598041)) (node (lf 1417261) (lf 139646433362004) (lf 1417261) (lf 1417261)) (node (lf 14027382927) (lf 7674512145478718750734) (lf 14027382927) (lf 14027382927)) (node (lf 2056363) (lf 8560118003799113007142) (lf 2056363) (lf 2056363))) (node (node (lf 11879587985) (lf 139646433427461) (lf 11879587985) (lf 11879587985)) (node (lf 1098979476296319140) (lf 1022408384407977998) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002144061571270) (lf 7674521155976508391444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 990910671452045372) (lf 8523800679) (lf 8523800679))) (node (node (lf 102264984453258) (lf 837768494254080052) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094124077) (lf 1022439171941974048) (lf 4094124077) (lf 4094124077)) (node (lf 14832845004) (lf 7305631311597431685142) (lf 14832845004) (lf 14832845004)) (lf 3293463)) (node (node (lf 12013854883) (lf 7896125300132025040954) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 1044959922616074328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132933) (lf 8560081968405024210970) (lf 130307766132933) (lf 130307766132933)) (lf 3490133))) (node (node (node (lf 1646761) (lf 102263641997370) (lf 1646761) (lf 1646761)) (node (lf 1062944631225090188) (lf 1144031961552978006) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461164236816) (lf 6493947546356924235790) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523751535) (lf 855780690384879664) (lf 8523751535) (lf 8523751535))) (node (node (lf 5704458261) (lf 94565516869676) (lf 5704458261) (lf 5704458261)) (node (lf 105015777091735) (lf 1022413882368851988) (lf 105015777091735) (lf 105015777091735)) (node (lf 103972048106303450790821912) (lf 8560009907512451268628) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8120901689) (lf 8560280160873489334360) (lf 8120901689) (lf 8120901689))) (node (node (lf 4093911061) (lf 1008905280094470196) (lf 4093911061) (lf 4093911061)) (node (lf 8523341871) (lf 1022425978204897318) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862871) (lf 7010555464011580047382) (lf 140202833862871) (lf 140202833862871)) (lf 3359023)) (node (node (lf 125906229502117) (lf 1035930176393625658) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 8191020978444014092300) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777095) (lf 8117504225823265783834) (lf 131407277777095) (lf 131407277777095)) (lf 3244383)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 981896877006602316) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 8191075021639542636556) (lf 1679437) (lf 1679437)) (node (lf 62129454227497) (lf 1044923081459990560) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 112711552835723) (lf 117656670568534) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 1144039658134306916) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 8560036925811680657422) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007267) (lf 855785088431390776) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 1008906378532012078) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289750265880) (lf 1022431474689376278) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 121510733373595) (lf 936830091722719252) (lf 121510733373595) (lf 121510733373595)) (lf 1040505)) (node (node (lf 4228128783) (lf 8486421108292781178934) (lf 4228128783) (lf 4228128783)) (node (lf 13624729795) (lf 1044959920468590648) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 8191210135125922136086) (lf 123710025212113) (lf 123710025212113)) (lf 3391803))) (node (node (node (lf 122887) (lf 3473791) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 1144034160575987796) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 1044912086343712780) (lf 121509793800333) (lf 121509793800333)) (node (lf 13355938164704931299370) (lf 855774093315112996) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 3288473613) (lf 126452897808486) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286629) (lf 1022424876948422668) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110882003) (lf 8117423154432903200782) (lf 122610110882003) (lf 122610110882003)) (node (lf 958565) (lf 882809985133166652) (lf 958565) (lf 958565))) (node (node (lf 14563877013) (lf 119854284357678) (lf 14563877013) (lf 14563877013)) (node (lf 11584825526706189451290) (lf 999883786316136474) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510321749) (lf 693636810013884438) (lf 6510321749) (lf 6510321749)) (lf 3260681)) (node (node (lf 270353) (lf 1008906379606097974) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 1044959921273897028) (lf 1630279) (lf 1630279)) (node (lf 811043) (lf 7969714100451206758426) (lf 811043) (lf 811043)) (lf 3342663))) (node (node (node (lf 1253511) (lf 100064484524086) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 981902374564741206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071978771065159878) (lf 5903633721598635327502) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 925805) (lf 990883183661121574) (lf 925805) (lf 925805))) (node (node (lf 1543675923) (lf 94565516558380) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296204436) (lf 1022424877082640398) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002144061472918) (lf 6789095454835348815892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 1044956066809086012) (lf 7986798647) (lf 7986798647))) (node (node (lf 981886983751221386) (lf 8265060178308352278580) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 499765) (lf 124805576097828) (lf 499765) (lf 499765)) (node (lf 6510338139) (lf 8191075027137100775446) (lf 6510338139) (lf 6510338139)) (lf 3522845)) (node (node (lf 55528894308389) (lf 1144016568389894202) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286983) (lf 639588116927201292) (lf 5973286983) (lf 5973286983)) (node (lf 128108474179749) (lf 882790193923850266) (lf 128108474179749) (lf 128108474179749)) (lf 3490135))) (node (node (node (lf 9597722763) (lf 963882479503720524) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 1035947768579670106) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085556937) (lf 7674539167076483022862) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735087) (lf 972874282441343024) (lf 8523735087) (lf 8523735087))) (node (node (lf 83572884127876) (lf 981879284283686956) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015642841239) (lf 1022424877485293588) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509721) (lf 6789149498030877360148) (lf 123709622509721) (lf 123709622509721)) (lf 2056411)) (node (node (lf 6241624097) (lf 1026919678603984948) (lf 6241624097) (lf 6241624097)) (node (lf 140200551866551) (lf 1044926379995193382) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114587355) (lf 8560081966206000955414) (lf 17114587355) (lf 17114587355)) (lf 3522863)) (node (node (lf 8412526040113556504708) (lf 1144016568390189114) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638077641) (lf 7010438364923710062604) (lf 15638077641) (lf 15638077641)) (node (lf 131407143297191) (lf 8191345245313766752282) (lf 131407143297191) (lf 131407143297191)) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 112158240014412) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 7674638245168773726220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1049465172316979368) (lf 7969930276531855818784) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918828891447050372) (lf 1144031962157006934) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691405347) (lf 1144040757646000230) (lf 3691405347) (lf 3691405347)) (node (lf 102762974726248130400632852) (lf 8191147080333092323342) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023635) (lf 999900278654730296) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 102262098051118) (lf 2214797333) (lf 2214797333)) (node (lf 12416639145) (lf 1022439171270885398) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029609626) (lf 1044916484390223892) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 991345)) (node (node (lf 4228079639) (lf 1026920777310175286) (lf 4228079639) (lf 4228079639)) (node (lf 55531042086981) (lf 124809065988156) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 8560226081394077073430) (lf 123710025113761) (lf 123710025113761)) (lf 3522875))) (node (node (node (lf 1171591) (lf 94566926450732) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 1144037459110920276) (lf 3959791659) (lf 3959791659)) (node (lf 8117504253868195217548) (lf 8560226075896518934540) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 792724797909237798) (lf 1941675) (lf 1941675))) (node (node (lf 5436219409) (lf 8053981189) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 1022438071088152588) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653084887) (lf 8191345238716696985614) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564533) (lf 990896377800671292) (lf 7852564533) (lf 7852564533))) (node (node (lf 7969822190145161576596) (lf 1144037459110920238) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998078634) (lf 1022413883174158368) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 794717) (lf 8191048005539336503318) (lf 794717) (lf 794717)) (lf 3244303)) (node (node (lf 15100813457) (lf 1026920778115612726) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 1022439174492110918) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 6789149501329412243482) (lf 1859747) (lf 1859747)) (lf 3490125))) (node (node (node (lf 1253509) (lf 100063611633671) (lf 1253509) (lf 1253509)) (node (lf 95119232770189) (lf 1008923971792142422) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978771065127054) (lf 7010438366023221690382) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 893005) (lf 8560226090190170095654) (lf 893005) (lf 893005))) (node (node (lf 14161191059) (lf 8264952087519248678956) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 1022438071222370318) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 8559982885914686996500) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783927) (lf 8117540274411494113342) (lf 17114783927) (lf 17114783927))) (node (node (lf 6241394715) (lf 98963563380788) (lf 6241394715) (lf 6241394715)) (node (lf 4228341815) (lf 1022435873675477028) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 6494001593950499291158) (lf 6376087639) (lf 6376087639)) (lf 3227941)) (node (node (lf 88255274414891845003001860) (lf 8265123232001670463546) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 5682263784414951669772) (lf 7047028805) (lf 7047028805)) (node (lf 9003074085041039229092) (lf 990876586591354906) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293529))) (node (node (node (lf 10403045515) (lf 123154228576340) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 1144034160576233562) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 6125039686479826386958) (lf 5839167571) (lf 5839167571)) (node (lf 7584161873) (lf 7969876242132420296752) (lf 7584161873) (lf 7584161873))) (node (node (lf 1237015) (lf 1026915281094344748) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1022438071625023508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311374549144) (lf 7674638249566820237332) (lf 119311374549144) (lf 119311374549144)) (lf 761917)) (node (node (lf 6241624077) (lf 1035926878395613236) (lf 6241624077) (lf 6241624077)) (node (lf 12819243169) (lf 1022424879364341808) (lf 12819243169) (lf 12819243169)) (node (lf 53332690018385) (lf 8191183113528157863958) (lf 53332690018385) (lf 53332690018385)) (lf 3375413)) (node (node (lf 88858040197222780681601030) (lf 1026932871938080844) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107537483) (lf 6789095450437302304780) (lf 6107537483) (lf 6107537483)) (node (lf 8781695141208057757862) (lf 8560036935707285307424) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359079))))) (node (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 819747502366670982) (lf 8265105227498765598796) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14698520779) (lf 8559982881516640485388) (lf 14698520779) (lf 14698520779)) (node (lf 66527500755045) (lf 828750296393383968) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7453250302387237781643) (lf 8926462036) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 1035951067651424352) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698602707) (lf 7674566188674247294990) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 8117504237917893689392) (lf 958515) (lf 958515))) (node (node (lf 118209782161559) (lf 837768490630152238) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 1022407285433204758) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287955625001034) (lf 7231952420594004721684) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 14093884494345342271550)) (node (node (lf 2214813719) (lf 8264979114614571089974) (lf 2214813719) (lf 2214813719)) (node (lf 104465954111648) (lf 1022439173015715888) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510321745) (lf 936831191234347030) (lf 6510321745) (lf 6510321745)) (lf 3473719))) (node (node (node (lf 172037) (lf 3473789) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 1035945568885194836) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 8117396131735627300876) (lf 112713566560397) (lf 112713566560397)) (node (lf 893003) (lf 8191327234213792120864) (lf 893003) (lf 893003))) (node (node (lf 79174434898054) (lf 123154362990688) (lf 79174434898054) (lf 79174434898054)) (node (lf 12148170899) (lf 1022401787203895308) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 855761998687207438) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 8191246182614638837816) (lf 1859795) (lf 1859795))) (node (node (lf 5973155865) (lf 112157702848558) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 1022413882771505178) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 8191327227616722354196) (lf 6510321755) (lf 6510321755)) (lf 3416479)) (node (node (lf 4228046863) (lf 963870383869182006) (lf 4228046863) (lf 4228046863)) (node (lf 125907840311491) (lf 1022431477373730878) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714764496) (lf 8560280124589605617686) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260741))) (node (node (node (lf 335889) (lf 8926396462) (lf 335889) (lf 335889)) (node (lf 11611234443) (lf 126451891093588) (lf 11611234443) (lf 11611234443)) (node (lf 14027415751) (lf 6124985643284297842702) (lf 14027415751) (lf 14027415751)) (node (lf 1859787) (lf 7969822193439333613606) (lf 1859787) (lf 1859787))) (node (node (lf 10805715085) (lf 139646903238768) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025301) (lf 1022401787338113038) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631447) (lf 6789077440436839301140) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 972886377069330492) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107389979) (lf 819754093865517108) (lf 6107389979) (lf 6107389979)) (node (lf 4094124085) (lf 1022431475360464928) (lf 4094124085) (lf 4094124085)) (node (lf 123709890977997) (lf 720658407778156566) (lf 123709890977997) (lf 123709890977997)) (lf 3162391)) (node (node (lf 11476967587) (lf 1144014369366868022) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 1044959922079203408) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076773038304280612) (lf 7674638252865355120666) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375445))) (node (node (node (lf 1646737) (lf 981886982408585274) (lf 1646737) (lf 1646737)) (node (lf 792728653582860428) (lf 1035945570093285462) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716465226405969936) (lf 8191029986742780477454) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 15906480301) (lf 7674674293757002055728) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161240211) (lf 837764096207568940) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 1022405086275698708) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 7674566191972782178324) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147497) (lf 8117540284307098763344) (lf 8121147497) (lf 8121147497))) (node (node (lf 6241345549) (lf 8265123228703135580212) (lf 6241345549) (lf 6241345549)) (node (lf 4228309039) (lf 124805710315558) (lf 4228309039) (lf 4228309039)) (node (lf 15101321435) (lf 8117315072439892623382) (lf 15101321435) (lf 15101321435)) (lf 3211559)) (node (node (lf 125905692565667) (lf 1008908579166224442) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 7010429357724455305228) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798918) (lf 8191210137324945391642) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 9371909871923351961676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663115) (lf 7010483400919983849484) (lf 1663115) (lf 1663115)) (node (lf 62129454243881) (lf 855771894291857440) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5167521805) (lf 1008923973335646294) (lf 5167521805) (lf 5167521805)) (node (lf 11879686313) (lf 1144037459111116896) (lf 11879686313) (lf 11879686313)) (node (lf 14698569875) (lf 8560009904213916385294) (lf 14698569875) (lf 14698569875)) (node (lf 13651122103079349665842) (lf 8560262124484747264048) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 963870386017198214) (lf 1144013269854748718) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 66524279119913) (lf 137998776107030) (lf 66524279119913) (lf 66524279119913)) (node (lf 12765570287405265141786) (lf 8560117993903508357140) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 1148555360443547838)) (node (node (lf 2214780943) (lf 918834385179476022) (lf 2214780943) (lf 2214780943)) (node (lf 13356277955) (lf 1022431476971077688) (lf 13356277955) (lf 13356277955)) (node (lf 6510288929) (lf 1044917583901851670) (lf 6510288929) (lf 6510288929)) (lf 3309881))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 11879653541) (lf 1008926169741606996) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 972854491232043020) (lf 114912724033677) (lf 114912724033677)) (node (lf 811083) (lf 792723698397610020) (lf 811083) (lf 811083))) (node (node (lf 3288473615) (lf 125353386180708) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 1022413881831981068) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 999877188910546958) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 8191345261806441168952) (lf 2007157) (lf 2007157))) (node (node (lf 14563877015) (lf 1008923970718318638) (lf 14563877015) (lf 14563877015)) (node (lf 11584834534455804051498) (lf 1022431474957811738) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241869901) (lf 5903651740395191353366) (lf 6241869901) (lf 6241869901)) (lf 3178761)) (node (node (lf 10551960982613844508694) (lf 981884782378696758) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1026930679425286276) (lf 1022435875822960708) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013430876934635680) (lf 720660606801412122) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3227975))) (node (node (node (lf 598057) (lf 98964972896308) (lf 598057) (lf 598057)) (node (lf 33538393350181) (lf 139646433427540) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966988943) (lf 8117234003248553295886) (lf 14966988943) (lf 14966988943)) (node (lf 1663147) (lf 855775192826740774) (lf 1663147) (lf 1663147))) (node (node (lf 14027071633) (lf 139646903238776) (lf 14027071633) (lf 14027071633)) (node (lf 1098979476296319124) (lf 1022413881966198798) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8191327264458147414166) (lf 8117243013746342936596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 999917870841004092) (lf 8523800663) (lf 8523800663))) (node (node (lf 119857170497674) (lf 837768494790950964) (lf 119857170497674) (lf 119857170497674)) (node (lf 499771) (lf 1044959918857977888) (lf 499771) (lf 499771)) (node (lf 15034196172) (lf 7674566193072293806102) (lf 15034196172) (lf 15034196172)) (lf 3326231)) (node (node (lf 8338730055520019054755) (lf 918836586081779770) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1022439175968505948) (lf 1646665) (lf 1646665)) (node (lf 130307766132901) (lf 828746997858500634) (lf 130307766132901) (lf 130307766132901)) (lf 3359063))) (node (node (node (lf 7379454317793767374980) (lf 102263507845178) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280693858444) (lf 1008926170815397978) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206733) (lf 6789095451536813932558) (lf 15101206733) (lf 15101206733)) (node (lf 7584210991) (lf 882802288551755824) (lf 7584210991) (lf 7584210991))) (node (node (lf 5704687637) (lf 1144008871808499756) (lf 5704687637) (lf 5704687637)) (node (lf 101717107859607) (lf 1022418280415428628) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048137830297584074776) (lf 738671706776043540) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66527500640313) (lf 8560289168072744091736) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6241394709) (lf 1008905280631341108) (lf 6241394709) (lf 6241394709)) (node (lf 12819325111) (lf 1022431475763118118) (lf 12819325111) (lf 12819325111)) (node (lf 17114603743) (lf 7674638250666331865110) (lf 17114603743) (lf 17114603743)) (lf 3408175)) (node (node (lf 6641602578041397330052) (lf 1035930176930496570) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270277) (lf 8559955859918876213260) (lf 14564270277) (lf 14564270277)) (node (lf 135805324288199) (lf 8560226083593100328986) (lf 135805324288199) (lf 135805324288199)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 1008918474770874444) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140421) (lf 8560009903114404757516) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108608659657) (lf 8117423164328507850784) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 774698310208405636) (lf 117656804786262) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 1144039658134372452) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 792711603769704462) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 936849882932019256) (lf 2007251) (lf 2007251))) (node (node (lf 2214797335) (lf 100063074762798) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289616048152) (lf 1022435872735952918) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610245066907) (lf 972858889278554132) (lf 122610245066907) (lf 122610245066907)) (lf 1040497)) (node (node (lf 6375612431) (lf 918834387058524214) (lf 6375612431) (lf 6375612431)) (node (lf 14161600707) (lf 138001460478012) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 8117450180428713984022) (lf 123710025212065) (lf 123710025212065)) (lf 3440955))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 1026943867054456916) (lf 15637815465) (lf 15637815465)) (node (lf 130305886822541) (lf 8117423153333391573004) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958125) (lf 936838887815741476) (lf 1958125) (lf 1958125))) (node (node (lf 5435957261) (lf 126452763656294) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286613) (lf 1022425976460066828) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 8191210130727875624974) (lf 119311441748167) (lf 119311441748167)) (node (lf 958549) (lf 891817184522125372) (lf 958549) (lf 958549))) (node (node (lf 12416458905) (lf 119854821228590) (lf 12416458905) (lf 12416458905)) (node (lf 11584834533905444192282) (lf 1044959918455324698) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510321749) (lf 7010456384819777716246) (lf 6510321749) (lf 6510321749)) (lf 3293449)) (node (node (lf 794657) (lf 1008906380142968886) (lf 794657) (lf 794657)) (node (lf 56630687899719) (lf 1022431477910601798) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876195) (lf 8117288053041151606810) (lf 1876195) (lf 1876195)) (lf 3375437))) (node (node (node (lf 1384583) (lf 100064618741814) (lf 1384583) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 9371927891819419615318) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 999913480043151502) (lf 6493929531958414721038) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 893029) (lf 999890383050080294) (lf 893029) (lf 893029))) (node (node (lf 10134659219) (lf 1144008871808188460) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1022425976594284558) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 693635710502256660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 1044957166320730172) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214813717) (lf 918833288083767348) (lf 2214813717) (lf 2214813717)) (node (lf 499757) (lf 1022421580024102948) (lf 499757) (lf 499757)) (node (lf 6510338135) (lf 8560009908611962896406) (lf 6510338135) (lf 6510338135)) (lf 3522847)) (node (node (lf 55528894341157) (lf 963872582355566650) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 7010402336126691033100) (lf 7047028807) (lf 7047028807)) (node (lf 134706081079461) (lf 891797393312808986) (lf 134706081079461) (lf 134706081079461)) (lf 3178841))) (node (node (node (lf 10403029131) (lf 981896878013235276) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 1035947769116541018) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085556881) (lf 8117261024846317568014) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718439) (lf 990888681219260464) (lf 17114718439) (lf 17114718439))) (node (node (lf 810731505810817156) (lf 1008900882584829996) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505322663) (lf 1022425976996937748) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866687688) (lf 7010510426915794632724) (lf 123159866687688) (lf 123159866687688)) (lf 2056379)) (node (node (lf 4093812749) (lf 1026919679140855860) (lf 4093812749) (lf 4093812749)) (node (lf 139650796044470) (lf 1044959919260631078) (lf 139650796044470) (lf 139650796044470)) (node (lf 17114587351) (lf 828744798835245078) (lf 17114587351) (lf 17114587351)) (lf 3211569)) (node (node (lf 1368103) (lf 963882476215369804) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 7674521151578461880332) (lf 15638143177) (lf 15638143177)) (node (lf 135805189808295) (lf 8560280126788628873242) (lf 135805189808295) (lf 135805189808295)) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 1144026463994773580) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939107644646129676) (lf 8117360102938608271372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1049465172316979368) (lf 8117504229121800667168) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918828891648401540) (lf 119855693824090) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3691405331) (lf 139646433427568) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726246480931749908) (lf 8560081961807954444302) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023603) (lf 1044936275599523896) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 102262634922030) (lf 3825410069) (lf 3825410069)) (node (lf 12416639129) (lf 1044959918186889238) (lf 12416639129) (lf 12416639129)) (node (lf 9224362949183415074970) (lf 8117423157731438084116) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 991329)) (node (node (lf 6375563287) (lf 1035927976699134006) (lf 6375563287) (lf 6375563287)) (node (lf 97926090784102505085681668) (lf 120952923586620) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890961617) (lf 8117540252421261557782) (lf 123709890961617) (lf 123709890961617)) (lf 3350935))) (node (node (node (lf 1237127) (lf 100064484048942) (lf 1237127) (lf 1237127)) (node (lf 3154468899) (lf 1035953265466703956) (lf 3154468899) (lf 3154468899)) (node (lf 8707800064226900869260) (lf 8191327223218675843084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 7674638259462424887334) (lf 1958115) (lf 1958115))) (node (node (lf 9731956877) (lf 8926462064) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 1022439170599796748) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881943) (lf 8560280120191559106574) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852433461) (lf 999903577189630012) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 126451354222638) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 1022418281220735008) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241820749) (lf 8559982887014198624278) (lf 6241820749) (lf 6241820749)) (lf 3178773)) (node (node (lf 123156108083344) (lf 1026920778652483638) (lf 123156108083344) (lf 123156108083344)) (node (lf 12027736550504451858438) (lf 1044959921408114758) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1876069) (lf 747682204565684250) (lf 1876069) (lf 1876069)) (lf 3178833))) (node (node (node (lf 1384581) (lf 100064618807350) (lf 1384581) (lf 1384581)) (node (lf 97318390243469) (lf 1008923972329013334) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770662473870) (lf 7305586271203111387150) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 892973) (lf 8560262118987189125158) (lf 892973) (lf 892973))) (node (node (lf 10403111059) (lf 810742498443296812) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 1022439170734014478) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 6493974571253223391252) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 8191327250706466537534) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111373) (lf 98964100251700) (lf 1812111373) (lf 1812111373)) (node (lf 69823216705591) (lf 1022438072698765348) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523604059) (lf 6789149499130388987926) (lf 8523604059) (lf 8523604059)) (lf 3260709)) (node (node (lf 88255274414894044227608580) (lf 981886980865081402) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973352521) (lf 5903624713299868942348) (lf 5973352521) (lf 5973352521)) (node (lf 9003056068993060733092) (lf 999883785980313626) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342681))) (node (node (node (lf 11476787339) (lf 123154362794068) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 8486529217773582450784) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 6493974567954688507918) (lf 6107603027) (lf 6107603027)) (node (lf 7584161841) (lf 8117450194722365145136) (lf 7584161841) (lf 7584161841))) (node (node (lf 3691192343) (lf 9371981911925203976236) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 1022439171136667668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905540248) (lf 8117360107336654782484) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1711431637323710524)) (node (node (lf 10478164998020239933460) (lf 9371981916323250487348) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 12416589985) (lf 1022425978875985968) (lf 12416589985) (lf 12416589985)) (node (lf 6510338137) (lf 8560117995003019984918) (lf 6510338137) (lf 6510338137)) (lf 3424565)) (node (node (lf 88859811084653856798556166) (lf 1035940071327039564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107521091) (lf 693631312455745548) (lf 6107521091) (lf 6107521091)) (node (lf 9076843046387410583718) (lf 792721499374354464) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408231))))) (node (node (node (node (node (lf 548899) (lf 3539307) (lf 548899) (lf 548899)) (node (lf 1035920284480454790) (lf 8486466156383682871372) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 6493974566855176880140) (lf 13758980235) (lf 13758980235)) (node (lf 57731273498665) (lf 7969822190140798730272) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1155085) (lf 139646903238740) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 9371981940512506298464) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134467) (lf 7969714093854136991758) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 8191291214212866113584) (lf 974931) (lf 974931))) (node (node (lf 118209782145171) (lf 98961684070446) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 1022408384944848918) (lf 1515577) (lf 1515577)) (node (lf 12765570287955625000986) (lf 7674674278363839266836) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 140203773386943)) (node (node (lf 2214813711) (lf 837769593765707830) (lf 2214813711) (lf 2214813711)) (node (lf 12349472928) (lf 1044959919931719728) (lf 12349472928) (lf 12349472928)) (node (lf 6510321697) (lf 972859988790181910) (lf 6510321697) (lf 6510321697)) (lf 3522871))) (node (node (node (lf 303109) (lf 3506557) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 117655261069396) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849485) (lf 8560117989505461846028) (lf 121509793849485) (lf 121509793849485)) (node (lf 892971) (lf 8191345248612301635616) (lf 892971) (lf 892971))) (node (node (lf 1187857) (lf 1144037459715145824) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 1022405085738827788) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 936826793187835918) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 8560226100085774745656) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 1144026463994478638) (lf 10268893333) (lf 10268893333)) (node (lf 34638710399027) (lf 1022418280818081818) (lf 34638710399027) (lf 34638710399027)) (node (lf 51133398294605) (lf 8560262109091584475156) (lf 51133398294605) (lf 51133398294605)) (lf 3514795)) (node (node (lf 6375530511) (lf 9371909859828724056118) (lf 6375530511) (lf 6375530511)) (node (lf 125907840344261) (lf 1022435875420307518) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714764448) (lf 8560289131788860375062) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3342661))) (node (node (node (lf 598033) (lf 8926461998) (lf 598033) (lf 598033)) (node (lf 12550758563) (lf 1144040757645852756) (lf 12550758563) (lf 12550758563)) (node (lf 14966988999) (lf 666610814203101198) (lf 14966988999) (lf 14966988999)) (node (lf 1859755) (lf 8117396146029278461990) (lf 1859755) (lf 1859755))) (node (node (lf 11879456909) (lf 139646433361927) (lf 11879456909) (lf 11879456909)) (node (lf 134702322458773) (lf 1022405085873045518) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 675621311992741908) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 999907975236206652) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868947) (lf 819754096281436212) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094124085) (lf 1022435873407041568) (lf 4094124085) (lf 4094124085)) (node (lf 15034196186) (lf 7010483406417541988374) (lf 15034196186) (lf 15034196186)) (lf 3211543)) (node (node (lf 12013838499) (lf 1144014369366933558) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 1022438076188426328) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 8117360110635189665818) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391829))) (node (node (node (lf 1384601) (lf 1008908580038639674) (lf 1384601) (lf 1384601)) (node (lf 1062946280693907620) (lf 117655798153302) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396716473473078755344) (lf 8559964868217642598414) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1957999) (lf 7969822198936891752496) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 9371783753541599313964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 1022407285298987028) (lf 101717107957911) (lf 101717107957911)) (node (lf 103971162662587912732344344) (lf 8117288049742616723476) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121032793) (lf 8560280156475442823248) (lf 8121032793) (lf 8121032793))) (node (node (lf 6241624091) (lf 981883682330198068) (lf 6241624091) (lf 6241624091)) (node (lf 69823216672815) (lf 1022421580158320678) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862875) (lf 8560036930209727168534) (lf 140202833862875) (lf 140202833862875)) (lf 3309863)) (node (node (lf 99517413531813) (lf 9371954898024021098554) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270279) (lf 7231790286609372577804) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 8560145018799807512602) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 8265123241897275113548) (lf 1384489) (lf 1384489)) (node (lf 14698504387) (lf 7969714092754625363980) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642341) (lf 990879885126238240) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5167751181) (lf 1026938371845161046) (lf 5167751181) (lf 5167751181)) (node (lf 11879686289) (lf 9371981942711529554020) (lf 11879686289) (lf 11879686289)) (node (lf 981902380672499858) (lf 6789149494732342476814) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023669) (lf 8560280138883256778800) (lf 2023669) (lf 2023669))) (node (node (lf 963870385950048390) (lf 837769590141796398) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11511025036863824265240) (lf 1022424877619511318) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610379350171) (lf 855765297222090772) (lf 122610379350171) (lf 122610379350171)) (lf 1148555359906676926)) (node (node (lf 4228128791) (lf 7896125297933001785398) (lf 4228128791) (lf 4228128791)) (node (lf 13624713411) (lf 1022435875017654328) (lf 13624713411) (lf 13624713411)) (node (lf 6510223393) (lf 7674701301061115166742) (lf 6510223393) (lf 6510223393)) (lf 3326265))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 119854284357716) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301325) (lf 990868890009960460) (lf 121510062301325) (lf 121510062301325)) (node (lf 811051) (lf 7010591500505180471332) (lf 811051) (lf 811051))) (node (node (lf 5435957263) (lf 125353252028516) (lf 5435957263) (lf 5435957263)) (node (lf 12550824083) (lf 1022418279878557708) (lf 12550824083) (lf 12550824083)) (node (lf 103367511405016791359471638) (lf 1044913185855340558) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 991349) (lf 8560280143281303289912) (lf 991349) (lf 991349))) (node (node (lf 10805780629) (lf 117655261069358) (lf 10805780629) (lf 10805780629)) (node (lf 11584834534455804051482) (lf 1022435873004388378) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241869901) (lf 6493947550754970746902) (lf 6241869901) (lf 6241869901)) (lf 3211529)) (node (node (lf 10551960982613441822734) (lf 9371927874227233570870) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1026932878448541828) (lf 1022438074846249028) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 827491) (lf 7010483408616565243930) (lf 827491) (lf 827491)) (lf 3260743))) (node (node (node (lf 79791760605869320014184452) (lf 98964972961844) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 8265123247394833252438) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966907023) (lf 8191020979543525720078) (lf 14966907023) (lf 14966907023)) (node (lf 9224444023323630321834) (lf 891803990382575654) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14027202705) (lf 139646433427463) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 1022418280012775438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 8191029990041315360788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800631) (lf 1044953867785797692) (lf 8523800631) (lf 8523800631))) (node (node (lf 119859250946194) (lf 9371783757939645825076) (lf 119859250946194) (lf 119859250946194)) (node (lf 4094074925) (lf 1022408385884373028) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 7969714098252183502870) (lf 1826911) (lf 1826911)) (lf 3375389)) (node (node (lf 1351717) (lf 9371864826031473524794) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 1044959922884509788) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644037) (lf 8117396139432208695322) (lf 134705812644037) (lf 134705812644037)) (lf 3408215))) (node (node (node (lf 1006739467) (lf 102263642062906) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 1008926171352268890) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206729) (lf 693632411967373326) (lf 15101206729) (lf 15101206729)) (node (lf 8523735143) (lf 891809487940714544) (lf 8523735143) (lf 8523735143))) (node (node (lf 83418980840614172431630340) (lf 8265105209906579554348) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 124804502355988) (lf 135802102669479) (lf 135802102669479)) (node (lf 103972048137830297449857048) (lf 7010501419716539875348) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 113643491687329514818043960)) (node (node (lf 4093911053) (lf 9371954894725486215220) (lf 4093911053) (lf 4093911053)) (node (lf 17114325179) (lf 1022435873809694758) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 8117360108436166410262) (lf 14967070935) (lf 14967070935)) (lf 3440943)) (node (node (lf 8412490009117514285188) (lf 102262635364410) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012101) (lf 5903633720499123699724) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288167) (lf 8117540254620284813338) (lf 135805324288167) (lf 135805324288167)) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 1035940071998275660) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 747674507984289804) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 8191210140623480274976) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918813498284261508) (lf 117655797940229) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 126451891175526) (lf 3959857203) (lf 3959857203)) (node (lf 51132995510293) (lf 7010555459613533536270) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007219) (lf 972878680487854136) (lf 2007219) (lf 2007219))) (node (node (lf 3825410071) (lf 100063611633710) (lf 3825410071) (lf 3825410071)) (node (lf 12416639157) (lf 1022438071759241238) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 990873288056471572) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1040481)) (node (node (lf 6375858209) (lf 963870381587464246) (lf 6375858209) (lf 6375858209)) (node (lf 8338874188302428700867) (lf 124807723647036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 8117459187627968741398) (lf 123710025179345) (lf 123710025179345)) (lf 3473723))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 123152819290196) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629901) (lf 8191210129628363997196) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941731) (lf 990882084149493796) (lf 1941731) (lf 1941731))) (node (node (lf 3288604689) (lf 126452897874022) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 1022431474018287628) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 8560226076996030562318) (lf 119311441748119) (lf 119311441748119)) (node (lf 958517) (lf 936853181466918972) (lf 958517) (lf 958517))) (node (node (lf 14563942553) (lf 123152819290158) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276699) (lf 1022407286104293408) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321741) (lf 7674539171474529533974) (lf 6510321741) (lf 6510321741)) (lf 3326217)) (node (node (lf 6509830161) (lf 9371954895824997842998) (lf 6509830161) (lf 6509830161)) (node (lf 12027664485213765386246) (lf 1022435875957178438) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892579) (lf 8191075029336124031002) (lf 1892579) (lf 1892579)) (lf 3440973))) (node (node (node (lf 1646727) (lf 100063611633669) (lf 1646727) (lf 1646727)) (node (lf 97318390292645) (lf 8412724221582542372950) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071971074081079438) (lf 6789077437138304417806) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7315693645) (lf 8117423167627042734118) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094675) (lf 6862999537914772619308) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 1022431474152505358) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 7010456383720266088468) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 8191237178713918963774) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214813709) (lf 9371864822732938641460) (lf 2214813709) (lf 2214813709)) (node (lf 1564735) (lf 1022424878559035428) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 738672806287671318) (lf 8523620447) (lf 8523620447)) (lf 3178789)) (node (node (lf 88253503491431971867082756) (lf 963872582892437562) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 7674485122781442850828) (lf 5436416069) (lf 5436416069)) (node (lf 134705543946405) (lf 936833390257602586) (lf 134705543946405) (lf 134705543946405)) (lf 3211609))) (node (node (node (lf 11476770955) (lf 1144026464598868044) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 119854821408858) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1008921229187940496) (lf 8191048001141289992206) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1958119) (lf 999895880608219184) (lf 1958119) (lf 1958119))) (node (node (lf 98966046916740) (lf 9371954890327439704108) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802505322647) (lf 1022431474555158548) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008925627905540248) (lf 8560036929110215540756) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 958557)) (node (node (lf 6241296397) (lf 9371972909123995729972) (lf 6241296397) (lf 6241296397)) (node (lf 12819308721) (lf 124806381404208) (lf 12819308721) (lf 12819308721)) (node (lf 1144037465621479638) (lf 7969822184643240591382) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3244337)) (node (node (lf 30239724216359) (lf 981896874993287244) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443769540) (lf 8117243009348296425484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266394310) (lf 8560289133987883630618) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457381)))) (node (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 1144026463994839116) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939109294114897932) (lf 8560081960708442816524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108541313192) (lf 8191291205416773091360) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1171471) (lf 1035951068658057312) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 1022395190134030348) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400518164) (lf 828740400788733966) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056419) (lf 8117423177522647384120) (lf 2056419) (lf 2056419))) (node (node (lf 5972893717) (lf 1144016568389681198) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 1022405086678351898) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956382669815962) (lf 8191210134026410508308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 925793)) (node (node (lf 4228079631) (lf 100063075008566) (lf 4228079631) (lf 4228079631)) (node (lf 97926681079912863791333380) (lf 124809334456380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961569) (lf 8191327228716233981974) (lf 123709890961569) (lf 123709890961569)) (lf 3547567))) (node (node (node (lf 1368199) (lf 102263507337262) (lf 1368199) (lf 1368199)) (node (lf 3959808043) (lf 125351842578516) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 8191345237617185357836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 8560081975002093977638) (lf 2056431) (lf 2056431))) (node (node (lf 10805715087) (lf 8053981191) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 1044959917515800588) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 8560289127390813863950) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 1044939574134423612) (lf 16443547829) (lf 16443547829))) (node (node (lf 483355) (lf 8053981230) (lf 483355) (lf 483355)) (node (lf 1126004372998013082) (lf 124805307662368) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241820749) (lf 6125039690877872898070) (lf 6241820749) (lf 6241820749)) (lf 3195157)) (node (node (lf 1335331) (lf 1035927977370370102) (lf 1335331) (lf 1335331)) (node (lf 118210990497987) (lf 1022435876628267088) (lf 118210990497987) (lf 118210990497987)) (node (lf 59930430971973) (lf 8560036932408750424090) (lf 59930430971973) (lf 59930430971973)) (lf 3244369))) (node (node (node (lf 1646725) (lf 1144014369836744758) (lf 1646725) (lf 1646725)) (node (lf 130304007577765) (lf 8486529212276024311894) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 7674521152677973508110) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 8191345251910836518950) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 9371756731943835041836) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 1044959917650018318) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 6789122476433113088020) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 8560280149878373056580) (lf 16577781943) (lf 16577781943))) (node (node (lf 4093861909) (lf 1144013269855010868) (lf 4093861909) (lf 4093861909)) (node (lf 4228341807) (lf 1044959919126413348) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 747680005542428694) (lf 8523604055) (lf 8523604055)) (lf 3309861)) (node (node (lf 95119098552483) (lf 981886981401952314) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047094345) (lf 6493920523659648335884) (lf 7047094345) (lf 7047094345)) (node (lf 9003074083391570215076) (lf 1044919782925107226) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359067))) (node (node (node (lf 13624270987) (lf 126452763508820) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 1026943867859796064) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704933443) (lf 6789122473134578204686) (lf 5704933443) (lf 5704933443)) (node (lf 7583965233) (lf 8560172052492199690288) (lf 7583965233) (lf 7583965233))) (node (node (lf 5838921751) (lf 94566053969964) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 1044959918052671508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866572952) (lf 8560081965106489327636) (lf 123159866572952) (lf 123159866572952)) (lf 2089087)) (node (node (lf 10478164998020239933452) (lf 98964100481076) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 12752191664) (lf 1022431476434206768) (lf 12752191664) (lf 12752191664)) (node (lf 53332555800657) (lf 855766396733718550) (lf 53332555800657) (lf 53332555800657)) (lf 3522869)) (node (node (lf 88859811120682653817520134) (lf 112157702914124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107521035) (lf 7010456379322219577356) (lf 6107521035) (lf 6107521035)) (node (lf 9076870067985174806694) (lf 7674638256163890004000) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424615))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 963882477960216652) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 6789122472035066576908) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 8117396142730743578656) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5167489035) (lf 139647037456468) (lf 5167489035) (lf 5167489035)) (node (lf 11216124826914795094032) (lf 123153356292192) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134419) (lf 8117288046444081840142) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 8560226095687728234544) (lf 974899) (lf 974899))) (node (node (lf 819738705199775878) (lf 98963563118638) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772813353) (lf 1022413882503069718) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765570287955624935450) (lf 7969822183543728963604) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 1148555360443678942)) (node (node (lf 4228128795) (lf 837769594302578742) (lf 4228128795) (lf 4228128795)) (node (lf 1597507) (lf 124806918275128) (lf 1597507) (lf 1597507)) (node (lf 6510288977) (lf 990874387568099350) (lf 6510288977) (lf 6510288977)) (lf 3227961))) (node (node (node (lf 565253) (lf 3539325) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 117655797940308) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301381) (lf 855760899175579660) (lf 121510062301381) (lf 121510062301381)) (node (lf 909387) (lf 8560289137286418513952) (lf 909387) (lf 909387))) (node (node (lf 1140973581) (lf 1035953267547095140) (lf 1140973581) (lf 1140973581)) (node (lf 12282388643) (lf 1022407284762116108) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 972855590743670798) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 8117540271112959230008) (lf 1728691) (lf 1728691))) (node (node (lf 10805780631) (lf 7516880942) (lf 10805780631) (lf 10805780631)) (node (lf 34638710399019) (lf 124804905009178) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241869909) (lf 8191345242015231868948) (lf 6241869909) (lf 6241869909)) (lf 3547567)) (node (node (lf 6375858199) (lf 8265123229802647207990) (lf 6375858199) (lf 6375858199)) (node (lf 918844288368394372) (lf 1022425980218163268) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714698912) (lf 6493974574551758274586) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162439))) (node (node (node (lf 335897) (lf 9060679726) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 8053981268) (lf 12550758539) (lf 12550758539)) (node (lf 16040730823) (lf 7010429358823966933006) (lf 16040730823) (lf 16040730823)) (node (lf 2056395) (lf 8191183122324250886182) (lf 2056395) (lf 2056395))) (node (node (lf 14026940557) (lf 139647037456496) (lf 14026940557) (lf 14026940557)) (node (lf 828761849185206420) (lf 1022407284896333838) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804653068439) (lf 7010438369321756573716) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147447) (lf 1044949469739221052) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073868939) (lf 8043618184630142189620) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124077) (lf 1022438072430329888) (lf 4094124077) (lf 4094124077)) (node (lf 123160135155916) (lf 7231844335302459260950) (lf 123160135155916) (lf 123160135155916)) (lf 3277079)) (node (node (lf 11476983971) (lf 918836584202731578) (lf 11476983971) (lf 11476983971)) (node (lf 15503909063) (lf 1022439175700070488) (lf 15503909063) (lf 15503909063)) (node (lf 134706081112293) (lf 8191147086930162090010) (lf 134706081112293) (lf 134706081112293)) (lf 3424597))) (node (node (node (lf 1646745) (lf 102263507779642) (lf 1646745) (lf 1646745)) (node (lf 1062946280693907596) (lf 1144031961552912470) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716473473078722576) (lf 5903651735997144842254) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584211047) (lf 8560118009296671146032) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 9371864818334892130348) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 1022408384810631188) (lf 105015777091751) (lf 105015777091751)) (node (lf 103972048137830297584173080) (lf 8191075026037589147668) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 8121032761) (lf 8560289163674697580624) (lf 8121032761) (lf 8121032761))) (node (node (lf 2214764557) (lf 981883682867068980) (lf 2214764557) (lf 2214764557)) (node (lf 8523341879) (lf 1022424878693253158) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 792716001816215574) (lf 15101321431) (lf 15101321431)) (lf 3457325)) (node (node (lf 125905692598437) (lf 1026922977138868282) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012103) (lf 8117234002149041668108) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563297027211302) (lf 8117459189826991996954) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539291)))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 981896876469731404) (lf 2751782949) (lf 2751782949)) (node (lf 14698504331) (lf 8117288045344570212364) (lf 14698504331) (lf 14698504331)) (node (lf 62129454227529) (lf 999887084515196960) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000834017446539126980612) (lf 1035945571099918422) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318323159184) (lf 125352379547748) (lf 97318323159184) (lf 97318323159184)) (node (lf 51133264076869) (lf 747675607495917582) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056437) (lf 8560289146082511536176) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 963870381587218478) (lf 1253401) (lf 1253401)) (node (lf 11511308765289750364184) (lf 1022425977131155478) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 121510733439131) (lf 882786895388966932) (lf 121510733439131) (lf 121510733439131)) (lf 9408965512754617893054)) (node (node (lf 6375612439) (lf 8265060179407863906358) (lf 6375612439) (lf 6375612439)) (node (lf 14161584323) (lf 1022438074040942648) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212121) (lf 8117423158830949711894) (lf 123710025212121) (lf 123710025212121)) (lf 3359035))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 119854821228628) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 999876089398919180) (lf 130306155323533) (lf 130306155323533)) (node (lf 614443) (lf 7674674287159932289060) (lf 614443) (lf 614443))) (node (node (lf 2214731789) (lf 126452763590758) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 124803965485068) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 7674701296663068655630) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131093) (lf 8560289150480558047288) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416393365) (lf 117655797940270) (lf 12416393365) (lf 12416393365)) (node (lf 11584834534455803985946) (lf 1022438072027676698) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 761947) (lf 6789095455934860443670) (lf 761947) (lf 761947)) (lf 3227913)) (node (node (lf 1318945) (lf 8486511180285328752694) (lf 1318945) (lf 1318945)) (node (lf 1026932878649892996) (lf 1022439174357893188) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 843875) (lf 7674566195271317061658) (lf 843875) (lf 843875)) (lf 3293511))) (node (node (node (lf 1187975) (lf 837769595174993974) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 981902374027870294) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040648847) (lf 5682272792713718054926) (lf 16040648847) (lf 16040648847)) (node (lf 7584194661) (lf 936839987327369254) (lf 7584194661) (lf 7584194661))) (node (node (lf 1204243) (lf 139647037456504) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 124804099702798) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 5903651739295679725588) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 999920069864292412) (lf 7986798679) (lf 7986798679))) (node (node (lf 119859250946186) (lf 7896125296833490157620) (lf 119859250946186) (lf 119859250946186)) (node (lf 4094074925) (lf 1022418281489170468) (lf 4094074925) (lf 4094074925)) (node (lf 53332690034775) (lf 8117288050842128351254) (lf 53332690034775) (lf 53332690034775)) (lf 3490077)) (node (node (lf 55528894275619) (lf 102262098264122) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436416071) (lf 5903597691702104670220) (lf 5436416071) (lf 5436416071)) (node (lf 134705812644005) (lf 855768595756974106) (lf 134705812644005) (lf 134705812644005)) (lf 3424599))) (node (node (node (lf 1812062219) (lf 1144016568860000314) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 9371954915616207143002) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206673) (lf 7010456380421731205134) (lf 15101206673) (lf 15101206673)) (node (lf 7449927727) (lf 936845484885508144) (lf 7449927727) (lf 7449927727))) (node (node (lf 810731505810817156) (lf 8265123224305089069100) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669463) (lf 1022421578950361108) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509769) (lf 7674584206371291693076) (lf 123709622509769) (lf 123709622509769)) (lf 2089211)) (node (node (lf 6241394701) (lf 8486529193584326639668) (lf 6241394701) (lf 6241394701)) (node (lf 17114325175) (lf 1022438072832983078) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612375) (lf 8191147084731138834454) (lf 140202699612375) (lf 140202699612375)) (lf 3457327)) (node (node (lf 8412526037914533249156) (lf 1144016568390123578) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564335817) (lf 675616913946230796) (lf 14564335817) (lf 14564335817)) (node (lf 128108608413863) (lf 8191327230915257237530) (lf 128108608413863) (lf 128108608413863)) (lf 3375461)))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 9371981929517390020684) (lf 3288670245) (lf 3288670245)) (node (lf 51132458639373) (lf 792710504258076684) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108541542568) (lf 8191246169420499304480) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7527046280383705464964) (lf 117656804851798) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 1144040757645934694) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 7674638246268285353998) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023651) (lf 990893079265771576) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 1144014369366392878) (lf 5972893719) (lf 5972893719)) (node (lf 101717107974297) (lf 1130524462816133142) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956933029675162) (lf 999880487445430292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8523817073)) (node (node (lf 1812127759) (lf 981884780365381686) (lf 1812127759) (lf 1812127759)) (node (lf 1613893) (lf 118753900298300) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 8117504223624242528278) (lf 123710025179297) (lf 123710025179297)) (lf 3506491))) (node (node (node (lf 581639) (lf 963864887317676076) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 123153356161108) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 8117504218126684389388) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 1044925280483246116) (lf 1941707) (lf 1941707))) (node (node (lf 5436088337) (lf 1144040758250029158) (lf 5436088337) (lf 5436088337)) (node (lf 33538661720085) (lf 1022435872064864268) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881991) (lf 8191327224318187470862) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564565) (lf 972881979022753852) (lf 7852564565) (lf 7852564565))) (node (node (lf 14564139161) (lf 123153356161070) (lf 14564139161) (lf 14564139161)) (node (lf 105015911211163) (lf 1022408385615937568) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 8117261029244364079126) (lf 6510321741) (lf 6510321741)) (lf 3244301)) (node (node (lf 15100813465) (lf 8486529194683838267446) (lf 15100813465) (lf 15100813465)) (node (lf 12027736542807803314182) (lf 1022438074980466758) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859779) (lf 8560009910810986151962) (lf 1859779) (lf 1859779)) (lf 3457357))) (node (node (node (lf 1187973) (lf 100064484589622) (lf 1187973) (lf 1187973)) (node (lf 97318390292621) (lf 8486511197877514797142) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978771065159822) (lf 675618013457858574) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7315693613) (lf 8560145025396877279270) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013707411) (lf 7896017206044386557996) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 1022435872199081998) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348821) (lf 8117261028144852451348) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783959) (lf 8560226103384309628990) (lf 17114783959) (lf 17114783959))) (node (node (lf 4093911067) (lf 1026919677798547508) (lf 4093911067) (lf 4093911067)) (node (lf 34638576148527) (lf 1022425978070679588) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451415) (lf 8117306065240637866006) (lf 69825364451415) (lf 69825364451415)) (lf 3195173)) (node (node (lf 88255274378863047984037892) (lf 9371909862027747311674) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 8117206980551277395980) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229124) (lf 972862187813437466) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277145))) (node (node (node (lf 13624254603) (lf 117656804573268) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 1144034160576168026) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 8559982882616152113166) (lf 1728595) (lf 1728595)) (node (lf 2089199) (lf 1044931877553012784) (lf 2089199) (lf 2089199))) (node (node (lf 98966248267908) (lf 1026915280557473836) (lf 98966248267908) (lf 98966248267908)) (node (lf 135801968320663) (lf 1022435872601735188) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687640) (lf 792714902304587796) (lf 123159866687640) (lf 123159866687640)) (lf 958525)) (node (node (lf 6241624085) (lf 1035926877858742324) (lf 6241624085) (lf 6241624085)) (node (lf 12819308705) (lf 138000520937520) (lf 12819308705) (lf 12819308705)) (node (lf 1843297) (lf 8117396137233185439766) (lf 1843297) (lf 1843297)) (lf 3309873)) (node (node (lf 56628540203047) (lf 1008918473160163404) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 5903651734897633214476) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 6789149504627947126816) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506533)))) (node (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 981902372551442516) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082885) (lf 828739301277106188) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108407095464) (lf 8560226086891635212320) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 3154255887) (lf 123154228707424) (lf 3154255887) (lf 3154255887)) (node (lf 12550840499) (lf 1022398488668962828) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 7010591488410552565774) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 7969876246530466807864) (lf 2056403) (lf 2056403))) (node (node (lf 3825475609) (lf 112155823800366) (lf 3825475609) (lf 3825475609)) (node (lf 12416622745) (lf 1022407285701640218) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 8117504222524730900500) (lf 1810525) (lf 1810525)) (lf 3162371)) (node (node (lf 6375563279) (lf 1144014369366638646) (lf 6375563279) (lf 6375563279)) (node (lf 97926681115941660810297348) (lf 127558583386172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890896033) (lf 8560262110191096102934) (lf 123709890896033) (lf 123709890896033)) (lf 3178821))) (node (node (node (lf 1630343) (lf 8926167086) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 125352379449428) (lf 11611234467) (lf 11611234467)) (node (lf 8707854107422429315212) (lf 5534689832924518449166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 828753594928267302) (lf 1958091) (lf 1958091))) (node (node (lf 11879456911) (lf 9060679792) (lf 11879456911) (lf 11879456911)) (node (lf 101716973625493) (lf 1022398488803180558) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 5903633724897170210836) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443539636) (lf 972885277557686332) (lf 16443539636) (lf 16443539636))) (node (node (lf 745499) (lf 139646433361966) (lf 745499) (lf 745499)) (node (lf 1126002723126591642) (lf 1022424878290599968) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761941) (lf 6493974572352735019030) (lf 761941) (lf 761941)) (lf 3277077)) (node (node (lf 2617548835) (lf 1035927977907241014) (lf 2617548835) (lf 2617548835)) (node (lf 14430052551) (lf 1022438075651555408) (lf 14430052551) (lf 14430052551)) (node (lf 57731139018789) (lf 792718200839471130) (lf 57731139018789) (lf 57731139018789)) (lf 3293521))) (node (node (node (lf 1253521) (lf 1144014369970962486) (lf 1253521) (lf 1253521)) (node (lf 130304007577741) (lf 1026938370838528086) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716473473078755400) (lf 7969669057857863204878) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 15906676941) (lf 8560280133385698639910) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 819749697698054188) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1022399588717477908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 720657308266528788) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 8560226107782356140102) (lf 16577650871) (lf 16577650871))) (node (node (lf 6241345557) (lf 963869283820683316) (lf 6241345557) (lf 6241345557)) (node (lf 69823216705583) (lf 1022413883576811558) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357932669026390) (lf 7674593214670058078230) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3326245)) (node (node (lf 125905424130211) (lf 9371927876426256826426) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047159881) (lf 6789068428839538032652) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 7674701303260138422298) (lf 1892455) (lf 1892455)) (lf 3391835))) (node (node (node (lf 11476885643) (lf 126452897726548) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688745) (lf 1026943868396666976) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933395) (lf 720654009731645454) (lf 5704933395) (lf 5704933395)) (node (lf 974965) (lf 7674737344151785357360) (lf 974965) (lf 974965))) (node (node (lf 84023517546404981246148614) (lf 1144008871808729132) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 1022401787874983958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 828743699323617300) (lf 1794139) (lf 1794139)) (lf 8523800639)) (node (node (lf 10478164998019837231116) (lf 1144013269855240244) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 12752191648) (lf 1022435874480783408) (lf 12752191648) (lf 12752191648)) (node (lf 6510321753) (lf 882787994900594710) (lf 6510321753) (lf 6510321753)) (lf 3408183)) (node (node (lf 88859811120685952419553286) (lf 112158239785036) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679563) (lf 7969687071156861091852) (lf 1679563) (lf 1679563)) (node (lf 1908841) (lf 8191147090228696973344) (lf 1908841) (lf 1908841)) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p27029 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x398c2f08f5b1cfe027c1e48c97002e028a140c85910aa043c7338e871c7a1c74109831113661e240db88071c021cc405b804d1cfa0f6c0958e8a84ff3964140827f04de19ec33e8ea5196a3d6c05183b3002e0f2476f4ed780be40342798127021a004c0518ed71f8e19e46fe8c97030a370a7e3cdc91c02061464d4ed79c3e19ec33e8cb5030a37aa740c7190412042c03580a5201a24544df885510b23b5c73e86090c1619e473190131ad539f68068e671d0e38f46b88213022a3d6c1e783d51d023f1c73e4ed78216403472c826d0cf63b5a809c1151eb53b5e085871d0e2619f44d989c51b323b5c0dc836d1c3e060c0c78deb20263b9a806d015201a19e471d8e6305b235aa80ace590cf619f475282d91b3101ee051807b00fa1932809c56502994046286814c9cb739243748e5a9cb319ec72c500f9cce1ba4745500d9c7a399c16c8d70a01713ec804c1b90709396633e8e589ab303f40fb8d58a00f07dc6b2439188b2115c1c883c887270f242db83930d5140163228247048a1aa4801c485090e007a041c6450c86020c7bf50019c72398416c8d669fff195c0e982509ffb19bc36487029ff7054c0b38c009ff33fe40b5816f17d13fe6693816718793fde6d98d4f032e321a7fac00f0022052a7b7c5af0bcb19bc36881f70bc91e067b782748be307dc7254443888617c216fc0fd102a1e0416f476790121d9a7f9c15b16393be611e8ef89fe309ec13a4fef8902155c2824fed9fd630240ad8daa9fd7054c0b38bfa9fd312cc3544fe7847a0d5c1954fe58b4206ea7f1c76f0f293c7678e868a9ee319bc36881f71ee209da3b4c82b0ed13f861078b7299eb0ad467a47f590121fd2397c8110e5e01323acc4670eb201327e6c04d1f9a07527efc7f3102a20827eec12900d51d0e40b87428e7b206439e4fdb8a423f6a506ca2b0a7628327edc52b0a4e27da7e7cfcf00d53f663c387749faf20543c0480d902a20343454fd58ffe1e527e9c135019201aa7e8c0cb00d53f3e09a83849f9b1d5c3964fcb8f221dfa7abc04d1eae1f5a3acc72f10221ef239cc73910221d627e4c0c100d53f1e1c583c89f8b04dc035414f8de21bcc0a6c14f002605327d9c6f10a32145c31f8fb29f870ab415584049f830a5c0a18f050a0a3efe3cc879d0fcd3ef637786d50ce61c227d6c6d31f591f3e40a87ce9f333e643844fbb819a01aa792c1410a5a3c927dcc79d0f313ede3c187ff90121ffa7dacf1710353ece34c870e9f633dfc3264faf8c861a8c28d4fad81fa0b827d5c6f3054a0dac1a04fa987fe10da777c3ed00d53bb63798eed067e3bbc15582ad1f0d3e9e7ab804c9ddb1bcc3258245048e3bb23c3c8110f0d3e96117861c9f471f643c5c7eb0f153e8623d85271f3f04fc2824f9d890212aa7cdc5ef0c353e6634d83389007200c3184f838de61a9c15582ad1f06147240ec6b312b51c8e391881c8fbb20ac3ee4f138de6051c2078f131f2f1bcc1238147067d3e56031806703753d664b5871d12f913de0268f59062513ce06d810c89a313cc03384f68997134434c84ca9f2707dc72a4f918816101c00f45e78b5e179a7c7c3ff1ef93e3636b87069f1708a411185d88fcb16d42dc82048e4b1c943f24f89903e1f7a7c3c40f1f053e1604081451f07103400f4405880a100400f4f159e2a1f7a7c0c01b02953dfe2db85b9003d1ede40487b69efb198c79f4f7b88f614942814f7983920a941054f77813a11527bac5b30cc23cfa7b9c36912111dc64c0871312f91c9e39387709ec70a947b14f718bca3dbe3b688150ff93db611e82749ed708dc13e82749ed3190431982649ecf190431e83389ecb18c43f1880910053d8e320863d06d60ce27b0c23d052e0cca7afc12b020d3a3e33e86791d1d3d763ee882b10351dbe404876e840700f410140ef80523d440774f5b862201347acc7891eaf201c39842d1805a088c0e081ee858f0b1c34a82d09eab00f411282029ea7120c28b4f5181b2035c3544f4f853e0ce27a6c1070dbe04227a5c29d05f912e634d86a7099112c625884b90d5117c62da85f10c993d260e081ed03d63d1e35e82ca9e8b0b2c16386bd045e186a7a1c03d047e08127a0c2250446099279fc6f30482193279ec6751e770ffc3264f39807a089c0354f3781aa03ba79ac21d06193cce06a812f01dd3cc601f83e700d5387e33d867d1c3d3cbe06a82bf01dd3cb604980951e57198c13240938052024a3abc8190ead3ca61bb837b1cd13c9e01e822504111e9e40b87a68f1f11c403547298f1e1e5c394872510361f9428285070d02188c37d4f2586621a242844f238d9a0d9c3814f2187e201aa78fcf1f0df6206c394878f10160cac316868a9e3f1884312868b06563c7640688150f253c6e06980f49dff1bc42b18efe9e33017c27a4f1790561e3a78ac72310593c4e353851c8c2f185c28e4f119d62309c20a8eb49e1f1bcc120833c9df7197477d4f0d853e0b3a2ebc5b30bad3c2e36f86a89e131bc4201851a9deb1bc477a4f07868e08e41974f0582860cca781c0fd03553c0637884830ada3bfe20485149dfb1bc4241856d081214723c8c81f0f213bee04682529df30a541954ef787da187277ac40909061472779c29706613bc60a1832e905320ac4144eef8a361a9c19f4eed8a36185e244848b003d185630a80690c2d) (q (ReplayFast.packedGroup 6 0x18a279bcf5101e53abe3968777050d09fe7928e8104fe3cbc4d085590aba26a44e18409103219dc4ce89c10d321c3435785150a3a0d54489851f0a8604ec38fc71f13253aa630185c18caa170213fc9c104fe3a047928f2f00be1c444e188190cee1a64140870c9cff1ba43728eae9cc739fc75448158a4a398c40a42818cee26844de85af10a6244c3378ea3132611ac1ff82809e6707a41644f2f9cae1792796c82d1f122052792ce81138215ac71d4f1b9eba1bea775c65b0df53b7e07f87430e413a2e23583ff08a109fe489827f1d16179476f89b108d6264c2a686771032395c38689c10d3226841aa85591352102428a851d133a147c09d86af0e3f196438f8ea5847a3a9276fc54d0aaa154c76bc9c31cae2682745c9c11c7626f4489827f13823a04745846b132619bc2d786771032395c386869913423a8e1aa86ad0cb20db44c2823d1d4626a4204851d0a2a04ec28f8ea586961bec7da832e9d4719641fc8f650a053a2e23589930ad6158c4e189a906d23ff44168f89102a2672743cf890a093a064d8871b138139fe3738eea8a07120429583f90a0539f62a185149ccf19dc2b587069ccb0a34145806a9cc7125c72dc7c70fc1395e36b881884ff09fc72385e49c931b5c2b488189c8f1b5c2b9881885131cb43bb82889c7b132c2648487020d26e62b084830a2917061cc85c08723194c37d427f84fe26e44d088530a9a15742a98559138626c44d486770722102405f8280937309fc4e0882b1c7626f4429871b136238f430186e7137219dc2b583911c8e02fc31b82809c8f3c9c4de88191c8e1a342f085d7103e3a8a71ec9b10ad638f2721c23d066538f613f882b13823abc37484f91dd538ee38889c2905708cc30e44538c7e114a13fc85304fd207e1c583c8903319dc383481787661c8240ac3f91ef501ee01c807a90230fe4792480f86b23f02077c12d01dd185e3788616901700b47a4480980523cb2403c5af1ee120163778f98900705ac7fd47f982d23faa3f9c66b1ed51fc61208f408fdb0d5c7b040f7805203da3f5c12f1e5d17062d685c08bc716bc2f141d7804a075a0ecc02503b1075601281d4873b009c1ce439b804e0e6a1cfc027073d023e010808e81ff00cc07f40ed804603b2050c031014107ee01a81fa83fb00d40fe41f9806a07e21d0c0270741076e01281da83ff00d40ff43b7806e0eda1dcc03707710ed601b83b4877700dc1dd47c5903e1f123efc81f0fe11cce41587328f9720ac3fc47ad90561f2a3d1c8070f451d6e403875a8f57201c3d6479d90221eaa3c2c79d0f091df63ce877c8ea71e743a947518f3a1d423e8c7ed0fa11f263f687c88f731fb43dc474f8fda1d3a3edc80910051dee40a877a8f8f20543e347a5902a1fca3cdc79b0f491f063cd87da8f631e6c3e047a18f361ec23bbc7eb0eed1d963f587648ebb1fac3ae40079032001a3b0c8190f410ece40b83b28e6b205c3b0468b901e1a2a399c80b0d1518c64028630809b1cd4026472d8e660132395c72d00991c86395804c800f1c8400347998f321e7441a87028c53156c1b08143065a1a24197862f0d0e18a4381882d103e1f7c28545c38b5a170a2e2c5ad0b89367e01d8f5e9af71bbc7c64d7580763d326b0c03d1ef1357e11182029ab316cc7c544f3807613ca69ec6f11ea52dc63798f4e917b00ac79948b980563cda102c03d0409081e01e8206841700f410543c9807e0f22385c6ef0e151c2637787088e1b1bbc38647078dde1c1a387c6ef0e1d082601e820883db00b40f645198de2146228bc6f10a2d0d0637983408a3b1bc428e45158de2145228dc6f10a3502660148098812b00a404a41cb8b72072a1cac5b7072903d601580f481e300ac07845fd8b6a17f242cc02b1e35042601d8108821b00ec086410b8076042a051c0390145025e0148096813700a404d40f3805603ca083c03b020d215601580f68bb316cc2ec45db8b66176a2fdc5b50bf517e62da85f88bef16d42fb45f58b6a17d20f5c02d03d507be01681ee83e300b40f843a9805e0ea21d3c02f074d0eb601783ac875700bc1d543af805e0eba19cc6f306710cee379833a867b1bcc19e433f8de60cfa2eec5b30bb91ff63788fae8fcb00f43f2427f84fe179431b863313821c6c4d8856b050206e4398c4f90b510a062b583910502114238fc36d130917964e18711138109fe13f89c10e2219dc4e1427f90a2270413f80610e361c444d889c30dde15ac38383910d2e01ea1d9c71f000d0a060518017079109fe30e827f0412042c03582810bca0ecc805900e8bcb2a544e0893d1ab229921d9c6e70dca13e47324281814a042c1048281043e0ecc45e88b9152a270449e8a6503ee03f46af8d5b07ba179469e81b909f62a1c2c38d608bcb047c2c6875887671794140810b04121b9c372871b0e620ecc30484f91ae91cc68058e428c173f8c13c42818216082430e8281152a270449e8a6501fa401a140c2810bcb1c6c80489b08503042c104861d0e220a046b28e491cb60b5c27d86090bca03f453045e59cae2dc433785e50ffa20543b680fd0c16299c13c836d047a274a305c18b037237e2304c0fd12590a0638d8281076707dc8048a80850324b407e8d7b0dd213e46cf427f84121c64740805f021e3b5c48a89bf10aa21644d1827f0502182430586791c76) (ReplayFast.packedGroup 6 0x1ad44de50998d863c7a84bc69b0d4e133240fc3e1103d42560df81d4a127096c0f6509195fa0adc5ae4f0b8de60a94785508f82622152846c13509ea199603181ba813b02742b18664a1170ab419f46658cca40aa844c0c30135421e093810aa10b19d410085fc9f3f19d4326409d9f3e199453b85450b26027440d88290ace293c365893121070da4834c6710e05419607582b88ccb0db4332850d20f941263599048813b147c04e82a506d641947af8a750d5a41a2840c2a506d60cea775c3531dd519967b18664a0ff11e42554eeb8d663baa83ec33b067a1a6c3208708a0f71954811441b87f2106a83cc0eb09351236071848d002e052a26fc4df09ae291a802d005067141de06d810886e31b641b88708a0eb19041a05073847a3bc2837c08d02fd419e152836b0671412e33a86db078e17d2823c3f30c3d1ae60e986b90b853e7e8258f9ea02b18bc1994f9fa08e159c28f90151f3d412e8259067208e163c2c985670e4a20943f38fb90fc21f3c28f84ff029a04fc8379021069618a437d8a491536299c31284db0d8a3bc47ce818d1b6141c61a28ef8a0cf13fc04e8725104a411c2c99066a0db0dac18a837ea0cf0a941b58f5f0a3e0dfc18a906d20cd41be4f7871113d941b64af906b92fe1c444be50698df6196c833c8ff0e2223f2832c36b054a0ce41bf8241062a3ec2825d06505a613fc825506584fe418e36c836f0cee1c22153c2a7040941861ae823d1e09417e3128330a0a7189437d505182860cc27b1c3710db23d8c384504d854a0ce2823c4ff0a8940f609f902988f61412811c3990b893eb60f482ce92770a7c8028b70813b412c04e866512753cce0fb8fac9277276c0a6834b027a376a478c7750f0e0c4a407c6bd1e65199604e904b04fe41441b68665101e0d8c498480f86da3aea332c35306a223c476b89648c13401419f41ad8e2240a204ec27f101e412c28f85450a9204fc3888a4708f614141b387e70e4a1d4c4198f230cca19c4336846b07fe115c49d8e81013a18240d64f678e161c3434d8f669ff7050c8114e578db61aa2407ce57101e2a6c13f904f2096292423d851f0a9204fc28287e30fc21c943ff87c70f9e209481e8ffb206a12ac533503588d60ffc7404ffb927e1ab47fd8a969d0319d47404ffb9ede17fc3728603092e2a441cb865f0d7a175a72bc80f205a2a224afc6b50cb640d2407d04b04fe203c82f8e3b20aa395c4af4b3186aa1c2a4afd0190a3e257c2409053027e05343f08ffb166241324afc95f13a6411c1a281430e51417e825905d86da416e33b870c901f412c407505980e2007a81fcfeb13d9203e13f8e3b207e415472b851f101d415636886c71529414e28f8f9ea07f0db481f870ca097412c8299051a0a229da829d04b20a609fc82a851f027e1c445328fef0e4a20cc79190578ce224f282aca6701fa1b4c28f8481027e14143f087cf1f3a2a6c26d8a48a0a7159c2a24f6b8d6a3daa828c71114e9413e36686c71535413635a880ca07b40f44bf504b8ad61512824c6590df512ae07e84db0955406614b9018a08f274c49681430fd9411626d8496901f408480a8f9f0fc21f3c40789ed139e274c07e84db1f39410e32d835304a1410632c8f1a9ff725247fd8906a07f19045b8503d85261ad440686211ed540ee0928106a0730a7c19f503783d217627dbcfb705b940d61a786faa06716bc368880ca0630a7c19d502f86a225fa816c7150e362a6a815d02b0e361c44544502b953640a638a8a86a04f091c19e502586b20a5c811c34b201d401e07e84810356401c282480f82860a5c40750218d5a1acc523501f8e66206a7fdc14106963fea80ec2971f59406e034806509f9402680489e08d171a2c25550198526252240ac0fd1f39203e40785050c5a205280bc64b04cd4056240847b1449404e14b832ca01f1ca4196500d8256042a805c36306b22462804c71b13d9401e3a987e69ffb0d441a589489ff71ca43f64feb847a203a7e3c22704113f06030806503753ec61a8835311b53ebe0a38145066e3ec27ccc05f08e93e3609e832c9f170a7c1654cb79b3a062c65b4f7b824e041a254c47909513de60f486610bb93dc623c84969ebf090419c4f25853e1aa276bc24116e139f603a80928bcb100c73e427f84fe3c9471d85e49d4711ac2a185a682fb20943a7817c9d030f1c228438f871e0e9a71dc6d50ce61c1a6f7c79d0f7935d60e281ea937b03ac1a8849b0df61f2441247d1827a3a92345c7d10d1526a611482029343019c2418ef5077e13bc26484cb1327036c6ba427f938238ec4c9840904fe3a042368f2500c619dc40c84570d320a0428e499393523c944c985590ab63b5a4c9c9a913823d7c4d0827f1d0211b47928063137a16bc38889c30cee2064386869906da244c4c2866f1d46050c4c983ff08a2115c1f283e7050237d43728dee9ebf3c947af4f6b86a21bea7b0c39b0f360132254c4db09513cbe03d8454902b1c94345471f87322052140c079014509fe4e08e811e4a3cbc4d0827f0ab215744d489c3103219dc20486990e1a244c28a851d133a0d5428f854302761abc38f427f938238ec13f8f251d023cbc4e088190cee1a64386828106ee017c23787309ebf395c71d4619846a18627aec2350c393d4e3e787e09e9f1ddc3964f4d825e03ca7a4c3610f32))) (q (q (ReplayFast.packedGroup 6 0x478e004800f00d547867a880f0857b0b0415e86a8a3bf017c03184fca3bb10c41d34f61806e0e247b051db857a07ba40fc81f23b319d42fb51d787160e9c25e91d588d613428e9c07500ee19328e8c3ef025612ec27a4fa389da3e8c18950b787da42da892c2232249023e1c485e1076d01b60368415011d473e09590769fb702ec0494a0d8052030c03549f5879a0e241da839b0ec21ea229acfdb141a14c429a89f4a39b14fc297854113e9472e1e580630f3e255c2088094a393019403385ef0c39471e2c981baa38b173c16851c3825612ec08451c18e5a1e2c18651bf8eca07f2261c4c301be04228dec0db1b3d46ee09880f09e33018c78c51b9841e06fc0ec45d9846a08b42ec4f21819a3c828dbc02707ae3e9a85ac3e9216946d616191488ff31fe45ec815717c12abe557816d02ae2a8a8d9c26504d2031404a51b1894a2c6a8d7c5c3235b1f7c3fd4f419e8208128d5c0791efd46a659685891655469e5cf81571665468632291a0a34b00ec01e90ac95db2bb45a78b87056e2baa8d1c0a915a9468613490a904cd461e571811d168928ee3038a3a92e716cc2da896f12e6181c4b85185a30a2ec41ea8bc29fc3461c7f08b5ca33f0adc84a519d8242046457b519b85d6081a8ccc07101452abe5938155155d465e5c3816d1559463e32286a50b6616e4348826704ca44f48c751959f4e1bac3c48312a15316cc2dc90a8a32704c427e5191817202ac56a518f859607ba864c5b30b6a29948648a5ea2df049406980f092f345bc4bc518d85b2250a576d18d15da0ac4572518d85660ad45a8518b96c60acc5734def871237ba8c4c42d0129461e10d8215169946161ee83d917513f360df8fcca307460c0b4815715c1460e5768153164d460605780b7156945fe21883ac9447288c5135179a2f22abc0b38aeca2f305a48bc517d801e013c04a517b857e29f28bcc16d153d45de8bb8b8504222dca8bbc21f042a2d7a8a9c3e522a545d657b858915e92b7e57984a515bd45ce1378adc95f7124c57d4aef95de124c5d04a43825a215251fca3f0c02290a6f7c4a11bdd45c606a80f4a2df18044be4bb99172014489e4a7d8b6616e45dc4a7b94fa29ec3068a8094fb180c3038a7ca2db004c04a516b8b7e2cfa8b4c7a30e8d459e05a8288a2cb00dc0198b0e944716cc2da8a230c0628828b1c6970d46133c22284cca2ab455437286e7171945565c886e9179145468a89154a2c318bc284515f8b6616e411781eea2bb2cfc2498b44a2b7153c2408504a2b316345d451578b6616dc1d551559686161c5a251538b6a16dc25b83c8a2a3162c2c68bbca29f109c1f483a8a29b1204819513d805644f28a5cb5d15fa0ad45c85149825e21528a3c3e9018e10ac23a5145a28a2ae40b38af8a28b05ac0b78a9ea27f2f340ac913ea2872f0c33e8b84977308b40f74b1997722f1c2528b18a2830894102513f96662f340b5816f15fa2af489ec0d500e63dfa196c7e71f720cb281bc6bd206d3e6e1f38f9a9eaf3d5c272513b86223e8c2744def87b615e41da8def08c144e61e8838909260ee427491378f561f5a89ac6610bad44ce09584bf22630f9427c4f9b84523e6a897c38b075544b63d187d6a25717cc10351298812115a893c227040d44960e081eaa2470314049512184e638e288fcc1505b62fba88ec1ef05a208bc2fb511b8556091419c49a98bfa26a42fa51198bba08bc2eb4e299c6238a416d8d54a22f02f414051158806150c28c4f838d4e3e0a889c64b048a091c30b511181fa3682820c5030a564102887c1270211443636b870aa2170f1c825910109a617f46cf82292213006410151078252042a7c1c51d081e3e0a882c4830991440e0f090eca2030f1c36d84c8a1ff19841334f3d8b6a3cf287ec5611a7943ee10282faa1f303f46be50f78ac2179287ac2a31ea20b3a879c56b1c7543c62b28706a1df0a4c3994fa988d63ea2781c3671e0543b614f8f0d059204bc07850eb8cc20992874c13109e940de330903692771bcc49d50e79ede07dc400878505c1430623a80c108b53f960658fe4a13743041d341018032004c080909aa1cb3d4486b50e384e607e2870cf3d0791437e06f80dd0d51437603880bb0145436e05e80a28883124c06880ec887318cc31f843a886b110431b8438884b10d4212864ca1b30aac122833ea1af04b407841fb8bc207ea86ac129044e0bac19050d385b617840fe4f3b87560e9c32f8f3aa1a3008405987208b93172421483a8a19f17ac25e83c8a19b18e4325843c83a307441cf47a18f421d2a4abc49307120e6a22cc0e7056a124c166895688a7114c22c50cb8c6618fc21e50c98c02298a863c6d90e15108631b864b04c90c06210842f0c990be6180869b05f1431608e80d1094a03fa861c2a905460c82860c46b09e942fe07086a8a17b07140f742c5845e00647a882c52177173c0f750b981aa03c2705cce102e6382a172c2ef05ca1aa285bc5d1075542d621383a6a16701cc04a475583fa1cd43aa50b185b206fc0fe40a180da0282857c5cd075542b6352869705fd42ae03a80c7012942a611581ee9f3f3e447cf50a7845a07b2777c02f1ddd429624184cc9cf30a5c78f446587b60f5473c445f88be011423250a387b62f0a850cbb516da17845e4509f85d2042a84ec4a31781426e80184cc937b) (ReplayFast.packedGroup 6 0x8647158019041a07bc2e590bb03d6084c71c82ef1ace004c008800b16ea2ddc80182a90d52099c0708dbf030637ec4abc135141917ce0e88e61044239dc10682a305961af430f42a980323d0c2f6820305521aa2161c259084a02520e8c2ef1ace083400d8b7516ee17cc73690c3055e0a8c4ab82c319ee074416790b71cd60b9c7388137090e0fcc25884fd23ca39d40dc82c1831e37ea0e8d0c303a2083400c82c11c56083c8da42c392ae430c15181d1041a00645ba8b7701b20b0c8f486a91c7217b410342e7894a011c220873b0f4e0b9a4abc1d10032255a908c013012544b689684e4a25704dc19050c383a20bbc6b3820d064204bc0998cf71ebb43d46fd4957841a39dc10a91b48be7255c8958cf703a20bbc6b3820d00163d746fd81331e52430c2f98e39042a39dc79880bd0346324a2f9c2ef1ace083400c8b7516ee081c2f99218a2570744106801916ea2ddc0978f51064247a48958e389ebb0bbc87a8d6692af07441068f5d064204cc6fd82ef1ace0afe4ab82bea36b080c71c4957a412255a87ac16723e6305a7aec6930d1a2dd45bb82bd0d7a38ac107821b1c723e6c73b42bf831e39d20e8c2bf1c56083c10d8e391cee07442f783e71eb9074673682bf1c56083c71c82ed043639dc15482d305de359c0258047041a033c00980110016006400d8b7516ee07441f98487093e400c07f86a90e8e42bc3d592291cd5074673681d11ce10b9e02583890769074606782ef1ace0b4c02384a501fe1d143b0873d057e38ac1078e3905ce39a4176821b1cee0aa487a92111cd60e248da804b008e110424981d0a4230bbc6b3801b16ea2ddc1f683ab0b9a486287ac2bf1c56083c71c82ed043639dc1778d67008e006c5ba8b77055e43d435e82c319ee110473582f787da0eaa15fc2d305de359c02380cf00360bdc36e82ed0dbe38e410a8e77090e39c42218e6d094a03fc3a2873d0ec2484415782bf19ee1104915d0b71cd54846025820d003207bc2dd85d11cd60e241cf8493236b452467b444387ce0f2217bc2a905a60bbc6b38047041a033c00c8b7516ee0bdc73b82151c720b9c7349211057a1aa40f785bb0baa39ac221849f01fe1d1c3d591b52456069c73a522b893e39dc10a8e390096083425b8e6d24530e241dc85df040946d63a587c1093e2ddc5ba86a90096011c73891b51ce6123c2e9c6e509d1110e5bb8b7505520bdc90886a90032083415e81ef0baa39ac2dd8e77042a38e41738e6905a60bbc6b3804b008e033c9148e71245639b422180ff0946068c84f4443803208340f785d51cd616ec2e981eb0096006c5bb87450ec246d4739848f0742104c20b8e6f182e0f8c12c8443079146d63a587c10e8a1d841778d670096011c8da8cf701ca124c1d084110a92152c28685771cea128c272522b8712129407f87450ec20e7c24991b519ed48a6734813709a213e41f783e51cde39b41c492290e8a1d841ce84131ce616741c0522981fe129c0c68e750b2e37ea908ce77042a38e41738e6905de48446b3522783d644d40f752258cf211a2911c15b182e488606183178862025217bc2a905de359c106801916ea2ddc18b81ef05ee173c90cc6a92423038c0cc8dbe890f04dc90c431796ea2ddc1628cf705a6006c15782bd062e121c07190b71b7e39ac9088e7124330fcc27c521185de359c02380cf08821cec3a180ff218a128c7369109832e427e73a8957889a324a17bcb7516ee0aa4106801903de173c354848701c636fc18d8f29213e37ea177c20d16ea2ddc4ab82f71cc20bac1778e39042a083c73b920d1c550bde4ab910916ea2ddc1098219044238e47158e7705ee48424abc20d24323984094895706413f46008800b07d23f4290fc411243b030c04a521981a633dc06d8dbf2432049c90a5219844239dc1068019042638e410385ef1cda006c10c8e2b16ea2ddc2f690df238a42dc7358389055e177c0698cf70096011c06792191ce2124c076873b0f4e486e1dc849f0215486610c8e2b044239dc5ba8b77041a00641098e39040e17b486f85cf208d48560a98dfaa427036c0a98dbea423471486f510981a6255c06e82cb0d7a485473b82af19ee0834908861e92af485473b8957041a2dd45bb910905d61b7471c920d041e38aa884c12912ae037c5ba8b77221238e410792131c5544261069108a42f030c049521592ae037c5ba8b77043608541108e2b1c723984175812924270af436d810a92af083400c89571cee08541108e39233639824abc2af01a633dc0258047041a033c0098b7516ee484c86f86bd12ae186a909c2af01a633dc06d8dbf01ba0834008800b0d1a0b2c094921100d6484c6fd80bd1e52067464952138252062484f84c71ce948460258047019e004c4abc06307ce0fc41f983ed1cda39bc7388e6b092603b439f87a312ae483e2088415012a305a906c0df0032437c15e90baa417081c71c5209831606146b380db1b7d481e24983a71cd548161c583e1074d480e73b867904fd480636b85730e1547fe1e783b4a3fb08d403551fb8aea47e633b86d90e11427e0c181871ace427c73451f784260c428fac2f105ea1aa28f9c18b23e3437464940bb80e202ec04a51ef885602528f6c0d3021147ae1f785a109f547a6109820f1cc20afc71551e780e620228ddc0d523754796005801100d5)) (q (ReplayFast.packedGroup 6 0x4cc80044e387e2198430f4465892612447358e7307da4772183c2b50625074600980a28113437c26084f880db01b47158cf7011203a4075830708ca305c0ad81751b7e39cc06d80e301c2359c0e884e31ce2172e2ce813509f9138e0e880330046011c00c801b16ea2ddc24992071cd6109c1d58e6f0b76173405983db0d523e9c39587470eae46e471c85ed040e0b4c36f90c5088639b2232c0130022030c04a84151ce2124c2488e6b086239ca20ac3f312ad0c1e6fd815302ce36fc60b80db23e6359a162c0c7085a42ac404426b8926481c2188e6a811333dc16282ef1ace02247ae41db814a02dc859842d1cdd022667b82c505de359c0368e2b082a36fc2328c1702ea39cc04491e503b60c1c73841db819639bc05281110066008c02380cf00360f6c7d3873f01da0ad473085871eae127c25184a51cea39b42c9850d07920ddc7de8574811333dc03682c505de359c2328c1702ea39cc08880331c56008c02380cf026a04cc7388e61058e0ad4076873f0eb602240ea81db212a00142dd8e3904d63e6c736426b87a21cf2044c047011202347d391b707b639ac73784270b3e2544271895284c7098c31c826a88cb04447158047019e004c0088019141a030c0498135026620241248e711cc20ad4076873b0e7e1d0c3ad90951c72080c7a182d30bde4314736441585de359c0888047002600440ad815f182e39cc50680c3012602542169223026a04cc12484111cde39ac7388e6108ca0ad4220873f0eb61e8c0ea800507350bbe00880db1b7e054c0ad8dfb182e049c50642c580c60f2c1f383f107e60fb47368e6f1ce239ac08e81d10552359a0e8c3f31ce20fb473583e71cda0e241f88e6f079612940e887a723fd0aa601180470026036c6df815b182e437404a8c930822172a036ccf70046011c009801100da359c06d8dbf05520b146fd812705de10540ad815f182e39cc50680c321ba0254216922307ce324c2088e6f1cd639b42e5c0ad1ec11056093801b216e39ac24984951ce239cc1f983078b3a13f2177cb7516ee047408d8e711cc248342608486858b33dc03682c1a426359a15fd1f1182d0aa60368d6707960bbc73682c51cd60f5c1ea8e711cde04ac25f91e508de13d2036c2a91cda0f9c1628e6b00da0f5c1ea8e711cde111473a82c1057b04d406591e480db0aa473682c51cd60f9c67b81110066008c02380110032006c20a90cf0b96017c052872f0e6e0af415f8dfb141a032c05e8c171cde324c036824903d607b41518f46857b004c008800b00322dd45bb8307090e0b4c80182bd0641172e0058f31026a0afc6fd4415855239b41628e6b07ce33dc00c8e7109261cd42dd8f4503d6427c73091390b9616ec24983e7022200cc0118047019e004c00d8b7516ee10541d0879f0ec21e6c3a187d50e561d0422090c304b20254870849f01fe0c2427450c3982e02cc05390c2882b00cc02380130822025460b84151cde11142248e75192615ec25180a71ead44e624981110066008c0238011014a01343cd91690741427e2dd83e7022200cc0118047002244e4026879b0742104484f91699eba017c50680cb182e1054737509f8026002c79880950266305c0b38dfa9e8b1cd42e785bb19ee0aa473682c51cd6124c08880330046011c009800b055e0a8c0f4844105961cfc3d18fa7074202942088f31012e04cc60b80af1bf51cd61548e6d058a39ac1f38cf7022200cc07c8023008e033c00c81ef055e0a8c220873b0e7e1d0c39a8fa722723d142ef85ef1c72400407f81ff0946027c84f51398016029479881331bf602dc05490c39cde3f3e2248c92855333dc00d82ef055239c43d0922a8f5702cc73747a1894a044400c838909261cf422082af03de16ec1cf830b0f3d1cf6252873b06171e9c1da42a985de0aa467b83f300320c2c8f284fd03723d72185c2d301f204dc179c20320010bbe1e682c51cd50aa667b81110066008c02382a91ce20fcc1628e6b07120bcc18584a71cea1cf4026879b05de16ec1cf84951ce6163c268473d8022002c052806b026a37ec05b80a91cde112c649430b860e0fcc0198047019e004400580ff0e8e3e9c0528fce85e70e24067849f05e50c1e1f98033008e033c09b91e5090e029424f8ede85df33dc15490471ce10b9e07f87a107710b1600d90b68553006400d922b218a1d1439e8111061611042dd82af03dd07460888033008e004c1f883ed1cde39ac86891cb182d011e00c820d00960bbc6b381d11cc208641108e2b1cee0aa41f383f307da39b47388e6b008e33dc17382af060e07bc2dd830a808f0bbc6b381d11cc2088473b82a907ce39b41f98e71094a0fb47358389043238ac1098e390096011c10680cf00322dd45bb82c50bda081c16982f381fe1d1c3d583b48553074473082211cee086471582131c720bbc6b3820d00322dd45bb82a901aa0b146df85ed040e0bcc0cc8e688553074473082131c72083400c82a9040917ce0cb8c928617124c1c490c522d20e7a154c01b03a2398410c8e2b044239dc85b8e6b19ee084c71c82ef1ace011c2ef85ef1cda0aa473882e7094a0c2c89c42a983a2398410c8e2b044239dc1098e39003208342f985ed21760bbc6b38b7516ee0aa427c81351bf647a435480e3218547a61778d6701c2430e0c18dbe8553074473082211cee) (ReplayFast.packedGroup 6 0x15ec18984e7055e0fd45218cf68bdb045415e8dfb0002019403087468ba7065c0cd8c93089639d21fac00100d2006c2498491240e0fd47354311857a37ec08a85a11f8200020ffc27303fd0c2e7948001044e38e41168e2b037e08d473b8115008e0b6c18587490eca434c8718fcf1cd90c2e06780ff0222066467b80d51b7d045615e8dfb1cde0c2c088811519ee398406a8dbf03323ca2185c30b19ee03541888dbe888300140eb42c3800201840098b7516ee057c04982c31ce50e8615a90950492024a185c73d062236fc07180e106150c4600080610026065c036430b81ce008c15e8dfb006603e4000806500c2011c00d80e500161cbc3de82bf1926069473a82efa38e39cc1778175182d0bbe03090b31f8210442bb8460857f000403081d0857b000403081831b7e482439d404986020252000c04901aa034c6df8d670002060c6fd41db87ca01aa005c3cb07ba0f3c73b8e6d16ea2ddc1ea83db1cd6076c7384001809204b4000800b23c9076e85790cf0d51002e06a8dbf01a6359c05e85f2800300047388063009204b40698d6701aa36fc0dd8597033639d2000c04901a6359c06a8dbf000239b40cd9108800301240698d67022e0f2c0058e6f019e006425282bd1cd60fb473b82bf000217b40698d67022e0f2c0ed42bf8092002c73782bd1cd60fb473b80d31ace129408b83cb00c600cc0238013057e1f4c8688c17062e39cc2be8310857b034c6b384a507960e24185802701a6359c08b81db8066011c3cd400b809204b40698d670066011c008800b057a032c7e88e7100d639ac08b83cb07e20f8c0138e771cda12941c482bf0f3e1c840ed848f058339cc2cf81ba857f01240698d67019e00643d387430ba60ee20edc0130736104404a808b182d01260098cf703b6036c6df8441058239c402484931cd612449118e7280db028c649404988820afc0ed80db1b7e01b473b82c11ce20f7c0248cf70046011c067801300320bbc0ad815f00c6305c739921d21ba0c5c2088c931cd600c47d3872b0e7e1d841d080ec8883076c06d8dbf242a33da15fc1db058239c467b801b057e124c2488e6b1ce611046fd80b7015e39bc60b83e904d511060528013024e3f4418b8664857f076c67b82ef057e1cf473742bf80ce110473681db01b636fc0368e77058239c41ef804919ee011c009801907d239ac1c4815b182e472c3d387a10772178415f8e3905a60bac73086eb22751e861608e71088239b405284a11cea112c64980a91bf61d1e2cc81ba8ccb1eac60b444183b6036c6df8cf702b60bbc60b90dd07c619921fac4271ce50afe2ef85e12415076e6b3803300da39dc1608e7107be012467b8023008e033c00c82bf1cda12940ed8dfb088239ac1fa80a50e4217b63d387430776174e07f85e105a646d2220c2c11ce212940368e7707be012467b849307121e8471585bf073e1d843ea85d287eb33dc00983f51cde0fa48f78c1702ea39cc2cf842708e90fd60368e77058239c40248cf700260fd40338441182e0c5c4a98e72888301b473b82c11ce200cc1ef8049008e033c00c85ed21a10fd601983df0046011c0098747092239cc18b8c1701663e9c3eb81bb0aee0c4637284ea83b739dc73883df0026059c0b5831103b6305c73983f500c60c5a15fcd6700260afc03183e307c239bc735920f0e7a0b047388cf7092600cc0368e7707be0124011804700323e9c395873f0ec211041d0c3a1055e16ec2df81ef1c551d1e01980230f461d1c6fd47a3816e1e8a3a3c03300461cf47ab857703751cf60598746857f359c019806d1cee0b0473883df009233dc39e849f03b637ec15f89511ce9076e01180470026006c0a9816702d60c446df8c171ce639bc0ed826b0f4716247ab42bf8e7a127c6b3806d19ee254c73987a31b7e056c0cb82be8f47359c00c8f431cd2068c3d14f43a0220d5419b90671e52080c2229001240639ba4a9c06d1cee0b0473883df009233dc0678011003212440ba8c17141a04cc73086eb09d21f4c2f6c74301fe0b4c10185ec8e7b359c019806d1cee0b0473883df009233dc011804700261cf439787bd12a239d4222844d1cde324c9048197034637ec6df8e6912a639cc0ba857d182e487c23049538b261434808836d0ae925460c7819b034a37ec6df87a3a22e324a39ec0a50e6e39d40cd81a51b7e1cee1408c928e6f111422686659cde02b4649431182ce05ac60b8e7305e7031c8c441ff8bc207fa160ccf705e637ec16090f519ed0bce024806d1cee33dc01180470022002c00c8135057a39bc1ee87371ace00cc39d8e750b2e199403580a5017a1cb4649878b03463ca473086e706220b4c1794665826a199239dc73b1cda1cdc6b3803300da39dc15e8e6f07ba04d40248cf70046011c253873d07d639ac1c483b50f4e1e6e39090d10e8f02b415f473d8022002c03580bd034a324a39dc7371ace04d4008800b07ca01ac05e8c93096e069473a44b787ca04d425b859709e91cde67b873581b636fc1db80db1b7e04d4061815f1ce6118e2ce81ba809333dc0888d6701b636fc02483b782b6305a15ec3ef0579012667b81111ace046c730811d1ce204646fd80410092043c0368e770026004400c8a0d07ca0fac1f78e6d1cd639bc90f83b70f4e1eec33c8462876f0e2404783b71c72177c8cd45ed824e)))) (q (q (ReplayFast.packedGroup 6 0x4d42d084fc8097001c6c083cf1b06012c6988189030a36242258c568097001c6c083d11b0a012c8dd8cc48097001c6c083cf1b060f446c2804b0b42350c2cd85ca884f064c62b404b800e36041e88d850096152c6c3841fa39a3c04268404b800e36041e78d83084e01bc6c34007800e012c698841f17de481421381631b0d107e2159204838708cc790404b88be2fbc2bd8cc500964812040c08100fe1932025c3cb0716001c5848b0b085236141ef8d8b0b92111c06a803f005e107c326807f003e06f40e38d5d000e0e2c85a8d87038635541e58b0b161244bc2dd85cd02de012c8728d42885303541c5803f005e04c41d3912f23ae426c079841f085212cc35e86a9088e0a84275864c8bab064c2248c568ba70334119828e8143032c23a404b808a012c1e585eb105611246b38c57049a09bc0eb8739014115ee003845f17de481421381751b0d117e003807303b3031c8f74007a40a0e2c1e58d8307b636141ee8d8b215e433c5858b09000e15ec6624007879644bc2dd8007086610441c58d8307b636141ee8d8b215e070c6aa803f0096174c6a18135082a35642ec82331aba35cc27e8d67037e0ad42bb81d90ebe19f422f45d387960e2c00391dd0b9705ac6c344e99ab20812003c3cb1b060f6c6c28bef000e172c2748d428af704c48f0400787962c2c58490cb219a001a295c2a1003d117e3d8845e83870e2c0e18d8307ba42dc6c541c3871642dc6c583df1b0a11146c483cb23ae44bc2ea803f005e2c2c584844708923cec62b81c30af6007c03f852a8af72c2c58482ef0a57067c69844eb80fe007a274c15502ce05bc6988cc51b0e46ec6c283d707a20f6c6bf8d811b060e2c85a44e78c2e12ee0a2801e88cb19641fc852b083110be14b82e11f960caa1fac3d5091e104c1cdd12d07350ede3798f24874302fc03d438d8a763dc218bc29d059102267b58293203d01be29c853f0a5e28ac044806f1471022628f80890ae2100c28a869910310c2e7818753106a3c8a162c6f1085e01cc3fe91d285870a941b58f5e8583122c28a42bf8b6e16cc03383aa857b120c2b7851484d71a3434d82ca822b0c547a540d9825a03c485c80d90a3503b606180cf80e6024a04bc53f145502262a0853f13ed01be3898a3480db04a41748106808f3e9c3eb84ea80170e9c902838d08a1001e1c58f3a800300040348065000e127c27381151ace034c67b80db1b7e0004034801b0016011c2488e7304d60eda005c3d1001639b2023c007008e39b42508e75022a359c0698cf701b636fc000815302be37ec73985931f81011e003849f097604546b380d319ee008c06d8dbf000201a402380cf00360f2433a806d057e324c0188fa702a601bc39f8dfb1c5603b415a819d1e523982036c00100c2004c0448e6f015a01b2044c449192604546b387371cea036c0cf8dbe800f12ec08a8d6701a633dc00080cf000e39b400580971cee08bc11a80891c56398473882b5057a03b43a087c10dd213a215ec0971cee001c73680891ce204546b380d319ee036c6df801b08ca0eda04bc0971cd604546b380d319ee036c6df800100c2004c0af815b1ce60c5c60b4097800e39b408a8d6701b636fc04b84c51cea0afc15e4097812e39c408a8d6701a633dc24983970bfe001c736800100d2006c160830b0d1a289c3758e61045a38ac2ed85bf14410b0604b8e71022a359c0698cf70002089c1118e611c560b1c154c6eb056a258204bc007011239b2005c1151ace037406f800100ca01a400d800b1cde025c73b83df07b239c473584bf2135025e00d81151ace037c06e800b1cde12ec0698cf701b636fc0008061008e033c0098229045e08d471c8e2b1cc20ad40448e7107ea03b439f875b212a09240ad83d7182e39ac2158096811304548998d66800f04546b3800100ca01a400d8b7516ee001c1e883cd07a639c47358e77215e0222003c4bb022a359c0698cf701b636fc00080610026001c71c822302a6057c0ad8dfb1ce6305c91182c51cd639bc15484930e6a39c2003c00100c2004c003806c80df04546b380d319ee036c6df815b0586305a003c1151ace00dc25d80d319ee008c0238007000a0ed43d38721015202b46fd8e6f022a359c0698cf701b636fc000806500c2057c1604007806e12ec08a8d6701a633dc01180db1b7e000403080470026001c1dd83b50bc20e2473b8e6b045e08d47158e6100de1cb43ae83a1076d01be0008061002602b4053857a800f04546b380db1b7e01bc01b84bb01a633dc011800100c2011c06780130f521e9c0038721071202b40538e6b0af739bc8f78c16897704546b380d319ee036c6df800100ca01840348013023a39c427c84bb1cea028c15ec19f19250456000806500d2045424f82bd022e139a15ec115093e00040328069057a139e27c8e70861747641e442ef81c642fa15ec1150066011c25284a31cda39d439b844d088a324c73783db057a36fc06a8cf700461cbc3de80d519ee0004032806124120bbc6fd42bd822a128c73a84a51cda11342f94115857a37ec08a830b1cc10c460538c16822b0c447388117022a0af46fd80f90002011c067830509ce03fc2e990011f8236fc11182290aee03547158e7719ee0f7c37583f5056a3e8a273c7490bda1d2c3e0878b062239c408b8115057a37ec73a80470dd2) (q (ReplayFast.packedGroup 6 0x40aa4f2c0e7058d25b636c918891eb23d438c836f205524e60a185271de21e5c7dc8725104e47c247ac7110a8a14fc49c91f913ca0a9416191e511ea25b41a980eb23b924e638887190a7e41cc5378141064615140a68de106ba24e2839c6d90e1629ac2a6814106961ca483951f18df6188c7e551ef8c82099a8f6c0eb23d720843e38498a3d306540bd51e59dae0a94405831516e21a3436e911b06763e6c31c82cb09d245bc17c466d87460e522f3c66d0bcd477619d91711a29202e16182a5062a045417d916f10152e5e357847909b61b145cb880ca3b71f7481450519e2e41428ecc0c9044a0a3a839c93506ba41ca8ebc09504c5474631f91ca9e0f3ed478351cb890615bc28e42bd857a18fc89d51b7805a00ac16751b58ae21c2a8d9c3c70db619d44d451af8ab63cb28d0c69b0e1d467e1118204a337051c0a28f7ea31f1b5c2b7870aa31315c440c51698a2a1a64387513b8ade35ea709ccb11b1e062c709513987fe10ea89bc17317ed43be36390eea26719cc2fa50d19f1240a23edc3eb075d0c9e19387da8e3f11ec38f4e0988f238223bec77d104d42be40d87dd1c0e11ec41087c710461edc85790d0875710f41d5843ea25f190c3544f1f852e1acc78f4f5785423d5a284c1410a1144b633a85f49e3f11e478f439d8b7e0e7288cc52720513f2e2938fcaa213056c6074ba587ba1182577caef174943de0cb8cb89e3f1b4c78f50f5807a00fc2fe4e798d8e39e27a8cf5101e9439e20485630a3143863e3849a9017202c16350d389061aa2868c5250835411623c9044a19f004c07850cb8ea205ea861c06700ca187a85fd1491a2942ee3ee8508a16f1e4c28490b58c5620327c3c5f71f0e17f2857c15b09353a8633986d50bed382626d84988c5b1f843f3880d1f7218b41994e078a4a381a681ce091a063a827b2c52507f23d92855c56b0e15322e7138c8b034a354a6e2c3ff1b89429e016802904c511c62b291148037005c00d8148875711c41d5509f8e7e40dc1f683a6a137006c0a84fad8d7a3eb284ac74f02fd3d967b28e069b4f345461681671c1935366ff8da7033634fa642cd4d034a3212849cc7f1a8606947074e9f82e605d47064e099d42124424a8e9e9af3321c6a781a51c49109e6bc84271b1135e60c7818b19551ce639c8d789a07340c2478d069af338246a081a518f91ce639c8d790326315265fccbf19ce06946204bed98222f3c0d28beca10b04bc85c507f82ba36a281cc24120713e0e0c98c529b8b11ac22b4cfba2263e0c19f4c1b8d321472219ccfb1b8a056c60d4423884610cc3264e0788f640b2611cdcd1c0e0554611504d82d205b45f5502d87f2142280fd1d3012940468d9807304d14016062809a9fff18cc31f84369ff732a4706818b1b0d3e0600b8f809fcb01343d88460878b00fc1e2801e9fb7089c1024fd1818e033a797c6410c8a192c7974fcf8c0e2a32750cea71a12124c7504fcb88f614227e2c9a90c7e0e527a5c2cb22de3d2a7dbd2050bae0f9c73d4faf81d625fa7d3c4b91f47367c2694e89874e39ee88c861d0bad0d068898f83068117762ee911903d520467448cfb092639ea318c3f90c621f6c7dc87e310213e7e03980989f370a7c7cd80d51e1a429c1654f9b853e43b40f68065045a03c41654f8787ce187a7bcc7110e26291a7b8c12902113d8614b814309023c748094f5d8ca61ac42e14f578d4e0a8c7c3851c9e9310246c54f478912103428a478f88063df2239c4730f1d3d1612082649e873bac86c478183ee1e047354f3b846e3ffa792c1f71f6e3c863018f6e9e2b09048264f03890643da775c0150032052a751c68d0e1139fe00a823f236539c63278601235e39aa736c6d103ee3edc735c6011edd398e14a83431f1928ee3068a3a9cc316d47cf46098de61822715c6f32009362e3798fae87370f5c1cd4d5f8c6a463a255c6d309550e4e01f83929ab3017c85c438d8d660e320ffc21503fd0c2e2ae830a820301640804d558da2439a650c6d320fd2dde2978ffa9617156c7a4471f8d6e1c7a515ce7f1cc5202e111880a8e7719cc39d4317862a0c5a162c42d0589023e1ec808e9443083c8cf41fb842a07ea04ec54d013927de2b18ea29343158c4d049538e3a40b20d6c713035925461f584f88b9308bc2e4483587e220aa3f5c22f21751f5e09a91ea8fab08b48ed47ab824a47b23d1c59523a11e8610790948f3f18d48d0479b8dba42123afc53f1dd51d76115909281ef04b407b474b80561faa3a4c0711fb51d1e09690b88e870f84897474187d6455a39fc6bd1ef11cf60e08d5e8e771b544d447398316063c650452b854614aa39bcf150e051cd614e8315101d1cb636e85fc8e4308c47e24665845607aa2fdc3f10be708cc30f457da1b2080a1fac57d07e917b6063809a8bab0fbc27c4579894215e42ea913709c9175625083b48ba31b6c2fd41d7842a16fc0df81d68b9b00f400f8201020d172e31b84568b9317440f7457b818a033a22fc0bf05010f36320864b08b5001e0038d7f07aa360c1eb8d8508be16846a185951b120f342ea8d8089d7032c0dd445f800e35fc1e68d8107aa360c22284491b12315c22f81931a8512ce063842d2165117e0038d7f07aa360c06583d71b0a10a609a81ba809704d47f240078796001c6c083cf1b060f446c2804b1a86) (ReplayFast.packedGroup 6 0x1fbc3fb87a50f961ee43e488211cd61d7c37d8a99120219d48e88ed720723e1c53484f308f203f424d80e702e605a4163841d06ea0ddc33e8d3e84772504346880b138a0d8c3358a4b23fa28741cc88cd11920abc35c85c1039a17fc30886010c1e19e433d8a9907ee1ed43d987b70f8e1da4411875f1202090481c90110c6617dc0f9827504ee08ec04f81d50eae47443958a6909ba0e321fbc68d1016271452591fd073214ec32786bd0d26107420c8085011a0fdc33a91d10ac624042fa8a690a3a3b5c131874301fa13cc1bc8d7f02da351a232ce070fc61fd43db8464a42b47f454d864f14961aac4a0921386ba1f42907c53b0b823f7c37d520d878626a2232c3990b8219e42324f078ebe04f478351fd8d7a47f49068a930e262a3a906c6bd23fa1a347338a7f0e3a2a3a8fed1fd0d7a1c6451e520b881214728e5c3e7045e187a036c06d2395442e33a910a9f0f1cf40f28f86866f0cdc6c5901103c23e12904ceed0b2633ea405c36b1015481e1e084d2a3fb47e435e87110e322a428fcc68d0e36399c47651cba2de0b1a7f7c5570e6e3fba8c7c68d1ccd28fe2b185e4947728f45238603148127ae51d8a3e93d327a438c89eaa07b154481e513b8cee114283dc45120470f941e44fcd881215c428a4e9f87e247f25cdc13500d60f941f78452942b083c7e648b9825a22e2507c4bd08a515e604c8f9f048e0cfa296c3d10af1106e296841a940f1adc811439d87b20e72491c1671d3d040602881008fab1bc45cd46b98d6e41ea2f3c6c90bcd170635b85c08caf195c35c41c5838a1f5222cc30508b1022635a80888e6717fc30185f5152d1abe030861e8957180c54844778d5e14fc1a584ab08ee1c64399853f0696281c90389228e6739e450786af231e44ec29f83550c7e472c09d87330cb20d2c477c8ef20251cce5078e79231e0d5438d88ed0aca38ec38c8477142a248c1a587329cf31c4423b853f0e321abc73c8a1a9ff33fe47128ce702ea3042399c6c71fce44cc3ca86e70e6544ce14b91f91fcd3c7e87886990a29283e23b86af0e3247349048e79141d12ae32c84aa9cf319641a584ab8df612ac40d4b318daa44ca255cf171f1911de23b871b095511de38c920b241214fc1a58e4708ee0d6478f8a4e88ef1abc2b285e508ee1a645988e78a417482c2a1853f06960c8c169835906e63ae2905c32305a605341ac813d06960dcc6e752098d5e1b1c23d85270ef1481e1ab8f1ea3ff15942f251f384560e124b8c6070c0625c2199c29706b2060c19951db8cb23a928e8c5610906102478091010b363a023bec77d18353e3614b83591f191de61ac87789fcf0a5c7f351ad8c56142a87fc23f040542de1c583a8a02b1e447c49014a13305a46655015a02a142a83ec4090ac61472796cf2d0e05236e1a3834311b540b6296902ca06b3aa409b85a49f3b018402f83209d5316942ea85a684ab095412e864c9caf1b6c1e384d29c133d541c247338ffe3dba2d8c56720690a662d882990e6534f612090fe9943134c8de84c895031b6c26648ed895623b23e8c53f0fa127668e8913a935f04fc70349838a5211ec36384db1ea512ae2558a81130614fc7ce89d909560d5435789ae930712ac4c18a8186da269a4c1c4ab06aa269c7ce898309560d5429f834b0e323c7c52c4983852e15bc4c18e3b027634f43f687950f261ffc7eb91610e322a0260dc6af23fd2e6e2da8e56972f07a439f843104c527664ec85450a7e05341a5813d1bb126c679091ad1d51205636384db0ab220523bcc297028618b485b877892c715c42048c1b231124462a68ca091eb0cac477cfb50df5172611f85c8895712ac476c8f513612366293875f027e476c40d48058d5e3822255c9a70cee24444d384ab04822012255c911134e258c29f854520fa04ec7b3854d0d5e12ac90084d1213223bc88c87e10e4a20943af88d911da0a4c1a88b96895712ac4b1c911134e15c47b348ef92c62e6c47744ab92222dc432089a71ece1c242a686d72132481c38c91f314b21f3425552078e3229aa901c05f051d43be14f82cf01aa43b25cdc34f12be2e6c87751ff86120a4c1a890649a4f03ac69351d787820e5284fc1330375395e2418e569def1cfc84f903703d23bdc00b80610466475a8fcc1f70f263f5c16e509988f611e452650538032052215cc0eb0e660ae2495c08d01d62f8a488c92b1f3a414c47a8910a0a724ac1ac8f9c9a7b1c6449a491186ba244252bd0df0219260e241851d213234f2495c8f513063e744d3892b13631c644d8492b852e463c7de86af0a7e0d2c78f905314ae1dfc3fd892b22c31b1c0fb8f6f0dce0b72829c7910e46414c1954fd58fda3f547b750998806152a537c53f06963c7a4d3c7192055260e4c18f9d0a7e23d43578711134e26d44d78a6e934f14fc38c86af1f7a269c53589af88f60d2c73c49a791ea1abc4d389af08f60d2c84c498391ea151429f8983052e3e7638c89e09307260c1a58eb88ef3458419942b98ef20ae27a9c0fd0ab204fc7ce8f530a093aa63578ea89e3b18bc3158f1d1e0943be877881aa3e73e2488c813b20f918b61ac8297028618b28f8c12d0375479636c91b4a3bb1b748cfc1c1233d42d6039921ca0e70dac8f2408181020522830c29d062a0bea778c14320c218b43c990b50a1523d638c88f512da))) (q (q (ReplayFast.packedGroup 6 0xd4c4f788ff20e6198c1208ed72072270c49f85e304d216c413245e3883601b438c838d23fa1a3c0e68f5d0fde1f2c7b78f3d152d16c6145825b06ea0b1c85c80670262187c77486e91d5912a603687190836286c0368719083647f432986ab0c221af40368719083614fc24d838d1da218548fe86530d561bec41087cf0e3623b4349868d20e6270c49f84a91e8629dc33a860f1351126e2f1841b0b62181424d45b18d5601b48fe838d0ca6483c3028719083616c2334c47706922382302c5e300da1c6420d8a1b20e6181428f806d0e3623b438c838d083647f435585c107321fdc3e49045127e09fc53389b123a22a5a302c5490bc701b438d88ed08d60ffc2a1851f0e3247f4329841b0d5629dc2f186050c2327bc909893e8c0b106c03687190d2a1a4c3469073013a09fc22889830c82299c650833e8bc701b438c841b0e3623b453b813f08d647f4329838d0d7a1aac1d887430c22113c33a8439127e2a5c30a860524261b0c47f89ef0bc6024483990391e861fec0a5827f04163e2406d81f7205235940d28c908c23106c0368719127e183e20d806d0e320ffc8fe8653071a1aac348860511fe3df490989ee8c0b0ec43af88d9104615643ff8a67078e2a5c36185e28beb1d0c1d683af002e018c23680a308a5178e33785e289533c0c2f28911095115f62018543086d140e0428438895b03ec53b44a98e32299a1c6c41b00da47f430686ab0952286c3018a97149214ec1cc86530d1a1b8c372857d14ce11e41c687c30f8e1eb441086fb0cea1ccc28183b1138603f4256457d883601b48fe860d0bfe180c8258a96866f0cdc76b44e18c9610da254c06d083617fc8fe860d1492138453b8603152e149c23d86530d561a34825867514ce1ccc2fb84db076217d441086fb09521f343e2849901ce15f483985b1869627ba2bec9c30e7a39e42d882c713de089c2be44a980da1b1420d84a9149117d6036841b23fa1834524868d0e660ec453386c50f9e12a62ac84a88bcf1dbc7b645b1827620542ac90d10f99138603691fd0836180c27085b10e362a122d8c693147d13862ff868d09c244b22d6c9c30aaf11dc4f744e180da47f4306841b1492155c4e1847713de0ec434784e106a623fc33182411e79138603691fd0c1a106c524853f0ca61aac34984e08aaf01b48fe860d0836292434983b10a7e194c355868d0a06138627086fa8a070d2c40589ee89c320843e789a70bca3c0c2a68a670d8a12a226bc3750671126e4e691fd0ca61aac9098924883b0dbc7de441b8e2201b21fcc55b0aba287a128c253016209421fbc4e111d90d961e0845086b7198c21b432f86ba0cba193ce73195209bc7284313829a42cc120826685bb14742c9851a84ef15242d1423b818a42ca07dc3990ca6106c85786fb02c205cc7038e5b01f5075672b83c71d021e6c0828f90837b124c68640fb88f60e64292849a80db08ec7bc827723fa1aac34981ad0e2629d419384090ac63bfc28e85e50a3e04ec50c839907ee270449e836501f619c40368a6509e6157407e830b0e0636240b490e1105d01b607d823b0e261aac8fe86530d2606b413b8a751dfe147c2b184090a3a04ec1fb89c106b627b449e8145028e3de42f28a19073222fc45d868d23a20fe454a83b1078207dc2f3801f0ff6446c3ef87c50d72125c0e684d500da133207dc23b0e260fdc4e086ab23fa194c34981ad04ee29d477f851f0ac6102428e813b06b627b449e8365028a051c2f28a19064e22fc45d8f79055e1a2423c8a6523a22a540fb83f907620f042f3801f0ff620040de87df0e461e142e086b90ebe0b8416e860503aa03ec189875b0f110fe6349868d1f4613221adc34b06b623ba1fbc23b1ef247f4389827714ea06b434985630bca28641cc8eff0812147409d851f0ca61aac346880b062a27b41a586fb1046206c3fa8f170d720fdc3448331047a24f21fbc1cd06961bec41087c713ca126a193c23b0e2647f43298f790d561a3437f86cd1382202c4f687d112790c9618a837c84ef08ec0d6823b1ef208ec13b83250e262702192c23b0e2608ec49e86710ab63c8c4168f891f4109de11d8713064a09dc83989ec864b08ec334905684ef47f4329823b0b5a1aac13b847b0a4e1c4c1938a1907ee29943658557064a050488c43258fc21c94406882510661bec192870287ef16c454a86c90ab6050c1b0873722310c9e8fe8653047616b4355832714ca46bc1fb432787f21b2c2ab850320823cb419387e287ef08ec8fe86930ace156c1b0871f0e0613543649101152909de7bc823b883a08ec34683f704ee28dc23d85270cee206438489370a9a0db41b789e31fd626ca1fbc3f7083b17d411d91fd0b5a1aac38e860f14ca11e42a984d70c220db41b789ed083a09fa308c23b0cee3a8a307ce47047517d638e8a4688cb484c49e441d852e03f4369868a8833156428143f784761a3413b918914d909de8c7823ba3fa2a6c525823b14f209dc50e813f08c909de90a89f120e648544f891fd149608ec53c895315161af43488f43027e25044e28363153619ac2358277153218541058e6b03ee1fec72c8f890f0218bc7e5427787fe16c433a8a691efa156446c890084771a4c11d8953147e2a2a11dd21513e247f454d864f14961af4355868d143a14ec1cc89531516202c4a089c50476) (ReplayFast.packedGroup 6 0x148c1b789c1127a3f9c2a887288d9b254c04c46299d8234542498ec88a3324f41b18fbd1ece2a546b0809d1f25026636186cd13da14640d6809914ea291c23d855b0a5214143f38fb9069618a2366ca470d9a27040d6809914ea1b0c2ad82c311b223f2366c6c30d9a06b404c8a750ab624f4841882d1f1214640d6809914ea1b0c2ad9119148d1b0e0d6809914ea2a6c3c289ed02861b0c4e08359052e391c8798a65152a24f4240855903ee40543bf875a8d870dbc3614785953606b43c0c36d0d7b15ac82d4519835a026435e4465a0421bea0e9c66f03a50cde82f8f6a857311ec35d82b88303196c1a986fa813302642a18a190cb24084523818108ca27b20c0c099013a060482e8a9a830302642a1809d0a321e044e09021148e286428f88bf11761bf4827818111fa090467d813b066e25f432a83510d8a03ac1498821104a345c3bd874f057605fc0bd81cd010a064c131845f18890cde04c809d117622fc28f85431432291c37e85190f022704827818111fa33ec288850f1e26196403690ef127a07340f081e909ce2a3c50387ef1052420c2ae85f523ae29920c0c3530ebe0234411881b104a1d9c414874f0302039c075897d00da3c3449e81cd046e3bea0c0c17f0302062419b4781948e286445f88bb06d641cc161834112fa45c447e8f9f1255146604c809d06aa416c2078a9a8a2f1b14075808d212a2092207c369127902662b18098866f420c49e40998f022a6c3c480990a3243f428b91150c96122c5238a190a761e6c7d5879913d902663c08a9b0f1222fc3d08a190a821e144dc86370c7e103c04c878f066e3b3c1a8897c8f1f1e3c4f647858f022a6c3d08785148d026650c809911f91e1650c85410f121e644f68147028a1e6c161878511f91e863c08a9b0f123c0c2f280e3148e14fc3cc89ed0f3641cc4be80f51a4d1e6e53289c1021a44423ccc53f0f1f0d2c76747898aba3c0453247858a7a0266046809918791e0620485650a2a1a6473346c38dfa1b6436147698ad21c2a3adc35920391d560b38c268e6f028c14090268e670614659472386c606b42a980fd05a6127c81586770e1a15c453a84810a421c8c04e903e8e4739546c78f271f8e421c1c1471f8cee116a37fc71503591b8e115828e8d93206c3ee902c8d8742ac54d46bd827e29d2355c50509021a2e9008a648d0b0f8c1e44683852a1ad447a41ad835a278c49b8a370d66484c3288a868cff03f421746578de244bc28e461b8d32144c38345f18da244ca197c23d065d17762da85b30c35141e41187f50cad0e2e7de8204869f0d2432d82390f2e209429781410df61a0c19841d386ae3f9c0fb8fe304e906b645188a1035a23cc345850721b2420449b89b303a62a2c1b6833b053e19fc4b5838b069e17c20e9c1ad11e6141c49b908113661a2c33881d3150607dc2ee829f06761a14418876f0fe62a1a2eec507210226cc4b58293126e074c54181f721b2082c3668671035a23cc11b868b0d563f5c17085dd0d0a20c43b78279032e0d3c6dd45dd92d6141c49b908113662a0c0fb90d904161a2c0d685dd11e51aae2838937210226cc0e98a8303ee436410586710d1606b4479882f0d0a17761a78e4a83a724dc33881d30d0a20b439185dc8cd701b439e8203044e0b222eec1ad0d8623ca0e9c5dd14fe141c86c868b035a23cc19d833d0d360a7c320911d03a625aa2eec507210206b445188a10cd60cec14f838ba1b20cec19e86950d360ab431c8641048e17744d4838b003d1a16283836b13663c8c2ae855b14b63bf4536468180da43b2283ca870a0e0db43898a8a82fb05f44af45078d56141c536920123ca26cc0d688f306a61a2c27990f914b5141e2838a8b09fe14bc0d688f306a60db434585451d7117c6541820b0be1141e2ad85068cff29fc88d868b035a23cc4b581f103a70d3c0e98e308c4f074c5a9450782761a2c0d688f30cb60d4c297850710361bec340867f0a0a1c9449b883320d1141e3ee88290a0e141431386850e051a2e34586770d791b0e3af8a368d7b24dc1b1837113651a2e5458369126d195607a9171211506b616181ad14da26cc345896b150e14bc14986b50ca21c4c7b58a8b1042206c1b686c30fba19520d6c1ad14fe16cc54386510e262a2c35e86770f1d1b162a086591ed51b0e36b86d514b6453454146558a5e04fc36185050902480452d41ad8d5606b450986550d791b0e2a6870a8d7b0db47af869b14261a2c4b585411ed6206c3ee9201236a296c20c8a6c835b16ec345896b0de6228c4508a3701d61af434a869b0d4a3f0c7a88f7d035a2a2c3398a87150618541a886011a311af6120866b06711aae5458713150d1a3e81c829f1f5a4214407468b9dae19ae0d6866a8d1301cc00f466b86da2a2a308c6f121a5183e344868506be1e6472145f78bfa472c2fb433780da0a7c8db83368c0b0dbc863411586de04522f1cd13092a3afa2d8c5650e15106e299903c871b0904795406d88360e348fc806c8a1706fc3aa87a0893700d450a441b8836126c036871b146912b624081430a1512a609e85411d49126e8c7838c866f0cdc81c441b8e3201b21c6c41b071a01b438c8a48871b0e3420d806d23fa1aac34987190e3623b424d84a90b8214ec3fb87b91dfe12b2254c49b00da1c641c6841b0d7a12a437c8a1b0696)) (q (ReplayFast.packedGroup 6 0x2b8a414c7c116951eb63d68b7e902f29140fb899e8cd32404472866911d520561f9880a8fdf1fbc0b3815515c1203611a871e901708cc2ee47f395fe2b0c0c58b1c8fdf3fcc57147ed87e617723f4c2250fc91f461bc82fa8f9b00b4322863504ce0794063806a875310ac1d444bf8b6a16dc25f83c88f972d342df8b668f8b29143018a4a8f8716d42dc914121591f068b58b348f6b1c644f8478582d2469c8dd8afc861f1ed48d2830f0f0a0b4c32186a30b6616d430a87a10b962e445e487190f822d2c2ce8597179a14542978a788f83233446488cb0b662a4c3d086430c6a16e408f913f0e82292c2cd8bb1230a0e645e19143143a02dc21d8f5b0eba08645ae47b58f0a16cc2da83150c2a1e843da47b986f616848a1430f8f0a16cc2da87cd061e0c543e247b5a2921f0a3c6c15d173d0c3e3c6830f0f9a16cc2dc915700d207bc3dc478d8d4a1a443c6916f05951e362da85b90d2242b41028223062d0c3e3c287190f961ed418a82af0f9a0b4c3cc8bb11722172c1eb8123061e15dc3c687c109da14fc1cc9073179a28744f88543027a053459947cb8f0a16cc3e547b58b661ed43c287cb8e322a4a3dac7cd0f961a5c35285b30b7207348af8a7d03e20b447ae8bb117220b0c17d82ff0fde1ed41aa88591e2e2bf44ae89d112520acc77c47cd8f421e123dac49315fa216442a91490f691f2e3c285b30b6a1ee43e2d1490c2a1f0e57e87190d711ee63c285b30b6a1854345914b10b221543dad0ad00ca1f923d9c71914951eb6574849316f11e862da87a10c1a1e963008a988f4316cc2da8fcf15251e765ad85bf17591e6e21e83ac8f3316d42d986148f1f4554185478981b646aa3c2c30b0c8a419c4f785b3152216d454b86030c2a0d2c5cf477fa2e62dca396c675078e1cb23adc2b3056a38d22bcc57903591d667d78a488e3f0fc42ee46b9930203ac525458d8d7216342c58ee28d9b1c6c38e830a8d7338842c38e1a8d5726044ba860312f51a2e38c89808beb1c442f2c7130615172e4d38953035915e64768a388abf0fbc7e4453391da06b224ec08502fd122631985ca88ff23b443c447d88d6114a1e1c8690e3221b21e0c4090e3d0ebe33b83ff08b50e9e028805509f90e1e33986d521e908261f283ef08a1078633081e31cfd060601d803f09a5001e299847f08fa153446388c319f615341048a670aa6001c4bf8a490d662a2409d91710a7e0d4407581e1058623fc0c088250e9e05ec0bf81af011a27dc50d41e186a209fc27980fd1989001e8398a6704fe03f454488c7118601b467d90ef0e7a13cc524853f028a24fc789829f08122314460830b09b6001c1a988ff091207a40f086990dc2007c2f283c30bea0e52003cd5d1b0e001c6c281f50b3646ec2ce8d83198a350c05b80e90eb1082681588c3118e15347818a1b0a820824036897f06a21b14524882501d61d3c1c3827f06d60b0c1a088ff027641ba1c3c06d12fe1b14410877b18361aaa104cf030aee120c24f88c3118e13fc2a6849d04fe10248e88efd1342157c0a281470fd21e74104801d070e0f041ca83a7075d15b634d8fa6874f29243598a97143619642a0849f127e082c1d3835306a223fc77b897e874f07dc37d8e4d10460ed43ff83d31edd082646388c314922a5c50d801f074e0aac185893f136207dc5488e890cc223fc2bc8353011a305439e82090452176a24ec48306d63c2c8cd834088ff14cc4f7847d8e221aaa0e7c7110615021e07586c5104a1d3c0bf8087011605ec41087c710461fd435986590732483c35c89bd093a086c1ef81cf08fa11fc09088168a9f198c7d445338a9e14cc4f085531c8e274a299c54f0a66153433b8409139e38ec4b18e670c3627a4185856d0d1a1b648ff827f0036272c48c89b113ce3edc744846d08a115b633b861b139e19dc8ff89cb06de38ec6bd891904fe27a418589d309e626c407e89e70cc2238c7cf808d06a62fba2a7c36d0a6512267bf86f100da1aa42449103003d14ce2a6905a89bf034c81d41db807e076a232c36706d22452207c5510aaa29e2185c09903661b34185868b13da0db445d88bf0d1627b42328a7506821aac04c870b24021b64532854f13810c2e2328a750ae22a6c207830b0d1627b404e846514ea15b453280990aee291c26884df0a663b62185ca9b0d1627b404e875b0276119453a836b127a2704338830b0ada29923adc8bb08ca29d445f868b1dda27b2391ceb9186605cc68d46ab88ca29d404c85550aa62a6c53286d723111a2e28c86cc8a9f15dc24f80fd09be13cc2688d9c8a3324f472385190f263f5c2328a7514ca462436c86d513822a540fb875a8a33119453a851912da270228cc46514ea1fb409d896288cb1b34232836d0efe27b2232c6cd013215dc28c8a6508ca27b47de8f63152a270449e81f70e45119653284810a9e1c9441287e71f721f8436680990a4605041a5834f11fa3ef454a85af0d9e119481086250ca620347798a8f052a270439a897c8a33153c3f38fb90a3227b40a0834b065e24f228cc6cd0dae22fc45d851912fa01b449d45198a9e1c9441286cd0132148c4af88fd1ec63d7c28c89c08a9f1b3404c878513da0db4355854f0d151aae366878513da0db409f86cd0132148c35547858d9a026429181410efe48048ad8a648eff0d2c0a086cd0132) (ReplayFast.packedGroup 6 0x3fc3d483ef07c60fc45d58ba7176212942f083ba83f702e405b877f16f103fe5b38005161a04444728023006a1d140ff872b0d2e1a9434e85b50d2203fc5d5916307262e9c0fd90c481ff2d9c0028b0d0222239401180350e8a07fc395813701fe127c4518baf0b2a13d207fc0d1022203fc0fdc2db17420dd40fd8b7883ff2c341e581bf101a2ec41e98ba7088a11245d781a515a106fe2d985b5037d00160028ba103fe0dd45bc41ff800a2e840ff81fb816a07ea0ffcb67042200145d0803500460ba40ff872a85d316cc2da83cb11c107fe08c81fb86ee2cfa0dfc619230900161aa8005037e0da40f841bf8d2e18ec384400596ce1dcc0fe8b79042200145d480b90cfa0a1a002cb670c760d5409481bf0d2e16cc2da870903e21c045d7800517620fc430c40058f9a1d8c3d48445174e17840fd8005243507f61bd81f9967e05a45ca41bf96ce1a5c31d83cf05d22e8438782e917420b4c3b185b30b6a06fc08c811d167e2eac25b91c3174e004c0fc8bb107e618620fcc1ff21b62b420dfc2e917420b4c3b180230b6616e447281f917621f343e881fd037e2d540168a7d045a07b476b8b9506522b4405580a711dd0ca601d85b50f122ca4194881713d107f687181fd15a2205e2f0844d174d07e646982e9174204a401d82d3006a1d8c11a88f316aa06fc87181f915a209b40518b79001201c48f18ab10796205c39548f3846a16cc2dc802d00d61c7c1e58ba90e5602cc05c88ef95621d745bc48e58b6616e4107821116aa2de43ae87b91561234e2d985b500c6239410a88d291cb029403180350b6616d439588e18f9a234e30c8bb0879f0b4c5b380350e8a008c34b86a5161a0c0c08880d101fe0dd45bc821111462ebc1e7837715a2062c59f43cf86ee2cfc05a872b08962ea422683ce9147127c2da85b70946129c5d59023174d1f4601a82150e551ee60b98b948eff0dec59f41f38f721dfc18281f30d2e1a943cc87d1176216cc2da89bf1093189c4dd483396aa0c14352869115e20b3415a8944902f02cc0538ba915a200e40e143cf879e2e9a409c071014a028a3e6c3cb11460f4c25f8ba68f730b541bc8ba08f1b1a9434882cb21511dfe3bf880b07e61ba45d5478580e2448a3bfc6e717611bb61aa86ec8e1f2ebc376c70f0e0207c2361c0a9016a2b2a313c6030c020c2a187c6270306061456041f183e20c3c361835906c62472361c1f106aa1914352833883e307c4187c30f138a1c644e146698b6a16e411282068c4f2c040cb8ac48b0f00ac2dc85b700f2035400f45578ca2194c54844d782861544290900e89570d441a5894c83e307c4105431396422bfc16c8b24841724fc38c894083e316d42dc830f04160c4c32286a50c6a12ac0f884d716be2d8c1c2833f0aae099c0618587026a06ec2ce86f916dd161e1898b610d4a191419f85870d222db437488cf130244f47c5455786262d840768aa9049e05cc57391bb16da1ba448044d783e212ac0fb85b5061e20cc18986450d4a0e1419f911709ae2dd41378ace89af0c4c35285b50d220d441a9897b11f60b240f28d5e83e312ac189830f0c8a1a942da84d7106607dc0f88379067e19a431385568cd32e1c59d8169232e44f457546278b6a1a94322833f06260c3c34882d9061225ec7c584df227a2c24580816d1541135e2da85b9061e082c32286a516ca0de45b1833f166e117c564818b160a05a426f8ae68957135c2da85b9061e082c2558b65061e0dca2c3c2af1772462a0f8c5b50b662a3432286a50b722dc47af897b11f607c431344d78b6a0c3c26b855708ee205a26bc5b50b720c3c105832306e62d92255c9e903ee2472189c79909562e7c18984d706f61e145a544d78f3212ac5cf863506261354182830f0c8a16cc2da8b850b0e0c742e584d704ca07343348a9106161ac47ae87df1026270c82a86ec8cd318d43228265026e1a5c35191430f720fbc2cd85950f9a060481a44d78b6616e40f68b5d0496135c47f45878f3212ac5c28b9f061e21e45b986350c8a16d453e8b5d04ca092c47d88e103ee234a2abca99138a07dc4a044d78e322402189c799061e21e42558b730b6a0c4c54b89c303ee24fa189c5570956135c2e58799061e21e45b986450d4a18d42da8b9f06720cfc4198375170a0c4c53e8f9d16ba0994140824b0efe234a189c6a50c8a0ce41ba833f0c76190c31a8691063e46dc18e88491b1611cc13380c70625135e3cc84ab0c8a1a9426b91428aaf1e642558bc9061e21e45b986691762455c033806907960fa41908bc3055e161c3c68b5d004a2e7c2ab914306f62d2c09080b706a6126a2abc9c30d86155c524478d89561e648bd8afd173e1e340b4817302ee2ccc5a58abd179a01cc91046698f3212ac5e4866922f62bf424988318f662922334c79909562f243228635106204bc334826506f642e48d38b4a9177245c1ac891c8cd31e64255830f173e0d4c33448b791762eca3d0c8b7168112ae3d085b30b6a0c2c2558a9687bb23941ef83dd177923968518bc8917f16cc2db914e91772f0c2f08b6a916f2cdc2f08b4a91470f641ef8baa90f316d42dc912690db2e9c2df8b5690d32d642498ae490bf2ac455b8493153d212632286a50b6616e43488f9b067d20ce42f88b703ee2122418cb9f0d4a1a44167909115fa124c4ae482fa2ba))))) (q (q (q (ReplayFast.packedGroup 6 0xde583850108962c8c0c48b82800b00143a080050b6616dc17b8005057e16cc2db917f009a020c10a81ed006e0264175804d041a1f92175c2eb22ee2c140c18b210316117c56442eb8e5e2b9c0b38aa883db013401b809922f604bc7f090b910f20bac406917b1fc221e4175821b1606060c58f404d806e001415f80990b6616dc02681ed22fe04bc55b90b902aa2cb20f6c04d000a0afc2d985b715ee0eb4218879b156d013600282bf117e02640d79151000a16cc2db83e9057e001445f83dd006e1a240f6809902420c1400288bf0b6616dc8ab83ad00ce10c48c083a9009a1ec42308ab502aa059c3e643a98046009401083a9153d07b6470872f22c9020e0f68083157907b60028619057d00de00282bf0b6616dc0f684f5006e45fc55e4037800a0afc0f684f5013220cc45f83dd0b6616dc1d68743082210c45598ab7156a2ab401b86eb0b1202dc44a916f153e008c47e4895956600dc55b86970d46133c55084a5112a011a0f6c6450b6618d42da85b9041a245c110821b042a2d3c5b08f4103d9245e10685b50b722e4410e821304322e145b98b5d040e1e348b787c289eb13d4041c099000a059c0aa8afd01062cca27ac4f5013220cc00282bf117e0f743cd8099015e008400285b302aa1d0c45f85b30b6e455c1d6806708221f3447e803722ca45bc57948fd809a1ec491247cd95ea42e4595479b82ce026227ac099000a0afc45f84f502ce45d2344c689000913d604c8005057e22fc8ab8067217205548d442bf800a13d415f43bb846a3bba1d4caa722f62ab215fc0050b6616dc31a82bf0c861e6a15fc005057e455c02a85b30e860eec1d48099005e44fc3e688fd12232cbc0a98af891fb05640b58ae08f9b1a8c34b8501099e23f4511853f0f9923f64798adf02d6234a479cbc502d62bda15fc2bf217223ca477c8ef02b2055c5ce48fb8eba0b22479c099000a0ea41dd88f302b21f32479c09911df2cbc0b88b26857f0afc00243bb87760012472c0b5015e2aaa089c12102262c4a470c037006a2da2469c70f176d228e38c8a349067048408f8b8c902f02dc8d1480d9666060c58d47bd979246c45dd478594a2268c4ea814106251dfe2d985b91f8207ba1f6c5b512e61ef4313860d12ed0fa620883ac81330fb400283e909ea0262233c67b0dce0c2a1f4c00508ce00143c283e90c76190c2d985930e8611421f4c7410b6616dc1f482f70efd0fa605e919907d11f4633c914287d318d432183e88f9b2efc5e6877317891ef62da897912e507e60fc81ac8f73049c0dd478589ea00123bfcadd15ae2b543b9c6790ec71b9418547458d2e18ec1bc870885d31664174472f85d621e21f4c43d07d11c3e5e284a5162902663a080988ddb2c74552816116791a262d9874286531a8c34b84cf176e0ca45e24657823a3f9230cc5b30b6e45fa1f4c5b30b6e0eb21d4c5b30b6e0fa41d445879632161c25084a3161d161e5da84a71625152e09390768a0300ec06d80fe87db00141f684f587d2455a25bcae3168e05d455243ed800a16cc3a183ec88cf3e548ab43ed8c8618ec7bb43bb8b6616dc17b4099a2ae0fb45a58b451686454404c408381aa020a194cbcd162a1b9425290c88107455c03380f0800b020c5d6800515e20ca406a8b2902ca2e52194c00515e245bc58690d706522cfa041c00515e245bc2338b2901060eec59f8593175e066c586446787762cfc002874715e1026637286790131044634b86a3007600fc26740d980724162069c3ef09e9020e0028af107762cfc09680d3022203642868b290376030c05e808315a2065c58643d3818606ea06cc00515e20eec59f81110c8603621ddc00515e245bc1dd43cf885a152a1ddcb0d06530014578818303162ca40f98ad085d304b427541fd87de464a0fcc5b30b6a29ea088c1f90a5e04420fdd0cf0125044608881f98a8a2eb2088c539012d034e0888bad03f22ca406981631561034e5d78111175a07e459485010c861a8c28a800515e200ac34b86350b7216dc0fd803900e202ec00f843701a62c3445181fd03ff112426941fd8a7229320fdc1f916522ebc0cf8ad083f3190c35181110a2a001457881f915623fd489e41f982222eb40028af10e8e05bc59f41f38072161a0dfc5b50b6e1a12088c00515e2044459f81bf0e8e2ca20dfc6970d461a94348813b0cae1512041c12d005600ec0698083017a06ea088cbaf022206245944111800a2bc4015818f03262c34568803b0f1100160fc81f302222de40028b89037e2eb40bb8b9483e71ee455880c3000a2e2407386a50b6616e43488fc103761f94093813516ce0b2c58690ad175607bc16c86e9106506fe2cf859d17522eac33e86e9061504460028b890b6a16e40fc81f322822d9a07fc5b90b6e00a43444005800a03fc59f4005800a032c1bb8ba1213e1a5c31d85990dda2eba07fc0ff000a059c0b58ab109662eb207fcb2902ba2e52002c1fd16f203fc5b38023006a00143ab81bf042207ec59f81191752044433e872f0f7a456423341fb83fa2de407f8b6706ee2e84136864517521a945ca83390cfa0d2c48c41bf975216cc2dc80b9015a02cc5bc8ad115621d743c28b9516aa09245104111879606fa002c00501ff089c3f2400580462d9c01a8005161a044447281ff0e5603fc0fd8ba881ff2d9c0028b0d03fe) (q (ReplayFast.packedGroup 6 0xa601485b90b6e0362001c08f016202a405780b322c606fc0018b7b160e02c45bf84a5006e2ce405291f1016200141cb87ad011627d2001c0b3015e458c0df808f014e00dc0528005072e16cc2da804d036a000c169866906f62c045628b4516961e845a084a514ba1f04140917b0fdd000e3f481b5016601340579163037e00dc0208045008600140f6837b168a2cdc3d08b41071212941dc82e70f5e000c8df41ed836a00dc1bd8b00836b02cc05780a9009a455436681ac824b049400283970b660b645b48b730f9612943758a5e825f00142d9886909260fdc57e8adf0b7e297a092cb8d05b22db2041c0050b6616d40418869025e42840928bc881071a9434882cd0b6616d44cc899b1286020c8a5412f800a124c1fb8adf134502ce05780a9011e02c4059803716862df41bd8b8b177a1d140f886e90dfd02be04780b1016600dc0578b4316fa0dec0da83e5011e02cc05780b116fa1fa45b58b110b662e2c3e182d910162f0c09786e7109106d604780b3015e00dc5a180b116fa0dec40a808f016202cc5be87e9116e04be04780b301622df43f48b6b162200141cb86430c6a10ec2da8b8b0f860b640458990824b16fc4db40af8152029421483ef011e02c40538037014a00141cb85b30b6a2b1459c8039089201343f48b370f4202bc390802d1052229a057cb4b160216d459d87c305b21b9c4df40a9811e02c405380b3006e00141cb86430c6a16d405480af024a16840df859b0b2a2c0459c8b41168e2d2402687e9094e105c3d0843f1409049605880b3006e1a5c31d8b4316fa165c5e0870703e21c041bc8ba2815f02bc34b86a30b4216540ff8ac4815f1a5c31d8b430b2e02da054c6970d4602a42b384cc8153023c0588037000a02a4092846b036a04bc58085990b3e161c0578b14836b00142da8b4516fe16642cf804d0fd2161c5e290a1082e2812097c5770162029c01b8041008a00142d985b5025e2ce45a0804d0fd20e2425287a10772281452e87a707321f4c272412f800a1a5c31d86430d4616642cf85870e0e14540f880af17962b6400283f9025e124c0f98af8825f00140cd83f9091e2cba092c0a9011e02cc01b8005072e18ec321863508762d0c5888bb3177a1294092859308a104965de8005177e02be20b848f13e502a604780a7016600142da85b7037e110c5888ad5177a2f0c2268bc10946066c59581f315ea124c51140998b4202ba047c08f1566026405480d38d2e18ec05bc707016b17d40f840a9806e2a942cc80a8815f458c0df4099811e2acc04c8abb015e06fc05440af811e2acc04c8abb22a6458c054c44d156a02b454e4099811e2acc01b8aa5014a1a5c351854d013210a426640998d2e1a9434e85b50d223e541c9408f9542023c04c80a9034a2a72054c037222e2a9204cc19b1545023e047800507122a8401b8aa500820e5c55d8099156a02e455587e9155202bc05485770b26165c55c885f156e104c252839a815f2a7c5508005072e1a943488133026a1e3455687c310be2a9c16682b5231902a601b8aa5014a06ea04ccabb0132112c54e40999576023c54f8005154200dc55283970c8618d405680ab156a2aac2cc804d157a026405780a9087e2ae405a85bf154e0dec3c640b5800a12542d98a330a6e27e2057c04d157a2a7c3528691026604d48b1878d155a0b3455b82a9154d02a601b8aa5014a471a04cc0ad156a2aec01b8aa50b32127c2528ab7026a034a047caa1006e2a94096808f093e129c2528abb156e165c04c8a9d015a034c55a4099893e00dc55280a50c861a8c0f980b5156a026405c851b15561d142ba408f800a0e2455083970c8618d4047843b156a02b454e81f3154602a40cd8aba815302e455587e9155200dc5528aa100820294002809915720fd42098ab70b2e0dec55687c30b060b644c74099825a471a047c037154a026404783b10c76190c2a6845a813300dc5528aa103e62a8c0cd808f85d22aea01bc0af0152023c8c08a9d006e026455040b588922acc24f84a7094a2aec55b859507de43a204cc44b031e2aea01bc0af011e00dc8c0804d157a02a454e87e91552112455985e1016a00e43c48098816b00142d985b5005a229c2df8aa6813302bc04780a9153a4604551844b03122aea047c08f1026205a047c0a91026026401b85b90b661d7456380290c76190c22d80b50f4600a440985b9006e16cc3ae80a9158e026405a803b15a600140268add0b7e011405286a50d222b5c05b808f15920894397806b159a049422c8abe811f00141c485bf011e1ea43ab876123720e7c157849310b22afa05bc46d0152204c01b804d15ba06d40fc40b581522b4c0028037009a2b742df86970d4616cc56080b507de11b456b84cf094a06d452a40b581522b040028389006e013456e85bf008a02942d985b5016a2b5c8b184a5076a297444687a90bc21d84564839f0cd2089424987c300d604bc55f40b581522b0400285bf006e010c05285b30b6a02d4564808f0bc21ebc45487650e4242c456640b5807a19a439087c2813302a44098445013202a401b8813000a013456e85b90b661d7456385bf07c612fc56b8add000a02d4249916f157d02d62d985b513d628f204ccadb031e2b02041c005072e21b42f087ca809b0fc44054037816a1b0c47280b716fa00dc0c7844b1705) (ReplayFast.packedGroup 6 0x1a0a1eec6a70ad90f3e012849a87831b2c7f7432d8d66484a17fc6d30659091632482fe80ff01fc12240298dae00a21dcc45d0fa10ede338860e841f083c285435786ae17c2057c56f015d0ed636b8768822b1b6408a43b1890a475a1d6c57107810ea60368f8a873f01b41db431780da0c5a167c06d059d0b2e03682ca873b01b435f439b80da1faa1b8c35d1de10cbe14e8f4a865b12047a943298d6624e2189c01d1f890bfe31c8f2e85ef1b6c88542f380da43ba178c6bb20c90bae29f89bc85cf00241f982331fa50b9603691c485bf096c2bd42cd86963e3206fc30305f6037c7b842c98012466c3fe42c5827a0cba154c18518c108461378cba812708447a78092848b002412284ba854f0bc4354429180da0b32094c12909860b94083810b098e437a106c0091d3d00ae2a0802a83f317b404a825f23a507b603180610c3902b617c82a705f9029635686b51039022e68e8c47034a331a02ec1310115016e00b909a805f01b4164402d801200ec7ee402b8a5e2842006c6b30a4e3c6c7e5400980120034148806d236d003600480a5001a1ac4329802d005e00ac41d823d00b60b12015c02b005e00b400686b10ca6016c37d881b0e323c5c7f3884280b70d2c01640598c661904134402b805e00b401583050012029400686b10ca617d4465884510ae08f41ab88f5069220e418590a71cda0dd47de88b2805f1be401782a90e3614c4441402f8012029401788570e322142017c02d00560c142fa802f1196211487983570be222ca017c02d0012029402c85f508ee20fc01790f3015900be01684770d8e00ac182800d06ae3c9443e402d80560c1400480a5001a01642fa886f107a213c43586c70e36219487989e906c63c92015c009005600b4163400d801a0024036802d005e016c02e80a503da1c6438e88ad035a176c879861c83db003402c820c801b17d4006405983f2002202bc27d1e7500262fa8009001b230c38c88ca8013002400688448013003400482eb04f609f48538838801b1c64004c2f30616210c17582e700b2015c004800d00b6028c831820310a20c8414983090d8e0bdc1b68867068a41c4899879305be07b217bcc9f04de3902179c8430cee0d8c1ae885106e2219a175c2e705d60d54179884306de0db4428886720320d140e988af0daa399c44f84d72312226a179c2f30e3a1c6473381ac85e70bac1aa82e70d6a00ac006802d005e016c02e868d0daa1b64102861d0bb61c644228857116622b414981f71cda39c43138cf485d719dc175856b0e190bae36682a885d31c6c18542e790961c6442642c586ba23d215fc6d906de1c22154c47f1141074e11e81d2841b219c28c885108ee2202021c0431d360adc68540438562010a0ffc0eb100907e6015802d00da3c320f6c00d112246cc45741b58dd21b9c774412f80663b7a092c19f032e354207fcc890336314206cc58f0e0d03561968504816f33948848db281672f8466f815519a502be36b90a4815b217444288cb08ee21ba054c6df00da0a7430840a7827a47a473140a580da0a748db40998b7e11041ce409787c242da049c26f0505022e847806d23c1020e112837905f1013636c8e66808b095c73e4043856a3462014c36f0ed1000e3cc800300522c6c020c6cd03f1000e01b802916021e6458d8003013216642cf85a122c6161c58a853f1445000e0148003006e2c043cc8b1b000a0e5c3218635162202b456080bb086e16743b98b12805301040148045008602642cc859f0b42161c3cc86a30d2e133c8aa8a270a7e0ca2021c0030052022c2f6842d0e92013402180a5012618ec162808e809b000c014808b0bda10b405280930026033c02280410b6616e43ae804d0f8619a4214916321ae06fc041812506262e3c0af8aea81170104052842901160114014804100061a942d985b90d22458c0df806f178a2edc38780970eba01341648bcd148604bc51140978082011405286350c8a0994352869123e20b2c3bf408f8a7214bc04b408b80520f3c0014045808200a402286970c76166405b4045814a427a021cb8101562b62014c04100060294021808f008a022c00283970d4619143528635005202ec072909f06ee15f419c814c811f029400283970c861a8c31a8437017642cc28d91cd177e02b456c40458086010400186970c761a942d985b90d2201143ae82cd011e16742c9870703e22bb40548379014d02a6388895a814f1a5c31d870703e200141cb8aef0e022bec5e3408f808202940dd8045008204d43a2879903e245542f24045800602948cc80448087010435286910086290c16480030082010c04780d5014a004c0498a43207218d43218005072e025421b812d0d2e1a8c35285b30b6a16e43ae81e50fca0bfc0dd82dd0b3a164c266861522aa0c2c3c287d1213a2ef2047c12d0d4a16cc2dc8691005203cc47d80448087010400180430052022e1bd8045a3222b2c0568b7c808745ec0208003014a1914009837b101101060018037008600dc00180410116004c1798b47008a2c72045c037163a000c014830e8083000c01b8005072e16cc2da85b900822d0c04580ff005200f401f8ac501562ce43ae804d10521e84454408b806e01045a1800301aa12cc0458b468083000c01b804081172b8c0bb8b3c808b059459e40439686010605688131589))) (q (q (ReplayFast.packedGroup 6 0x21b60ad815f02ba30b237fcc770dfe3792435ccd902e6300a434c66304cd1bfe1398dbc85530aa443481850dfd21a6638818318b9219e42e8d3518e2068c6ef485d90ce217462e4867833a065c6c647858f0a19ec0cb8d9890cb12041b8480ba2fa117480247af82aa202c7064789802e408a3b4c67d0f111d060ab81531a311b0e3b4867b0d8513ee33d8d9888d311a427d46bf8e8219ec35f44b5896a19f43d7485f992e19ec65a47af8cf23a3225ace830cf63b92154cd4b1906065c6d740b7896a02da07cc7af01f20aa47fb485d833232ba1dcd143077219ec5be48579a3e30dc0ad8de88e87387c3a148519be2060c6d0484f82d605c40ac8cd28ff319dc37783e500f6028c31b80170412408c3fc484d80f6028c31b801720f520766a781a3190d204e40e881317ba05b467b481d9bf630140b98cda8dd71bac40e8c6490973d1c7c0481382ce05a460b480d9da637740cf8cac82ab20344098c2d02aa376240ac16502f22fda406c15702e220323e9c8150fa521266ee8d1902b630c2422c6350c8610da421c6350c8610fa1f5c3eb0afa0532072c6a50d46039241fc15d1b6520f626782ca9077354c713819b1b6d20e68598fb3239920ce2108456905319dc10487ca903b063c65e481780c6017c27c406587e6187403284f88f5f03e469b420583820812358c7af031e060c6e344b59006335c0aa8be681671ac405984b5226e333a40ad04d1862059c68c481382de05645fd480d82da3002405cc0f02c236ca3fecbf502ce332a3fcc677218244ea27bce85192e06946b5411f823e13da3f7c01503dd193612b825f0c991fae31b90168fd318cc8f747e58fd61f943f48bdb02f233923f5c7eb02da05a40b88be68fd7369c0b5816f17c11fa60bb8923181d1f96604892319bd1f4e7088ce902e6304a21ec66308791e166e18785192d1f466b98e9105b638fa306c9710c1a25ba15ac7d30fa2344415a8e328fa71f4415982b119dd010e0218e368fa338bc68282b71d25054600a81508f9b0fcc7d240218046009c0108be48f53489c85e87a885c70b8c3f286a88f970f2489d420f85b2083a3d8c7b1030606246d247b19a76063c6fa43e588a60f943d8476585ae0b6c722415180320542270c765190510c631c84e0815b1b6405640e581ca10c23e0c193189d1ec633b845708a6101c1e447af9a5a06246b747a98b721aa22b6c24b0ad91e9e01e822500d51e8e0188c608ef312043bc479b8f3637040d18d2c8f3706740cb8d6887bf08841ef460f8072183a3c6c1e5063a0b1a3c4c6791ae11e160cb8d6a8eff08ac11882c68ee7325c33c8c9a8ed3307433c8c188ecb352c0d28e1c8eab062c0c78c988e8737f433c8e008e8333f433c8cf88e5f31ec69f81a51bfd1cb63698f60878b1c6438e81ac872b17d438c88ce85430a8415184cf078a0e52390c21d023623c4141470f8c3a0e1c03543e1807e0f8403546ff831634d2375c1930316369236bc193031633321efc3df23291b2e136827118851316262810c8d8719f461c46bf8cfa348235dc37b005e1d7412d8015242d15d637786f10ae910ee31a864308750a9e42c806d054d1ade15982b71c590c1e10c83068a6714cc51a46b1816605b43fc469f98fe36ac0cb8d42896b05740b08bda81673fb405942a7896a0a9a092c0ff024a060c0c48c6281ff1a7c09280fe8d3f319c69581a51b691a2635d9078880b10147be420d8266032c106468389021564282465d8b66198432646498c9619042b28f1e8c6309fc184830a824b0614092461980ca480a30bccc919c6062c62440f981f23fdc0c1818b18e50d1e2d78667068d183e05f806a883700f4114806a836706cc20d813f21961f9a305c17302da339a060c0c105011826237846d00d517c631b8633007200fc22d45898d6e1aec4ba44c98992382c60544c98b1205a426445c38d6e170a2f6cc2f1a2e059c70745e580c601a414741a7834e34c22edc5db0cfa19ec6f545db9b8619e46e445bf8cf63a121a3c3470b7d17361b1835d06d226221b3c91d06ce24322e2cd39031631d22dfc2390cba18c22dbc36912050e461a583908b2b38c474882b51a1916263aa8d0c8adf07dc3378363047a0a5c3058f048adb23e438c88f68abf0db41da44c999c205b45f1446980ce3e621e3c231045a098a0eac1d5005e0a841014049a3a60122100c67d017211a20eac29d005d0416115802e8013412c396822904020f1c36e867521ea07542648e57020a04ac221800908b514de03981488a57194c29583908a63031414742c586960b12295cfdf004a009c35885c4801300242af41db8012076a1a0c0090681075600481d48a370024904451980122e6a285c00919f50f1600483c488e7002423944f580123d5a273c0091e91139600485cc899f002429544c78012139a261c0090e4112fe0049112838700240e144bb801244fa24dc0091cc11216004860888ff002471544618012400a22ec0091cc911660048fc288930024776444380123e42220c0091f0910160048404886300247bf44178012185a209c0091e710fe60048f30803f002400f406b801201aa1e0c67107810e46358839087ef1a8c34c869f0d26295a102c67304090fd600483ef1f7505f61a8817c81f71adc07d432f80da0cba10dc3631e65026610d809887e323b445143e9868a) (ReplayFast.packedGroup 6 0x56c6174045818a011421248a782b634520e4c6d905f20bf40e4838a914733dc60b815b1b7d122e8b880f509163c22450c715114105f6046817c8b1b0d2c2c648a18e36260244fc1731d95226e1a8834b120522561a9835111b9224625084a71b09140e281830a9107308c441816f02b22fe2441cda902c6301a357d0b30d5e205c2d445038eb220120bfc821104a1f1c3a7868902fe0e5c28146c98d921b12440c759100a292243cc35106a6235a437d11f184d1ad635a8980841f361c74b8e51041e38d242fc711141121767628ec309463602428c71914d1213e34586511ed5213653b871914f120fe1a8834b128d18ae25184a11b290816102829081131ad41a886fb0112206c31590ba86073f6c181483b9076055c0ae8ce8907733640b48db68e8337743a08e10907324445a34835a3062cf240ec34b0ca21acc37d460b81d61afa2f6c5ed0c1630440b48be88c8f0a5c5bb463d8c7a191c22b48199b9e34340ad8c26901b307c67f815b1b95109e35f84270d85100e37886370c7e100c80f4803894612846a4441b87ce472420d443b800a0e5c21d474d8e9a32c46c781971bc11d363a68c730332318202dc3a900b620f23fcc005072e210a3bbc7f90fe6066463142858eee0a123fcc19d0fe732cc6f181971b211f5e14084528e670a7416541919cea32ac1378e52830f06440c387328323378c0c88c748fab06140c18c568f9b1b5c6264629996636440c58e1489eb13d416545e38bc618a23e0c16d17e91ec63a58384831b063440e8e128f3730240b18daa8bc7178c24784911a1d0d3646d88e3069a25222d6c5ad06151abe06390b289f7018c357436186c213ea1efc12307bd0c6e18d831900d516361a988d48b17162c5e245838b0616323c2c71103591dce11f801e8b07160c2c2857f1c3116b62d68a48824b01b424181248a571c4423b8a4886c30d8429546cb8d9633cc1378c468d63283c35847699b4243dc6f8474d833a068c69b47399a5e31ac0c58da8831b1ce40c6818b19611ce66c7819118c119b601c803f08a5171600a905285e30a4c1784337852a05ec3a687511e2e209c19b452b86d2246227dc9ef06ba24fa269cd7909a636840c58cb889ef067c64042a18f361ce2092c2a10fa903fe09280ff0b8a063c3e0442782b6176a203c4010b7e101c27b86790ee5101e33e87b088031da427d43f187e206b206fc6a701bd03ee29380fa85ef109c849400980120bda092c13b02490c1e08d830681070c6404141f9818607e2096c12d07a5088e200866c840b088c10243b1880e0ec2043c52b010d024e01a80928e733254629819918d10d9e1b4836106cd134e0c7819318c10e3e1c7920509a51ac62298fe90c8618ec22b45d585ae0b546b145bf9d1e16fc773454f8176153c3a444bba24a35d417d446988d212ec2ea8ce502ae335a2eac84f02ca333a25dc4690fe605a441f446988d2337c4278d1488d31fcc70681531bb110b625d8b4a816f02dc401842d17ee05d4667442d82c6057c5ed440b98962f5c0ad8c7287cb057c43741c7802a071c40442099e1e39f419e4065910238ec03281310cee205c2ea84f907ca082420580a285830b044288189031e34da160cdb31a9e066c71242a9845a44aa0fcd16d21ad019603288810e71019635888811c760b040fc8469085a437403282a920ba05342a184d088d307e435888811c76220c86e83e4886f0fcc41541f98582220421b86b10f0a031416088810dde206433b84690d2e07e42d3446990321a5c71d84690ff11e1616086b121ba220471d883a886f47542d384d085830b0444083790e1a18fc31987d70d6204d4846859d0f0a254421b478586f23d9c38586990e1a18fc2ce8515029a4374061917d05ce20e4406885d1bd10b063e686b1110242342ce878500e641740a6814908060b023c2c8811c7601943eb87850d611f364408e3b0d62030c04a908900ea20d43e690eb0c2920d635880c3216622043eb8785a1ba1e123b9c67d1d1e1dcc0d28d70901b19e44068d2902ba37ca3c4c6bf096a057c2ed46b191021ce435888811c76134440b8835014619dc3c48e8a906b20d4268859b0b3a2204448483591021ac42688835026a1f5c43c483588d6169a3d8c1a510bd1ac644086b10e73181480646b1910238ec44a86b10e72117c05947399102206482d86b106ea38ec44a836d0d320f9444188351f9a053437580f90e721b9c01546b1910238ec44a884d08d211bc44d828100ca1ac433d87b09137220471d88951077019441d484d910238ec40c86970cee1bbc1f2881710991fe678c87f8912b19dc3eb83e5017a028c00b840b20f5224671d80650dd619e4270488d8d861afc0ba84b490771cbc33d86eb8dd6322a3d8c7b1107511a61f784688eab1d5438547858bb6185c3c2885e91070fbc2cd84688eab1c3434d90748e5f1cbc3aa8f831add1ff67fc88831af2063c3fe48839106064c0c7816b187d220e5f68175197d185e33c867d1d1e35c40d28c9a855303fc15486790f61138630b84e102ce220a358c6b11a9922163318f3f0299220e5f9818b17a91d0e441874289f713ec6b548838d86059c35f48818ad6134243ec6790cfa39da3f7c6610fdd0aae155801e90f3254421a47f382ee213c0af8daa861f0c3c3f94803900602dc0ac816f17b121be0ba817717f5)) (q (ReplayFast.packedGroup 6 0x1a942d986350b6a16e42d4850d02d21d742bd82cf04921e641dc8aed1e820fb42c28116877315ec35283751ebe05320b4c005072e16cc2da86150772162c2db85750f5a07ac5cc816915ed16de2d985b51475162e2da85b30c2a2e7c2c2cb4b02d22bf22bfc50d0a9115b62d985b50c2a0ee43c7449580a2013c0dd44298b3a10a20ebc1d70009084e1098221042a2d82109cb9104262dca247c6450c6a099400283970b662e745c08bcd16b61e742b643cf879e2d142bf8b46879f16142c541d7891e125457b4047800a009c7f0872b008e1d5c5ac8b6d03ae2f2208bcb51079e2d8a089c113022d0f5600283d507ae2ef22c1d19d230d15d60028397105d02663ab8761013115ce4798b44822f2d1408b8b00806b00d40198b048a8f20d48c18b1d02ba2b8a29acaaf0dd911d602a804f08e9135e06d8536896f29ec0d644258022109221fcc4102e62f3a219c5e1111d109e02a80530bb9109602880f0884717ac30a434da01609fa186c71511d90c0e1e2827e850f08741438fd906190c0636683f08543032414741858e72061463e81971a8106160c2818318a9097e8bc8aa5167a05cc571425786060bf210cd145096d068e6c381a3195107ae33d876282c7032c3748e9a81971b9c3728e94816f08648e040b380ce01a419040ad8d2a44d40e240a19a62062c636405f8956017c44d4045808a15c42e5407b994635f40cb8dce80eb0f945f0816319a5017e1af83510b6d011602f804506f605348a480a0808b01ec02f80c90f723f042e580451f7a02b405b80b3029a01d440c864d19aa05cc5fe40b780be01ec0648fc1051e01ec02f85cb0e8a19dc2b9825e8167017c03d80c923e101ee1bf804580be01ec0a6809b06f2172c3778705008901ee02f8379029a01ec2ea805f06f2095c86e85cb0dde1c148478859029a151405980f9061e0c0429a40b3829a160c0d687190ae9026e1bc80b280f715140aa4075878a09fc1ac900880bf01ec02f8075029a02cc84f837701963e748fd86df0b963ef438481ed0fd2109c185834d10921b948ef815a80f7452402fc07500f6026c02f814d070a0df440680cb06aa172c1b780b680bf017c04d416f854219f4433409b8b9605bc03d8075029a0df4406835506de16341e2809a816f05342c688a3119e19f404d407b80ea053403d85470a6a108c21280b70866032c0f5442580be108e03a807b0a6a151c0a6816f016e10cc7ca847503d7215c33e8ffd114d05be8f88384813709fc318901912ca25a426b894880f701ec03a8663029a1fac03785450866229c21f809b10d604b633d8ffc80f701ec02fc05f10a901ee42c86630b961bbc03a814d23e20e0c38285450ff2220c03d908f01f204b4374857f035904b60968bff02de36c2096c15902c6303204dc2630b92099a03ac075025a172c0a681eb041e1bbc1c0846906de1c147ce8e7d013610942c6883483d71bbc1c2837d1f82485c1b78705002a080c7e09217002a07ac0618e7d211210a43a4858d0a8a01bc5ce84230eb5096643e8ca481cb04fc09e89da80eb01d4072820f8186427a072c12d029a02862a2846880eb092409685cb0dde05341c2837d1f823e54061836f0e0a10a43dc80e50a8e14d404a8815002a01dc03a82030cba07bc050820e81cb0e1406181bb00a2172c1be90dd0f7210a4382836f1f2a3f04124812d0dde053404880e50a8a20540378259101243fc10791470fdd083e3cf861d0bbe0f147fe8631041d096686e82590e7a108c3f7c3c51ffa18c445b479f836a12d4185464d827e20fa2bac8f701f104b609691490709055e0ab86e911e10ffe3cf826301461fbc03d404588d22434022425f84be03142ba901f07fe1932486c545011e20e2482c1090216006406e90fa9207071c10148e59ffa1d9413f480d91ca2032022c0450a8d23f62978dd8915b21f4763867b1cdd09b613688ac91f7076c26647bf9a3a059c70a47a58bea0c2c3d28a92850b19f414287be82af341c3728d0a82a7055c0a948b3a2e23bd240ac815116605940bb8cd091f334346e7815f1d711f461208e7c8ecb1d943e88d7d05b2392a45fc6e70dca22fa47bc5390a5e29aa47ac5f50b5923c63738d2491db271438d89b491cb23940b0817319a123965ef815d17f121ae435815d02c22faa3b2c7d105ae0b546ae45d590aa03d402f9210818f1d942ea8d768093031c0244485899a236c353848491c305e40b28bd891ab330c67882db1a01055e0ab816920fd09b613688d48247048c08d8d1291bb00c41388eae8807190c201475b9a2a3a5c3ad88b688c3007c23092068a9f10d47ff854f1b89236e34686930999229e61688a71bb1205674b8d0902ba3732108c2111cbd1ebe6948ee909263b723cdc53f0a5e265a0aac7af02aa20543cd48d7897a3fa22f7c5ef02e205ac66245efa132361a20dc41b0bde07b2419cf69106520ee011802519d516361a8858c82b7375c615815b1a251ade41d8f5e82af33440ab8cdc85631adc67682b11a0123561388c8e919f3754688815b1851071e0e081c6907707147a2474190761d02465c919124e11dc48948c39ca23ae41398ca8917f381468381671841054e6e58cff02a6380a080c85501ea423c08048b78bc60c9c48240938156024a459ce971b96057c67f48af9d9612946c448ada242324a454cddb1a2e) (ReplayFast.packedGroup 6 0x11ac2a441038036075a040c4bf1f5500b6047846b005900de2fa884c805b17d409c8549011e164428f80370616120c378846d08de1024905802d01521b7c081831b11661d6488284cd02ae111c040837e805b0c2c52489c311ea00b4103877d12fd00de28f808f0b2204e42a4871909061bc4236846f081244049058a99096600dc08180d0806f04ec4668a4b143a084c4e281631042206c412877b1e2e1d3c16689f1005a1ae44c08351006e0a4c0888a9305763dd40e68058805b11bc2368219053e00b41d48385005e132c85c8619088e09520b1c9c51496287410982072092011c0b189f105e61a3c0e689411ce22a4a09cc08f08d604e2178c4b30bd904e62fa851f011e16442a4813905e2084c068893f13de286c1b0813d23b50bc683982c306d6081c44a83411042209409d87c70e9e044438c888114cd04e628f808f0b2211b41788139060b16b40248719149627c40f989c485e30c1410c820710421f1c3bd82f114ce140c52442f18e321a2c52589c506a20bc209cc5490a16152420486f10a3e12cc28784f3070a0f0409c82ef07520bcc37090b90cea095430c41398276081c8b8882502721d3c22e88950182044445f86ea8783102441585f30cea3dd42e940499452299c4d289d7008e3ed41664003800601221dcc00311ad0e860018f36873f000c44242a780060a9a1c9c003080904a6001812884ab000c12a40a9800602a202ec00300b90d9e0018610863f000c7c7430f80063d4217ec00307410bbe001839e85c7000c17742cf8006437a164c00321c903be00180ee84cb000c258425f80061aa2016d16f07520c74016422184821952081c2a506d60c6c36f838305f60bf408187a684330c7418f8608840f213c50d86c512fd07fe13f89830615023e047856b0b5107f624e9138811f16a42b3808e813b3dbc161899e811f023c2fa8543109a16a42a6851f040e153428f81fd0fc21f1c28f830b013a292453388f503fe20144bf80e701a5081e32881fd0fc61c943ff88251ed6081a109c6ad0d66292a103c7190d16292c46c8047120227c416186630d1e1bcc1208941138a2a4c79e8e6b153107f609f91190d0628a20fcca3114a626b44ef81f386b229ba0f8c1ed0e85075e00b801d081a105a06fc0df099106fe2e688ba836729dc2ac8a66830306040c341958e3228720c4c1430781058e1a989008197032c0b18ecc830f1c643898a7883031c6409f89c5204a27c20b4c7cd197d04c6196893e825f267429589ce822f045c6428193031e317a08bccb71c45037e06f85ec822725041ae89f082231ae450e906f1201043e37e836681bf06540d4843f18fd026631490dd0131036606c80df034206540d48c6681bf03640c38db5033a322206cc0d901be13dc6d640df8312064c63740d9830e3852069c3150e65034638c80b58ca227c44a0832d1495020600191f501b60e742e3808081331efc61a408f8a92158c2d4408788d6153a033c13b0eed011e29f881c808b1a6406f4041844e0b8a01bc541010d00d61598720804f0d6439640058a4606ca001c003008e01ba001c03500062f3402380408007011c0228035178a011c01b8005004e0e5c35285b3011e210c04c8bcd00ce290c8b782af00062c5401983df0d76123c8bd8b8e813300141cb8035108a026401b408f806a023c55c8067006a00dc3a38b2f02c22e72047c035006e07e485a8af9165e057401a8b9c806f00d42da8047006e00f401f8427011e2d1c3d085391139023e01b8425006e014402a8047006a13f406981d70ae6160443d4045a0361fb201bc0b5006a00141cb804701a200d40028397016a211406c83ef006e011c32186a30d4a13f409b82cb011e1454164804481a303640fe8844816b00dc06c8047006a107a01bc035168e00dc06c8047000a0e5c26891df2036127c068806b07de211405a40d1800a00d43f68bcd07b2009c2da85b9021e04c409b812b15f22e3c58a80d1044204bc16982d9040e2dba05ac047006a477c5a380b5237600d447740d9806a011c2da85b301b20f3c25b40d98f3200d421640d38222109c01f803d007600d42da8bcd16de2edc4698432816b00d405a883880cf16d42d98615006a00145e28bcd15f2124c03340b5a1660862023c0b50d2e399a01ac035009e0144023846301a6011c24a803481a7011c01a86970c76164c383839501a5011e1808035007e00ec34b863b0d4603640c081130b36161c3838047112d044e01a80d90d461a5c0c0805100aa1cc206cc0350b1e034c01c803b0d2e18ec1ca90f11fea0c3a069c111084e00fc01d85b30b6a224c45588b10c4e1ef204ccfc10e3d00d61808035013200d42cf85470966097a04cc46b0b36164431d86430d4645bc2a491630a3a06fc0f9845a806b00d434b863b01b202d2033c5b30b6a27ac2db40478e2207c201ac0350b26034a01ac035087616a42bf8535006b045c2d985b9006a216426f80470eba0c5a023c859062a15b201ac117227a0f542bb8005004e1a5c352869d0b6616d42dc86910006044c0b4875d018a09943e1802f0cd200d43cc915504261cac42a80f50baa019c0098249012a011c208849f07261ef41f6809906a22d42132c117227a05a434b863b06ea1c2405a41698c8a18d42b6917b04ca1d241874117822e14042a341178a8e000c2c183d50c8a)))) (q (q (q (ReplayFast.packedGroup 6 0x52c07f859f0d7a058c1bc824304ce064c2ac81d50a8221ca0c9c89310e2223c4448861068e20da08bc03f00760814265811711261c4c44c4117807e003c02780a5019e19b4102803b0aba21d4443853d022e167c3158ee1094e366a08bc205007e00e401d811710061284251819318b5029601f803b040a132c052825f0aba154c452425f9116155444c4243827e04f4431423f872a17d4463416b884a00fc01d8205099600e4269811702d205ac24888771c2e12946a84205809e00fc0078205019e0e9a102c00f009e025401c803b040a19b423a859b084a1ff2102c04f00a200fc01c81bb0b42114a0eac03f007637b46f384a51a6d06b61bc91170fd21fac22b40e181c20aac0a4418980da133c12f40a5807200fc33683af08e900a60e9894b0ee200a44b3890906ba258c01380a5061604ec28f86511d4900a60c48961005206b472388a0805300a44c089090ce23dcc0e9894b0286156c1db81d50d0e2dda0eac55b02861c0c585882d0df23a1a014c18912c20ed40148355128a08fc10241898a5e07544c081d3129624241af818883ab14bc0ea823f03a6252c06a804d128903560a1848101a9075611f81d31296050c24081ad20c614844a280d5852e0d640ea86f701a908fe2ac8e4712c108160e986471295074e7ac87810ee1065e0d0819b1af9043e08781be827304e4260900c83071ba46d8412781b63dea083c12709be041c15182ca81bf053400d80de82a306ec2a1814b029a03847af408f846a0fe2024c1b9036e01aa01ec08f0b55009e33b89630c363f32001c04900060d2c723802702a2000c01e837906aa1b340c18a4f14d624c418290f314e1060e05f83c4804f000c0a8803d06f209ec1aa81430306081480987970e4a391c0cb80bf02860c2c36386ad03a624b41218481235a009a0e9c29703a608fc1b8848121e6298211fc54d0ab238ec5304197852e06b41e286c70d5a29640cb8934840b0d2c00141d58da61de20cbc55910c9060e0018151052e0d542a88b7682730b3c6cf40498ae200f41ba83790cee258c204804908ae116c06683e3027105461b7827f007a0de40a880bf9c8e15ac05f415186de0c0a001c36f06da000c4c38719130902fe032818a800700f41b7836d06f209ec1aa80031e4e27a405f823f02a207dc0c58437040a0c2c723900d032e1b9c0c1418b822216920a8c91b0e32246205fc56b06da08fa001c37906da0dbc1ba803d1c7619cc36a80bf0316000c5988ea11c120064262833302a1000e1bc836d007a0cac119837906da0dbc1ba803d03161b543398e3b017e0a34001866109c6430c1fc873b0bfa007400a801909ca05460ea81510aca09a20eac18503aa18c44a4400386f20db41b7803d00060b82134c6cd03aa278211fc3c52011000e33986ef0bf60ccc39d81e3047e000c1344333888a38ea0c5c6d50ce638ec0c585fd088a0b82195c5d305c338ec36681d50ad627820eac3c50ad2005c03285aa831708940ea40bf817e028c22680151351060e1ba83791bee062c22f8d5b030636e20c5cdf7191a062c6ad419783ee065a01ec36d007a0f0a0cbc8071bf2062c6b2403d86ea0dbc1bc8355007a216c38c8852807b0e1c0cb803d108e11dc4204197916a11dc43f403d847a0a5c36881f70cde0cac3b6876b1fae1e441708e43007a00e4199819718f10d5e2c981f886570dfc1c283551fe10c261e28a34840b391c0324115878227241a589210782272442f8a0b06120d9408a898d052e0d64102832b0f263f5c3ca87ff141245848798a04840b0f044e4823d1241045608a86d906de0afc830829d062a1eac1024309878227244a7834510be282c1b2804d21e628244c68a0506120d5c49043c186ca217c3c08a0a828305340a0436594061c6c50440dd821a03741b2427990023554393819704f10c1611e86cf03ee19fa123c26f1c95075639e81d484871564496420b8bea082a0a0c34b028223f2103c2430ee5026609e813f13bd005e00b80990c0a07e62c78110830300dc2fa82070365037e89484530cea408a067c0a308f902660888017102e163c04c836b058641b48478181019e0a0406f418186d63eac06c8247014502662fa80d107b1005e2fa8111002e07e42a1858f102e41742cd84d5201a147c0c08719143a29a44a089c5149603f423c8363079e260428591bb0d5e0a041d4809909c2121c1ba86168303044400b81f90a86163c40b900d0a160f048dd86af030107e62c7905d0bea135428f81f9030e1c6453482ff138907e61e4827e8093117c1c24017822217d42c7859b0092150c40b900d060a38ec032801701fe46ec35782f7030317b41a580068093147c2fa814d102e403407f80491c76005a024c5ad03f201242ac8180802f028c00b807d10510f06285828105ed06ce1e081b287b327bc1b08a49127e0d2c196823d0cb20ca450d854314ed0f568f58f6a82cf183c07f409981323514663819302ce316405d8bf0879f1acc8f686c48793299c17f8a768783156c2ae8a4e86cb137c88382ca8683110c1b2801e86373b6c76a84931a390aee38c8a2e84ab050c3598295068a1bec006881b0c5e4142103c55910a106560ca8a1a825f04bc18541d790ba2244457416386da1d52088c08f0b2200b4236846f022204e64b1905b1c8e38ec1b6828102060f241d64111811e) (ReplayFast.packedGroup 6 0x9fc03280cb005224544c3835d013d03c6087809f1d223af43738028816f203403e8112813f0ac42ca4083854a074486e80f1036e005442a82d306f60de404180490796066c10581c900fa20ec6518d0d0b2a38c4018809f1d22046c05b427391f2373c199819f833e3aea0cdc6d9033507260e4820a810743741528015036e0de4034828b044a020c40580ed242e004c2c6910f076a3c0c10580991b7631b41398dce854b06dc1bd83791e2a0a9419d82a123b20bec0414113915220640ad87010dd2044a0e8c0f1002a0dec1bc81b710aa068415f860500b20ccc2b2858d029a01d603a88a681e306dc00a885506f60de411580f10976096c161819b034301f40d3820b034207261b083690e32044a0d0cd0d1d22309c075817500521c8c374859d1d6d066e1da8fbd120a072202fc09d0666181402f40f1802a06dc064837b06f21b7c36e86d9233e0be44c9910f210200640e8866504b6017c199809d813a0f94470807480bf017c40c807d8bea12aa02fc05f115206a40d08c6c802b0dec1bc8015062e0cbc06991dd06ad00560db837b06f2041c03e801508be42e416382df07520b2c34d870b0117043c02ac19b011605cc61a8bd3034a2fc200ac3ab06f240c403e837b036e0324083810f02fe028c00a801301e20b2c163877f0d421a6c147830304ba015416443038d4e1a6c47d83dc8593043c37082c9030202646f142c980da1bc4164830287570de435e40678c2a0eac2cf817f076e068403343ab875607ee8e6874c80fb0dec0db837906660f24818807d0d7a041c06481fa80fb166419980c921ba028c0b0807d0ac6004c8e680f1087a1dfc14741fb821e1d341c4817702f2059466a8bfd01e207ec12d82a287930dec0db90b907520f0e2b1814c837f1c4c0df43c18e320eee09f813d13b90ede0bf8867069a19e46fa8c77034a34ea1c4c10f00f506760b08dd9033a32a20d3c5f51061066638080fb9d6e3ad46868eb31d62047407d83890a59065e0cb8d891bb6066475d4197832e069c6e742b59f621c4c44a4043861600a445c82b52236010a15ac8b90b8a010e33282b50cf2010a1ccc5db02ca12d204cc5f50131058686e815502c202f40e890d6872b39540638d8f05b23a720b0c395114e21b40b08be6872b335c6008173114d09be137911718c10a8e151802e870f0c748f9802e863f1b6c27c41bd8b3e13aa035c23300d5066e75d8d7d034a328a08fc11f055e45c20bfc7f302fe067c0cd8c5882ff31bc0d28d3281f706f4758409d8e46102c453819d180205cc66b408783aa0ccc01f40578b3e0442002c395013a11ec2dd858901f614fc02b87590ca63dac1a882eb1042206c41283970f8e1f743a7813f000a126488c817b0af213542a681af0222021a02bc3870f6a03ec04e83950a7e172c1058719027e03ac327847b1ed60d44411876700ae11ac480817f063d07f623581fc84ab149c12a43958d1625fa1c3c09d0a520e1c4bf865304a90e1e04e864f0a520954196890a813b02744e8895d0ca624a411e835d0a5e0fa204ec95d013a23ac329852f1ed604fc1ca881b0bfe1f743418a2920961f1204ec6530de6257407d8663048214bc7b588230ffe3cf44948a49148a180404e40fb873229241cc80fb070e0d042ff8601148a1b1440d87dd0832412c51443af8c4e2a621ccc3b707320eba1dbc3870bfe03ec29483af0b7a04fc1dd86831416412c1db43bb8e4a20947b543b7942e180450d43af81f6194c23d82ea872711ec2948508870f03ec1c38a010a520e4c1ca88e687270e1c1c9864f01f6280429484ff075e09544e643af84822804075854906a2195468a43a78ab212b21c3c0fb074e11ec1c343a78f660e4e524839314350e56283895e872711ec07d8387873214942e087f70f921a2207dc95512ba03ec3f189ae81f725743db80fa85f7264c17d43719876227c6914365a22e167c244435f8b3e445c22b4207827e14bc341416b828e05aa02ac35f040e01521afc67524190d1e306802886830d1c50083411c8e04521a0c9fd06820d1c500891f13fa1af4879804d13fe0d541b689fb1316271c30380fd052e35521abc31520c20be436f87aa868f1c444ff43418e3a0c2215dc2bb1459038611e8328801f003c0704189801e06220fcc00f03f1062e007818a8093003c02440bf801e02fa199c00f06ad081e00782068657003c1a04219801e0862081c00f020500b6007802c8103003c0404017801e005a088c00f02210c0e00784f4841b003c10642f1801e1182173c00f0909016e007805a824b003c09242e1801e20f2167c00f07250aae0078608851b003c1dd407f801e01fa134c00f07e9097e00789568487003c173423f801e146a102c00f0a310756007850a8387003c2394193801e139a0b5c00f098d058e00784c2822f003c50640cf801e1052052c00f038501ae0078eee80ab003c24d4053801e11fa028c00f08b9013e0078458807f003c224403b801e110a01cc00f0881007e007801e8057003c03540118fa24332007c301047e15ac00780a50cda01440278039007606ec07f842505e205aa007c23f007e003c02780cf014a19b41028051002200e401d805300aa0eb40a5870f01fe167c35e876906ee28ac01540a58be219b401f8039079a00ec10284cb009e004400780a5019e025408b8387075a)) (q (ReplayFast.packedGroup 6 0x1fa41208869078e071419c833f0e9600d430a837706461f9440987d30bda152433d8006806b1cf41bb85f70db600d409b9047226217e201ac18b0b9500963f4836d004900ce14080c100c61f2a017ccbf0dae30fc0c78168804b46847af4023917a3d3406b833a803700d401f8b17004600bc012801b1ebe3b5c6a786950d360c3c2f7402f804600440c64023804600bc0088092805f008c01f8335028a361c0198bf505be0dd401780f48047009402c8ccb007e361c2f78d4f004605aa02cc059007e1d1c45e838480b301641d48377012717bc6a74059807e1d1c6a7805901261ec41c64093807e356485940598f82361a01ac03f1b0e43745fa803382e605b466587471a9d009601f8d6d1b0e00941278bf501da353c1258d570f6217ba012c03f028e361c01a8d4f004a048408c8d9b2376332a012cd871ada00fc0a380351a9e00cc012803f028e361c1c280358e8e485c0b58cca804b361c2f7816d0e962fd46ab8fd1004a085c6cb867d22ce0f6c8dd8d9a804735b463080ab0066008c6c3824901860ddc85a8d7702360acc10e803500b2470404982d31206358a02cc3cb04be366c1ed83d71b2e10ac6c940358cc6039c6c38d6d1f821e3401a826f1ac608a43f8812d1b4500d66c38d6d18c202ac12480350dd21b9c6cd8da30b2e168411788328037361c1248d6d18c202ac3a38ccb1b1e09c40ca80c3216a006c331810f1aee046c159821d05061dd43c38f3505a601640e382030fe2226a087cd871b1e31841388249015604cc107810f046a08b46d18d570cf60adc483410f8aee104408b81c30796365c142820080371d1c66581951b1e3b5c00d817f0026038c17081331dae053485a83d323fe0c94087419582d6361a0bfcd870a6e05ae0b98bf482bf1c4481741238bea065202ac0550086104c136411380560c741d4403380661e8a07dc37716e103c62a0853f068103262cc8300818f14fc15d40b1816202ac18840b1992602c45e840b7852e08f433781f71ede09e47ea40a58a760f3a04fc363060900e601c816a80af166c02b408988224732021c04306f9020e297808880830bb4020406b86860cda033c2650d61014e17a82a6808700441bf403b8e36103a00ec30d0f0a26d200ac1270335004618080c906f60de40db80150106215400e83330b3200ec88d87371eaa0044093804300ce05dc02988d500d633cc16c8cc680d70b5c16a8cc080cf0de41bd80c9002a020c00e803b0e6e0ccc88d8f550b320044093804300b20d4413f871903a50166063839480870ccc3b2804300a7158c3cd404383463ae2008c33b067a08fc15680111ef607ea01dc3790d7a0b1c00e85990b2e0ccc0db801510aa020c2bb837b06f200ec75a8eb91d22343475b83db0246124437484ed0fb21e2c183815f1c62373c39e81270eca47dc725403b81060d3404183790d7a06fa00ec1b7002a2154041837b06f2007402c8043051608ac112803b0225010e0db801d00b2020c00a80c906f60de4024804309de09a4843806700d61cdc029406b802a020c1bc810f00fa3ad475e867911e9019e7de8f6700ca3c9c4724043803a06dc0214059848602942d1405381920814021c2ab0b4500ee1bc80c9002a020c00e87371ece446c7aa82b5034e082c29f88c2803b007401d806b06f21af40db801510aa020c1bd837900fa03c200ec0c90456007412e828e803b00ec0db801510aa020c1bd8379003a0ed40218f7b0032199412d81a0808708ac024859d077e132a00ec03b0b3a06dc00a885506f60de400e911721ba1af405b401d8076010c2e2801d0106421c115837900a63ef4385870d05421a6431f825b03c60b7403340538076020c1bc810f02fd010e01d81b7002a21541bd83790cca096c021868d0e160682021c015045601ac2cf81b70192489c1f08452807701ac2ce859f0106005406483790de6446c39b8f5500a603ec04f81d70d2a0ab47bd84cd103e12242eb803b04561ea201dc3790b3e446c0eb82ad0076032439b84570c820cf424481b700864044164805880870de406487370b3e16740358053013e075c15680831ef613347b381b7002a21541bd81d10332010a164c07302a1075e1bc80c90e6e0ce4320864b08ad027e1bc8f67223601ac2ce859f036e005442a808306f61a6c7af8665013d066644a887900aa1574515846481f70de406487370b3e114a029c6930d4e1a64029819880d7167404181b701920de411983f901f61a9c34c8e3d00d6066619d850f091901ae11980fb06f21a6438580c9036e0fe4035859d0b3e005442a808303ad03ee1198049019206dc1fc806b0b3a167c00a885501060de40cc8fbd0c260a3c165810f059203ea165d11b1e1e3d7c10181ef0d360ab42fe8059062601cc00f42c983320de47de82c68333032411981b707f201ac2ce859f002a2154041837907560664843812709720cec0ebc10f00fa03ee07d8eba83330eac0418f27019208cc0db83f900d616742cf801510aa0dec1bc84cb05921d940eb89a5132a243c1b4819906350b261d580c9046606dc1fc859f06f20b1c39b8452858f005403e42b186c60152152c3c1054a19e41a3886706a216640cb42a59bba1bfc44d41d181da082204fc043112a3ec4105871706d2027c01440438196010c0cb819b86760ab47bd41138b1a03c41da90870eca) (ReplayFast.packedGroup 6 0xddc10490d5039201ea011c019002a000408b8023224a0b440e082e504c2184c27440238032030c1bb8209004601f401fc20b0392328c1238f28804700441bb801901860054106800104121bbc7de83210c2a008c30285cf1ffa04a40b7402386ee00641078fbd0dde030c00a828d0002083419086150c0a0afc36c85cf0666159407788f91ffe47340ce40158032000406183770412083c00882ab0046012c01f8fbd076a016404a8077002a467c16e8045064100fe86e80c306ee0824107804b115a0d8465180f704e5008e1bb8019041e000415580c30412004401f804b115a01641b08dcf0132150c245802280b3030c1bb8209041e11c400a404ba292012a00ac377115a005407286051b7e37740f585971bad00fe00c80c3041e0ddc00082ab022e08240089089017602547b4801301e600fc02ac2bf016500fe02580230b2600fa025cffd0d7e05742ed403f915a0d846e7819f1945008e3c48ffd06c223e200cc00100320c82000c37700c20c64025803f000206f402a83c70b1a008c39b809c80ab0c640258061045a0004064803f06ee0044104858d1ed21c3403e403f80960c64000804b1f8201841bb81bd019200fc10490dd229223e418c834d046a089c1bb81c91f7a0ed43868fb30e16042c31982a50d1a176201fc04b046a01848a4803e80970c6411a8fc1045a018403483770022049c45c805900aa22b40de80c90096445c03786bd0115012e02580ed216a01cc0ec84211ed20e7c2f19169034d015618c8059024e089c7e0822d00c20ddc008827f00be015407690b523ce4374039815108423da41cf82410c9207241058247194501560088377044e0c64093805904fe017c1168e29117208d40308069078e21bc88b8067049a01544684067a22e22e409391c7019222b4033406f9ece0154105406784fe21bc714805f049a23443658175064d017e7348d6705b638e202cc8b9046a3f04116806106ee004401d83c70b1a3ec415a8f67238e0324446403b802203b485a91e700e605442108f69073e0904324807c800308d47e0822d00c20ddc0088001041200ec2c68ffd1ed20e6403e83330e1900ee86e803b08060b7434c848307ee16c41c4403b802a0f042ed4015869a03946e74001864208d47ce837700220f1c00a803b1e9a216401180130002028c02c834d00f5016643e867b1d8d00562c68fb1002a1cdc0b7403f802200ea00cc05906ee00fc36c8fbd0c0a0c0419980751e9a216406b801904ad00fe01f908106ee172c8a4805e80b3420400880590fd20afc03e4059a102163201fc377017a06ec02c803f210201f202cc6d9215500fe18c80bd21020ddc008803f0fd20ffc0e48b92807f02f48a481bb06ee004403a88a3103200ec0de84290b260a3404788cf02b622a405c867d0e0227bc47f813d17f637446e9808d1bdd00ee03a88a30852056c0f58848806b053403c8eff01c6052200fc30b000e28aa00ec03905860094120801d067a0cfc0ea90dd06da1a6c1568f7b05ce007c2a491cd03021da200fc0390482007419f869b05860ab47bd82e720721a540ea86a7067a0ddc1b690d9004a198c04882cf1e8a007c39e803503de0e8c111913507ce17a430e4035a1ba08bc1058181032228ac1a88028803b0094061824123ce00740f288b9045e00fc85a803920ba3f040d3846b006a055c06580eb00c6057a01ac30b0c1600a200ec025018609048f3803f216a1bcc16181270072010c1b6873d0e8e0ea402c8019028a07bc00e83f1036e01240e183a5006a060401d839b0c261b84171403b945616fc185403591b6132c1fc9226803b049c2bb806f0a8a15dc00e803b0069016601280c30482479c01f8073216a010c1b680390296172c0db81c30a86168a01fc2c302660ddc1168ed7064100e616180250186090401c83771e1e3b5c15491e680730094061824100722024038804b106500e609a82c3004a030c12086f3007e00e419e9039067e0db402584290d2a1a6c1d087890126205201cc043004a43741618127007e030c1b683350e8e012c214803900b212d420086bf02ee069412c4059809604d41e986f321ba0c8c00381b309de045c0f3839d00cd00e6012803f018610a4425804b05861cf41b690dd024e16fc13f8035040a077401c80c70a52069a01fc22f019d00d66d08e5d05b23aaa012c035004a0ea4120803f0d36016419f4025848200fc34d833f006a030401240898d8605cc35f402581ea00d41c28d3d0fd21fac1208869004a00d401f810f0b96048c34d833f222e0ce434c81ad08b6012c02b80970a2a069c04487af08ce2042087c5cb0d36090419c833f222e06b422d804b00ae025c68181a681eb090401f869b067e00d41c2911704c634f4133822f2396138c22940ab800e06ca01fc0ab044200fa060c8b9070902ae01f9039006a01663a38384807f0b0c1318d3d0fd200d41d482d10bee00fc30a802500b202ac4068127222e17d435583511d3235cc0d28c9c8157309474d81731a15016601a83a9004a0164049c63120d5016601a83a904c634f43f482d10bee009402c86e70f49016601a83a904c634f43f482d10bee00fc30a802500b2018e01487170d1501662e5820b00b230c468c887d02ea3b1c02b8ed080b30acc43586bf19fa2fac88b805702f2084201fc385006b0b0c01282631a7a))) (q (q (ReplayFast.packedGroup 6 0x1074539402d8c0a38ec4df402380121c640118e47125d008e1e280090d7a0db40168009078a1594011402d8012391c38c8009078a0134016836313aa294411e829721e6399c53186c103ee15bc1a58b77034a10ba016ce471345009e14b821b016e07dc0138782805311ac781854321ce158c01a80df0b45009e33d85e6804b02a400040098e261c643288025035e00bc004802906a23dac412874f005a04ec013402d8e320024014802f0b9600940d7802d030e08fc4f8813d0d7201aa016c719005e194400480291ed620943a78351004a06bc09f80278d7205ea004c7190072271400489f100820b32004c0090e3200e44e2802d004a004414f903120723d0c4a08377006619ac083835304fa4002004c7190072271401685cb004a00245348027047e27c201cc71920e602d2016c719128204ec01785cb004a00440d7802d029a3bac839829f0cd627141b180390ace46cc00e8a99006607dc1a9827d1c7100e653c8a690302401a016c025222e1c644a085cb0022194400485630a96069c3a3832d13e241cc0a383a9138a007490b8377056100260548008804b1c640128651007229a401686b500520d4402281870ac6172a022c52f027e3c6c34140419f72209c02381a6805b172c012802d0ac6061a017c53f034d00b638c803914d2172c01283330a9a194446488cd09fe1204297813f0d061f843e7802f20da0a7c01689c5007e3d0c335894109aa1b4c07e803d095e353c2f78d371ac608641e881b103ea047c6bb402f89fe1c642e58333005d00e62e58567004900be0a089f0804b1c6432885cb0316135406886f3005e292c27784f1042600e453c847b008201b4836829f02720ee47a183870cd60114412875f00661a3c0288a930c3e00942e883ae808b04fc23d853f0e4a1f24703849702460e5c15584531d16437421c40418a7e084c01486b907a900e638c85cb01a200bc525853f00023c0c83680810586048c014813b0066225428b402f8316005c0d38ea9102e14fc09582c10502134a016ca6914f20604240852f027e141417f8725138a20948368f6b0051009e0f981a6804b1a3c14f806d0de6099401c8025070e437482386ea804738ec018401f80121594011400f8ab21b4c06a86f50081002e73386990ad6416c33b907d03260d9401340018ac2002c8868001005d002e00f800f0ac2062c022800b00020dca00fc0010012276447a40018ac2075478081450ac2157c007802d21ae01140dc81b7099600041d48113077a01fc07d4001801e157c2b0802d008a132c004832300ae000400f83e71e06481424184cd11b62a040a28147084639ec31986390656158484b8483099a132c024804b0846007a025c56103be007c20d81ca801f012c2b081d51e02167402580572376003c25e80090ac23c0c19180070bda02ec229400f809613bc2b0848305de01540a3804f06ce003c19a884b008616747ce8163070101562b081d4809f1584025839d09061bc402e832300123c0c0228145028e3bfc178859d000e07847cf85ec80973924017c00911e9002e057859d05790026027804b0ac23c0c37880090c6618dc4dc8057005e13bc2ce91bb00aa1224005845100f20ec400783b9073a171c22f874280ab02ec11d84071f3e01cc04a866109f500be0278561001218dc4dc81110c660d7a004c04f009615847818483001200bc54088db099a132c78080571f6e108c88b8011080d00be004859d1e01002600480571e0100260278561031646ec27884ef00963c0c2d38511001202ec11d8f9f00e60254017840703da015471d806301d6069a02ac05503da1cfc18f838e80ab1f6c092861480131584027818b2376012c241800900aa138433c867d0dd610dc39740558de201e402a844f05fa1d0c0f680a280ab1f5c22f81f0809f120c83e404b8ac2120c83e8045824e46f40c54041852e0d642408f1d074e1204316403f8f56034c06e403b861623a4471847711bd00ce38989008063391c33b840912c6040c01991290d0a0eb2011c06503150086118810480331b9475640018266000200ac2ef02060622002ca77000a2a42009c35102f500060088013003203b485a8001022e0ddc1e980c300e605440108031074a198c35b85c503de008c0a685650a2600540a78321073a010401d803e8063198c2be835b0862053402783388047198c00e83eb0b450086009801907a642d400081c28033006400080130642008406483010372008c122906680470f0c1804021802a000400c80210556114a010c001064218142e54019803206e418040198002005400988b9027600440dd802b03b60f841fc83cb07c600848e38018804315dc45c802101123ec400e8ffc804300841bb80b1115a008c01881a9195a329c0f58c92806300841bb8ca31e523ad475e8f111d6e3434018821f0cad008e05883711cea3aec68b8ed31956087c08e88dc80330ddc0d78435111a008c13187e9015a01547af801880473ec42f1895911d203c40be8340803301f40e48f110245005688b80138032437400c80c3002a0a34000820d022e0ddc104820f0022008c02283b500aa19047b48809211216340098fff0212164c0cb404580220ddc02280230032030c00a808f041a082401f858d1ed2108422a403f86ee00fa022c019018600041bb82090022071c1c5807d0186) (ReplayFast.packedGroup 5 0xe5c3a781fc800f003436f8e4707e217d453b853f0ace0094781810112fe1d6450d83510d8a206c4128f170e9e345c1a880a7000d007e0a18255068a0a54312862306623efc7e54019870a0064021400d87e200040068e47006d003672388f508f60fc4000827f1c8e0c2c827801f0ab604fc006897f06a20a4c31880830c420ae2006ce4707e2000400f855b027e2304462847b0a7e09fc359829f127e3d0c1b1866b23662a5c2d7866f03ee008447f865b0ebe0d4c11b8f651046208440d800d1ca21dbc3ff903305320fec1fe805704ea3dbc14d83b31c9e02e43dd8ba480431a3c81c8a910aae0bcc7908603039a1fec3ef85c2803f09fc388813f11b2446447f87e30fc21ffc3bd8f43127e46cc60d8a9712fe3c843478a908007000c2e580198032007c0088021007a0334011829f070e0a3a011c011004200f4066802b0032007c37183168043006400f800306ea004401680230e660a7430c85e509f246ec010402d8032007c1ba83a90c32179401a84f88057002400188f48033007c00183750012082c2fa8019034e00ac2ab802d065a27ba016c02d075100ae39a868f00450066004830b0056007c1ba8011022200f400c85fb03d200c200cc0cb0df206d400c8ea6805b46ec81c401f805a0024185802b003e117c0018011005e057c17b402f8012000c015802d0616007c22f801103f2069c0af853f1ff500b6015801f0006004442c802d237a473c1b5814d1e0600bc091402d81b604440c587e50ace135c1b5810c8057000c2e5401f803e216400483750022026c23481530616031408886e702561d0411983f30055007e004837500220c2c01c908f007a04440c5844b003e00cc0c28165005a060a01cc011013611a486e833301fd00c6001831700461a0417982a306ea40c200ac05b04d60052010c4ef09e200c4010860f04d214c40aa83330046036419980ff0c7a014a01ac4f109de01b4379829f04ca00448dd9073004204e40b340338d3e1f54050403180061af2017c65900120c2c35685f506aa0dac10584a913dd00b60ac81710141008e00488f4803f058407c400ba31215c436a80308013008c24f83c500121c6400584ff0ab2007c16980fd0d7a15ac05f836d210e05341dd8d38803f008c0058559078a002438c86bd009a0db448a898702860b141a5852f0e51002e1e280090e3200b42ef801f009a02fc00589aa804f1594302401f805a177c1e2800905a6009c00f800b8aca002a013c02d0cce008c1e280090e3224cc1b186bd06da009c4ee402d878a002438c802d05a600bc8798a72805f0f140048565003e38ec005c00b006100b601685651356)) (q (ReplayFast.packedGroup 4 0x1af41aa80070f02274c496834b01c1000e0068a770a4e001c0d98a67118223140088005027e236410388ff0fc61f9c3fa8753007e004c14f90731dae40e43478f4304fe0d5400182f31522155c33580fd05fe06ac6b681cd1ac6136426e81b1051208542e1401394ee05044f74005801a29dc0038a67000a07fa008c00d14ee149c00381b314ce0fc41998057002e167413b81af027e236410388ff0fce1c943a88825002225fc3ac8012802300445cb801d15220e444f7400d800e299c1f886f1001a0c8c0558019053e14fc839893f04fe03740438f9706c603f400d8333002e143c6c883770e8e005200cc97f000e299c23c83f10a7e0d44075830b09b6029450d854309163452006c9ef001a25fc3ac853f000e0fc409e806b035e005c1a590bf00310036185800714ce136c4f781f304fe0c5414e82af069614fc23c83f10d66003447f865b0ebe3c1c11c832d104620841aa87670f8e201424b80e701d20e5c14881cd1df6094412990431436021413d82870a8610d41c185a11a05003639a85570261001e0e780070a4e003472386b3000a0a7418a907313de0d2c00f8725072618bc1b08328803f0d2c412834f0df623fc4078556800b04fc23d852709fe0fc4002897f0eb20d4400f86c913de286c161865f11fe196c3af82eb104a) (ReplayFast.packedGroup 3 0x9000e0004723800c8003001c000800320c609fc00780050f020042002c003139d0006185800100160b4c00182bb144a0014009812f139e1af42b283551c762904465809f016e0d141a485ff0c4e256401d90371479004e00180050f02069a008c6cd061100360018a248003000c15d800b1c8e0b4c000902a8017002c00182ba8017000c13f8005004e069a003c003034d0016174853280070c2c38d80050bea000a002c3f10f02001c00583f1000a293c4e9892d065a1964014811480170fc435e836f001a001413f81f30016276a006c78107e1001600283f10d7a0dbc0ff400587e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27029 : (runProg 6 (evenMask 217) (s27029,get4 s27029 0) p27029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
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
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h79 h87 h94 h96 h103 h106 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27029 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3792,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,(R Z5671 u106 106),Z958,Z958⟩,⟨(R u117 Z1903 117),Z6775,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2667,Z7432,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4574 u106 106) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1192,(R Z5843 u120 120),Z1192,Z1192⟩,⟨(R u57 Z2095 57),Z6937,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),Z7671,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z523,(R Z5191 u124 124),Z523,Z523⟩,⟨Z1392,Z6174,Z1392,Z1392⟩,⟨Z2299,Z7119,Z2299,Z2299⟩,(R u64 Z3221 64)⟩,⟨⟨(R u14 Z678 14),(R Z5416 u124 124),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6478,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2467,(R Z7250 u94 94),Z2467,Z2467⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3876,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z5755 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1954,Z6834,Z1954,Z1954⟩,⟨(R u53 Z2722 53),Z7479,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4662 u124 124),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1270 121),Z5962,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,Z6989,Z2194,Z2194⟩,⟨(R u121 Z2941 121),Z7708,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5249 u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1444 u124 124),Z6242,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u62 Z2351 62),Z7161,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3319⟩,⟨⟨(R u15 Z721 15),(R Z5477 u120 120),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1738,Z6570,Z1738,Z1738⟩,⟨Z2498,Z7287,Z2498,Z2498⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4216 u87 87) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R (R Z5779 u106 106) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1976,Z6886,Z1976,Z1976⟩,⟨(R u117 Z2745 117),Z7579,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4717 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1329,Z6034,Z1329,Z1329⟩,⟨Z2225,Z7040,Z2225,Z2225⟩,⟨Z2999,(R Z7744 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z5311 u87 87) u124 124),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1499,Z6322,Z1499,Z1499⟩,⟨(R u62 (R u14 Z2368 14) 62),Z7191,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3420⟩,⟨⟨(R u65 Z840 65),(R (R Z5503 u120 120) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1802 103),Z6662,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2581,Z7334,Z2581,Z2581⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4388,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1121,(R Z5807 u120 120),Z1121,Z1121⟩,⟨(R Z2052 u39 39),Z6913,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2786 117),(R Z7633 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z430 65),Z5101,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1367,Z6106,Z1367,Z1367⟩,⟨Z2254,Z7073,Z2254,Z2254⟩,⟨(R Z3050 u124 124),Z7823,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u14 Z660 14),(R Z5387 u124 124),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u15 Z1569 15),Z6406,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2428,Z7222,Z2428,Z2428⟩,Z3498⟩,⟨⟨Z895,(R Z5568 u120 120),Z895,Z895⟩,⟨(R u68 Z1848 68),(R Z6738 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,Z7366,Z2623,Z2623⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u87 87),(R Z5677 u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6783 u94 94),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2672,Z7441,Z2672,Z2672⟩⟩,⟨⟨(R u14 Z242 14),Z4592,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R Z1208 u32 32),(R Z5849 u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2126 121),Z6943,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),Z7678,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z5205 u87 87) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1398,(R Z6194 u94 94),Z1398,Z1398⟩,⟨(R Z2320 u61 61),Z7124,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u15 Z709 15),Z5430,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u1 Z1663 1),Z6502,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,(R Z7254 u94 94),Z2472,Z2472⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5760 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1962,(R Z6842 u94 94),Z1962,Z1962⟩,⟨(R u53 Z2729 53),(R Z7491 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4676,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1277 121),Z5978,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,(R Z6997 u94 94),Z2210,Z2210⟩,⟨(R u121 Z2945 121),Z7724,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5276 u87 87) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1450,Z6262,Z1450,Z1450⟩,⟨(R u14 Z2355 14),Z7168,(R u14 Z2355 14),(R u14 Z2355 14)⟩,Z3341⟩,⟨⟨(R u15 Z725 15),(R Z5484 u120 120),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1761,Z6606,Z1761,Z1761⟩,⟨(R Z2505 u128 128),Z7296,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4252 u87 87),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1076,(R (R Z5785 u106 106) u120 120),Z1076,Z1076⟩,⟨(R u103 Z2010 103),Z6895,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2750 117),Z7586,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4725 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1336 u94 94),Z6050,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2236,Z7047,Z2236,Z2236⟩,⟨(R u57 Z3010 57),(R Z7759 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5336 u120 120),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u62 Z1509 62),Z6338,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z7195,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,Z3428⟩,⟨⟨(R u65 Z851 65),Z5523,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,Z6682,Z1815,Z1815⟩,⟨Z2598,Z7341,Z2598,Z2598⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4408 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1127 u94 94),(R Z5815 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2056,Z6920,Z2056,Z2056⟩,⟨(R u53 Z2808 53),(R Z7643 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z5153 u106 106) u120 120),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1373,Z6122,Z1373,Z1373⟩,⟨Z2266,Z7080,Z2266,Z2266⟩,⟨(R u64 Z3071 64),Z7844,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u14 Z664 14),(R Z5399 u120 120),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u15 Z1573 15),Z6422,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2433,Z7229,Z2433,Z2433⟩,Z3536⟩,⟨⟨Z908,(R Z5577 u120 120),Z908,Z908⟩,⟨(R u68 Z1857 68),Z6745,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2645,Z7384,Z2645,Z2645⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z5684 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,Z6790,Z1924,Z1924⟩,⟨Z2679,(R Z7451 u94 94),Z2679,Z2679⟩⟩,⟨⟨Z264,(R Z4606 u120 120),Z264,Z264⟩,⟨Z1235,(R Z5859 u120 120),Z1235,Z1235⟩,⟨Z2149,Z6969,Z2149,Z2149⟩,⟨(R u121 Z2932 121),(R Z7688 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5215 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1419 u32 32),Z6210,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2330,(R Z7131 u94 94),Z2330,Z2330⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u15 Z713 15),Z5449,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1698 65),Z6526,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,Z7262,Z2482,Z2482⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5767 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,(R Z6846 u94 94),Z1968,Z1968⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7522 u94 94),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4696 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1299,Z5998,Z1299,Z1299⟩,⟨Z2216,Z7005,Z2216,Z2216⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z7733 u94 94),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5288 u87 87) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1472 u61 61),Z6281,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2360 62),(R Z7178 u94 94),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3355⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5490 u120 120),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1765,Z6622,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7302,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4354 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1098,(R Z5793 u124 124),Z1098,Z1098⟩,⟨(R u103 Z2024 103),Z6902,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7593 u94 94),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5069 u87 87) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1340 u94 94),Z6070,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2240,Z7057,Z2240,Z2240⟩,⟨(R u57 Z3014 57),(R Z7764 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z651 u79 79),Z5356,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u62 (R u14 Z1519 14) 62),(R Z6362 u94 94),(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨(R u15 Z2405 15),Z7199,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3458⟩,⟨⟨Z879,(R Z5550 u106 106),Z879,Z879⟩,⟨(R u4 Z1827 4),(R Z6721 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2602,(R Z7354 u94 94),Z2602,Z2602⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4480,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,(R Z5828 u120 120),Z1137,Z1137⟩,⟨Z2067,Z6926,Z2067,Z2067⟩,⟨(R u53 Z2821 53),(R Z7647 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5168 u120 120),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1379,Z6138,Z1379,Z1379⟩,⟨Z2275,Z7096,Z2275,Z2275⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u14 Z668 14),(R Z5404 u120 120),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1592,Z6441,Z1592,Z1592⟩,⟨(R u103 Z2441 103),Z7236,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3543⟩,⟨⟨Z915,(R Z5585 u124 124),Z915,Z915⟩,⟨(R u68 Z1863 68),Z6755,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2658,Z7392,Z2658,Z2658⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R (R Z5702 u120 120) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1945,Z6823,Z1945,Z1945⟩,⟨(R Z2715 u120 120),Z7474,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R Z279 u78 78),Z4620,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1250 57),(R Z5867 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2159,Z6979,Z2159,Z2159⟩,⟨(R u121 Z2937 121),(R Z7694 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5231 u87 87) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1425 96),Z6222,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2345,(R Z7135 u94 94),Z2345,Z2345⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u15 Z717 15),(R Z5467 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1729,(R Z6550 u94 94),Z1729,Z1729⟩,⟨Z2489,Z7281,Z2489,Z2489⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4178 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5773 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1972,Z6872,Z1972,Z1972⟩,⟨(R u117 Z2741 117),(R Z7568 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4709 u120 120) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1311,Z6014,Z1311,Z1311⟩,⟨Z2221,Z7031,Z2221,Z2221⟩,⟨(R u57 Z2955 57),(R Z7737 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z595,(R Z5297 u87 87),Z595,Z595⟩,⟨(R Z1495 u94 94),Z6302,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z7185,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3385⟩,⟨⟨(R u96 Z804 96),(R Z5495 u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1789,Z6642,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7321,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4359 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1108,(R Z5798 u120 120),Z1108,Z1108⟩,⟨(R u103 Z2028 103),Z6908,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7621,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z5081,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,Z6086,Z1349,Z1349⟩,⟨Z2244,Z7066,Z2244,Z2244⟩,⟨(R u121 Z3038 121),Z7787,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z5378 u106 106) u120 120),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u15 Z1565 15),Z6382,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2414 15),Z7215,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3491⟩,⟨⟨Z888,Z5559,Z888,Z888⟩,⟨(R u4 Z1834 4),Z6732,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2608,(R Z7358 u94 94),Z2608,Z2608⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4562 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1155,(R Z5836 u124 124),Z1155,Z1155⟩,⟨(R u57 Z2086 57),Z6933,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2876 64),Z7662,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z493,(R Z5180 u124 124),Z493,Z493⟩,⟨Z1388,Z6154,Z1388,Z1388⟩,⟨(R (R Z2292 u106 106) u124 124),Z7112,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R u64 (R u62 Z3174 62) 64)⟩,⟨⟨(R u14 Z672 14),(R Z5409 u124 124),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u96 Z1640 96),Z6462,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2459,Z7245,Z2459,Z2459⟩,Z3563⟩,⟨⟨Z938,(R Z5666 u106 106),Z938,Z938⟩,⟨(R u53 Z1879 53),Z6768,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2662,Z7421,Z2662,Z2662⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u87 87),Z5673,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1905 117),Z6777,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2668,(R Z7434 u94 94),Z2668,Z2668⟩⟩,⟨⟨Z225,(R (R Z4578 u106 106) u124 124),Z225,Z225⟩,⟨(R Z1203 u32 32),(R Z5844 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2121 121),Z6940,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),Z7674,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z529,(R Z5194 u87 87),Z529,Z529⟩,⟨Z1393,Z6178,Z1393,Z1393⟩,⟨(R Z2316 u61 61),Z7120,(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u15 Z706 15),Z5424,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6482,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u64 Z2468 64),(R Z7251 u94 94),(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3877,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z5756 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,Z6835,Z1957,Z1957⟩,⟨(R u53 Z2724 53),Z7480,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4664 u124 124),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1271 121),Z5966,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,(R Z6992 u94 94),Z2196,Z2196⟩,⟨(R u121 Z2942 121),Z7715,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5254 u87 87) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,Z6246,Z1447,Z1447⟩,⟨(R u14 Z2352 14),Z7164,(R u14 Z2352 14),(R u14 Z2352 14)⟩,Z3331⟩,⟨⟨(R u15 Z722 15),(R Z5478 u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1744,Z6578,Z1744,Z1744⟩,⟨(R Z2501 u128 128),Z7288,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4238 u87 87) u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),(R (R Z5780 u106 106) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2004 103),Z6888,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2747 117),Z7583,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4718 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1330,Z6038,Z1330,Z1330⟩,⟨Z2228,Z7042,Z2228,Z2228⟩,⟨(R u57 Z3001 57),(R Z7749 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z5317 u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u14 Z1506 14),Z6326,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2376,(R Z7192 u94 94),Z2376,Z2376⟩,Z3422⟩,⟨⟨(R u65 Z843 65),(R Z5505 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1803 103),Z6666,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2582,Z7337,Z2582,Z2582⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4392,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1123 u94 94),(R Z5808 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2053 u39 39),Z6914,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2789 117),Z7637,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5111 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,Z6110,Z1369,Z1369⟩,⟨Z2259,Z7076,Z2259,Z2259⟩,⟨(R u64 Z3057 64),Z7833,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u14 Z661 14),Z5390,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u15 Z1570 15),(R Z6410 u94 94),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u103 Z2429 103),Z7223,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3500⟩,⟨⟨Z897,(R Z5569 u124 124),Z897,Z897⟩,⟨(R u68 Z1851 68),Z6739,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2634,Z7367,Z2634,Z2634⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u87 87),Z5679,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6784,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2673,(R Z7444 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u14 Z243 14),Z4596,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u96 Z1219 96),(R Z5851 u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2128 121),Z6944,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u57 Z2929 57) u61 61),Z7680,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R Z544 u79 79),(R Z5207 u87 87),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1409,(R Z6196 u94 94),Z1409,Z1409⟩,⟨(R Z2321 u61 61),Z7126,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u15 Z710 15),(R Z5444 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1689 65),Z6510,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2473 64),(R Z7255 u94 94),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5761 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1963,(R Z6843 u94 94),Z1963,Z1963⟩,⟨(R u53 Z2731 53),(R Z7502 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4680 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),Z5982,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,(R Z6998 u94 94),Z2212,Z2212⟩,⟨Z2946,Z7727,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z581 68),(R Z5278 u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1469 u61 61),Z6270,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2356 62),Z7173,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3351⟩,⟨⟨(R u15 Z728 15),(R Z5485 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1762 u106 106),Z6610,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2506 u128 128),(R Z7297 u94 94),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4298 u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1087,(R (R Z5787 u106 106) u124 124),Z1087,Z1087⟩,⟨(R u103 Z2012 103),Z6897,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2751 117),(R Z7588 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4726 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1337 u94 94),Z6054,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2237,Z7049,Z2237,Z2237⟩,⟨(R u57 Z3011 57),(R Z7760 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5337 u124 124),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z6342,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z7196,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3430⟩,⟨⟨Z859,(R Z5528 u120 120),Z859,Z859⟩,⟨Z1818,Z6690,Z1818,Z1818⟩,⟨Z2599,(R Z7343 u94 94),Z2599,Z2599⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4410 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1128 u94 94),(R Z5819 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2058 103),Z6921,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2810 53),(R Z7644 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z459 14),(R Z5156 u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1375,Z6126,Z1375,Z1375⟩,⟨Z2267,(R Z7085 u94 94),Z2267,Z2267⟩,⟨Z3072,Z7846,Z3072,Z3072⟩⟩,⟨⟨(R u14 Z665 14),(R Z5400 u124 124),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u96 Z1580 96),Z6426,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u103 Z2435 103),Z7232,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3538⟩,⟨⟨Z911,(R Z5578 u124 124),Z911,Z911⟩,⟨(R u68 Z1859 68),Z6746,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2647,Z7386,Z2647,Z2647⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R Z5690 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1935,Z6791,Z1935,Z1935⟩,⟨Z2695,Z7457,Z2695,Z2695⟩⟩,⟨⟨(R Z275 u78 78),(R Z4608 u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1239 57),(R Z5861 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,(R Z6972 u94 94),Z2151,Z2151⟩,⟨(R u121 Z2933 121),(R Z7691 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5218 u87 87) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1420 u32 32),Z6214,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2334,(R Z7132 u94 94),Z2334,Z2334⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u15 Z714 15),(R Z5450 u120 120),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1700 65),(R Z6536 u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,Z7268,Z2484,Z2484⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3885,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5768 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1969,Z6852,Z1969,Z1969⟩,⟨(R u117 Z2737 117),(R Z7525 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4698 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1300,Z6002,Z1300,Z1300⟩,⟨Z2217,Z7006,Z2217,Z2217⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7734 u94 94),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5289 u87 87) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1473 u61 61),Z6286,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u14 Z2361 14),Z7179,(R u14 Z2361 14),(R u14 Z2361 14)⟩,Z3357⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5491 u124 124),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1773,Z6630,Z1773,Z1773⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7303,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4356 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1101,Z5795,Z1101,Z1101⟩,⟨(R u103 Z2025 103),Z6905,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7594 u94 94),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5072 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,Z6074,Z1341,Z1341⟩,⟨Z2241,(R Z7058 u94 94),Z2241,Z2241⟩,⟨(R u57 Z3015 57),(R Z7766 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z653 14),(R Z5360 u124 124),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z6366,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u15 Z2408 15),Z7200,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3467⟩,⟨⟨Z882,(R Z5555 u120 120),Z882,Z882⟩,⟨(R u4 Z1828 4),Z6722,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2604,(R Z7355 u94 94),Z2604,Z2604⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4484,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1146,(R Z5829 u124 124),Z1146,Z1146⟩,⟨Z2071,Z6928,Z2071,Z2071⟩,⟨(R u117 Z2843 117),(R Z7648 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z5175 u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1385,Z6142,Z1385,Z1385⟩,⟨(R (R Z2289 u106 106) u124 124),Z7098,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u14 Z669 14),(R Z5405 u124 124),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R (R Z1605 u79 79) u87 87),Z6442,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u103 Z2444 103),(R Z7238 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3546⟩,⟨⟨Z917,(R Z5663 u106 106),Z917,Z917⟩,⟨(R u68 Z1864 68),Z6758,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2659,Z7393,Z2659,Z2659⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R Z5704 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1949,Z6825,Z1949,Z1949⟩,⟨(R Z2716 u124 124),Z7475,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4634 u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1251 57),(R (R Z5870 u120 120) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2161,Z6980,Z2161,Z2161⟩,⟨(R u121 Z2938 121),(R Z7695 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5232 u87 87) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1426 96),Z6226,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2346,Z7141,Z2346,Z2346⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u15 Z718 15),(R Z5468 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1734,(R Z6553 u94 94),Z1734,Z1734⟩,⟨Z2491,Z7283,Z2491,Z2491⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4194 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1036 53),(R Z5774 u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1973,Z6875,Z1973,Z1973⟩,⟨(R u117 Z2742 117),Z7572,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4710 u120 120) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1313,Z6018,Z1313,Z1313⟩,⟨Z2222,Z7032,Z2222,Z2222⟩,⟨(R u57 Z2956 57),(R Z7738 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z599,(R (R Z5303 u87 87) u120 120),Z599,Z599⟩,⟨(R Z1496 u94 94),Z6306,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u62 Z2365 62),Z7186,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3412⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5496 u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1790 u39 39),Z6646,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2560,(R Z7322 u94 94),Z2560,Z2560⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4360 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1114,(R Z5799 u124 124),Z1114,Z1114⟩,⟨(R u103 Z2029 103),Z6910,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7625,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5084 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z6090,Z1358,Z1358⟩,⟨Z2245,Z7070,Z2245,Z2245⟩,⟨(R u121 Z3039 121),Z7788,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5379 u106 106) u124 124),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1566,Z6386,Z1566,Z1566⟩,⟨(R u15 Z2417 15),Z7216,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3493⟩,⟨⟨Z890,(R Z5562 u120 120),Z890,Z890⟩,⟨(R u4 Z1836 4),Z6733,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2610,(R Z7359 u94 94),Z2610,Z2610⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4564 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,Z5838,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6934,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2877 64),Z7663,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u15 Z499 15),Z5186,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1389,Z6158,Z1389,Z1389⟩,⟨(R Z2293 u124 124),Z7114,(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u14 Z675 14),Z5411,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u96 Z1649 96),Z6466,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u64 Z2460 64),Z7246,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3566⟩,⟨⟨Z940,(R Z5667 u106 106),Z940,Z940⟩,⟨(R u53 Z1888 53),(R Z6769 u94 94),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2663,(R Z7424 u94 94),Z2663,Z2663⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3809,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u87 87),Z5675,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1907 117),Z6781,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2670,Z7439,Z2670,Z2670⟩⟩,⟨⟨Z228,(R Z4586 u106 106),Z228,Z228⟩,⟨(R Z1206 u32 32),Z5846,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2123 121),Z6941,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),Z7675,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z535,(R (R Z5198 u87 87) u106 106),Z535,Z535⟩,⟨Z1394,Z6182,Z1394,Z1394⟩,⟨(R Z2318 u61 61),Z7122,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3257⟩,⟨⟨(R u15 Z707 15),(R Z5427 u120 120),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6486,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u64 Z2470 64),(R Z7252 u94 94),(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3878,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5757 u106 106) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1959,Z6837,Z1959,Z1959⟩,⟨(R u53 Z2725 53),Z7483,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z334,Z4672,Z334,Z334⟩,⟨(R u121 Z1274 121),Z5970,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,(R Z6995 u94 94),Z2198,Z2198⟩,⟨(R u121 Z2943 121),Z7721,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z5257 u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1448,Z6250,Z1448,Z1448⟩,⟨Z2353,Z7165,Z2353,Z2353⟩,Z3337⟩,⟨⟨(R u15 Z723 15),Z5480,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1750,Z6582,Z1750,Z1750⟩,⟨(R Z2503 u128 128),Z7290,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4242 u87 87) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R Z5782 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2008 103),(R Z6891 u94 94),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2748 117),Z7584,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4719 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1334,Z6042,Z1334,Z1334⟩,⟨Z2233,(R Z7043 u94 94),Z2233,Z2233⟩,⟨(R u57 Z3002 57),(R Z7751 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z644,(R Z5324 u124 124),Z644,Z644⟩,⟨(R u62 Z1507 62),Z6330,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z7193,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,Z3424⟩,⟨⟨(R u65 Z845 65),(R Z5507 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z6674,Z1805,Z1805⟩,⟨Z2585,Z7339,Z2585,Z2585⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4394,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1124 u94 94),(R (R Z5811 u120 120) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2054 u39 39),Z6915,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2806,Z7638,Z2806,Z2806⟩⟩,⟨⟨Z436,Z5114,Z436,Z436⟩,⟨Z1370,Z6114,Z1370,Z1370⟩,⟨Z2264,Z7078,Z2264,Z2264⟩,⟨(R u64 Z3069 64),Z7838,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u14 Z662 14),(R Z5393 u120 120),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1571,Z6414,Z1571,Z1571⟩,⟨Z2430,Z7225,Z2430,Z2430⟩,Z3505⟩,⟨⟨Z901,Z5571,Z901,Z901⟩,⟨(R u68 Z1853 68),Z6740,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2635,Z7368,Z2635,Z2635⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z5680,Z970,Z970⟩,⟨(R u117 Z1914 117),Z6788,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2677,(R Z7449 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u14 Z248 14),Z4600,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u96 Z1222 96),Z5856,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2131 u106 106),Z6960,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2930 121),Z7683,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z5208 u87 87),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1415 u32 32),Z6202,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2325,(R Z7128 u94 94),Z2325,Z2325⟩,(R Z3261 u128 128)⟩,⟨⟨(R u15 Z711 15),Z5445,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1692 65),Z6514,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2474 64),Z7259,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3882,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5764 u106 106) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1965,(R Z6844 u94 94),Z1965,Z1965⟩,⟨(R u53 Z2732 53),Z7513,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4682 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),Z5986,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2213,(R Z6999 u94 94),Z2213,Z2213⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7728,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5281 u87 87) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1470 u61 61),Z6274,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u14 Z2357 14),Z7176,(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3352⟩,⟨⟨(R u15 Z731 15),Z5487,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1763 u106 106),Z6614,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7298,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4302 u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,Z5789,Z1088,Z1088⟩,⟨(R u103 Z2021 103),Z6898,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2752 117),(R Z7590 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4727 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,Z6058,Z1338,Z1338⟩,⟨Z2238,Z7050,Z2238,Z2238⟩,⟨(R u57 Z3012 57),(R Z7761 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5339,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u14 Z1517 14),Z6350,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2401,Z7197,Z2401,Z2401⟩,Z3451⟩,⟨⟨Z864,Z5531,Z864,Z864⟩,⟨(R u4 Z1822 4),Z6694,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2600,Z7349,Z2600,Z2600⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4412 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,(R Z5820 u124 124),Z1134,Z1134⟩,⟨(R u103 Z2061 103),(R Z6922 u94 94),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2817 53),(R Z7645 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z464,Z5158,Z464,Z464⟩,⟨Z1376,(R Z6130 u94 94),Z1376,Z1376⟩,⟨Z2268,Z7086,Z2268,Z2268⟩,Z3076⟩,⟨⟨(R u14 Z666 14),Z5402,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 Z1583 96),Z6430,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u103 Z2438 103),Z7234,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3539⟩,⟨⟨Z913,(R (R Z5581 u120 120) u124 124),Z913,Z913⟩,⟨(R u68 Z1860 68),Z6749,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2648,Z7388,Z2648,Z2648⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R Z5698 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,(R Z6808 u94 94),Z1937,Z1937⟩,⟨(R (R Z2713 u120 120) u124 124),Z7458,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4609 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1242 57),(R (R Z5863 u120 120) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2154,Z6973,Z2154,Z2154⟩,⟨(R u121 Z2934 121),(R Z7692 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5219 u87 87) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1421 96),Z6218,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2342,(R Z7133 u94 94),Z2342,Z2342⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u15 Z715 15),(R Z5464 u106 106),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1706,(R Z6538 u94 94),Z1706,Z1706⟩,⟨Z2485,Z7274,Z2485,Z2485⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5770 u106 106) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1970,Z6853,Z1970,Z1970⟩,⟨(R u117 Z2738 117),(R Z7527 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4700 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1302,Z6006,Z1302,Z1302⟩,⟨Z2219,Z7025,Z2219,Z2219⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7735 u94 94),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5294 u87 87) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1485,Z6294,Z1485,Z1485⟩,⟨(R u62 Z2362 62),Z7182,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3359⟩,⟨⟨(R u14 Z773 14),Z5493,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R Z1787 u39 39),Z6634,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7304,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4357 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1103,Z5796,Z1103,Z1103⟩,⟨(R u103 Z2026 103),Z6906,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2759 53),Z7601,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z418 65),Z5074,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1346,Z6078,Z1346,Z1346⟩,⟨Z2242,Z7059,Z2242,Z2242⟩,⟨(R u121 Z3036 121),Z7773,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z654 14),Z5362,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1553,Z6370,Z1553,Z1553⟩,⟨(R u15 Z2411 15),(R Z7205 u94 94),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3488⟩,⟨⟨Z885,(R Z5556 u124 124),Z885,Z885⟩,⟨(R u4 Z1831 4),Z6725,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2606,(R Z7356 u94 94),Z2606,Z2606⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4512,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1151,(R (R Z5832 u120 120) u124 124),Z1151,Z1151⟩,⟨(R Z2082 u120 120),Z6929,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7649 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5177,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1386,Z6146,Z1386,Z1386⟩,⟨(R Z2290 u106 106),Z7105,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u64 (R u62 Z3170 62) 64)⟩,⟨⟨(R u14 Z670 14),Z5407,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u96 Z1637 96),(R Z6454 u94 94),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2450 u79 79),Z7243,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3547⟩,⟨⟨Z922,(R Z5664 u106 106),Z922,Z922⟩,⟨Z1865,Z6760,Z1865,Z1865⟩,⟨Z2660,Z7395,Z2660,Z2660⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z5706 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1950,Z6827,Z1950,Z1950⟩,⟨(R (R Z2717 u120 120) u124 124),Z7476,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z281,Z4656,Z281,Z281⟩,⟨(R u121 Z1265 121),Z5954,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2162,(R Z6982 u94 94),Z2162,Z2162⟩,⟨(R u121 Z2939 121),Z7701,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z5234 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1431 96),Z6234,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2347,Z7142,Z2347,Z2347⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u15 Z719 15),(R (R Z5469 u106 106) u120 120),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1735,(R Z6554 u94 94),Z1735,Z1735⟩,⟨Z2493,Z7284,Z2493,Z2493⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4198 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5775 u106 106) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,Z6878,Z1974,Z1974⟩,⟨(R u117 Z2743 117),Z7576,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4711 u120 120) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,Z6022,Z1316,Z1316⟩,⟨Z2223,Z7034,Z2223,Z2223⟩,⟨(R u121 Z2981 121),(R Z7739 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R (R Z5307 u87 87) u120 120) u124 124),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R Z1497 u94 94),(R Z6310 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u14 Z2366 14),Z7189,(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3413⟩,⟨⟨Z811,(R Z5499 u120 120),Z811,Z811⟩,⟨Z1793,Z6654,Z1793,Z1793⟩,⟨Z2572,Z7330,Z2572,Z2572⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4366,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1115,Z5802,Z1115,Z1115⟩,⟨Z2030,Z6911,Z2030,Z2030⟩,⟨(R u53 Z2763 53),Z7627,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z427 65),Z5087,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1363,Z6094,Z1363,Z1363⟩,⟨Z2246,Z7071,Z2246,Z2246⟩,⟨(R u121 Z3040 121),Z7813,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u14 Z658 14),(R Z5381 u106 106),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u15 Z1567 15),Z6394,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2420 15),(R Z7217 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3495⟩,⟨⟨Z891,(R Z5563 u124 124),Z891,Z891⟩,⟨(R u4 Z1837 4),Z6736,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2611,(R Z7360 u94 94),Z2611,Z2611⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4570 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1186,(R Z5839 u120 120),Z1186,Z1186⟩,⟨(R u57 Z2091 57),Z6935,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 Z2879 64),Z7665,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z5187 u120 120) u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1390,Z6162,Z1390,Z1390⟩,⟨(R (R Z2294 u106 106) u124 124),Z7116,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3211⟩,⟨⟨(R u14 Z676 14),(R (R Z5412 u120 120) u124 124),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6470,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2465,(R Z7248 u94 94),Z2465,Z2465⟩,Z3570⟩,⟨⟨Z941,(R (R Z5668 u106 106) u120 120),Z941,Z941⟩,⟨(R u53 Z1891 53),Z6770,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2665,Z7428,Z2665,Z2665⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z967,(R Z5676 u120 120),Z967,Z967⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6782,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2671,Z7440,Z2671,Z2671⟩⟩,⟨⟨(R u14 Z237 14),(R Z4588 u106 106),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R Z1207 u32 32),(R (R Z5847 u120 120) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2125 121),Z6942,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),Z7676,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z5204 u87 87) u120 120),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1396,Z6186,Z1396,Z1396⟩,⟨(R Z2319 u61 61),Z7123,(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u15 Z708 15),(R Z5428 u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1659,(R Z6494 u94 94),Z1659,Z1659⟩,⟨(R u64 Z2471 64),(R Z7253 u94 94),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3879,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5758 u106 106) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1961,(R Z6839 u94 94),Z1961,Z1961⟩,⟨(R u53 Z2728 53),Z7486,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4674,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1276 121),Z5974,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z6996 u94 94),Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z7723,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5273 u87 87) u106 106) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1449,(R Z6254 u94 94),Z1449,Z1449⟩,⟨(R u62 Z2354 62),Z7167,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3339⟩,⟨⟨(R u15 Z724 15),Z5481,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1760 u106 106),Z6602,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2504 u128 128),Z7295,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4244 u87 87) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5783 u106 106) u120 120) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2009 103),Z6892,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2749 117),Z7585,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4720 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1335 u94 94),Z6046,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2234,Z7044,Z2234,Z2234⟩,⟨(R u57 Z3003 57),(R Z7757 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z645,Z5332,Z645,Z645⟩,⟨(R u14 Z1508 14),Z6334,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R Z2398 u78 78) u126 126),Z7194,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,Z3427⟩,⟨⟨(R u65 Z849 65),(R Z5522 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1808 103),Z6678,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2597,Z7340,Z2597,Z2597⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4406 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1126 u94 94),(R Z5813 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2055 u39 39),Z6917,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2807 53),Z7641,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z440,Z5137,Z440,Z440⟩,⟨Z1372,Z6118,Z1372,Z1372⟩,⟨Z2265,Z7079,Z2265,Z2265⟩,⟨(R u64 Z3070 64),Z7840,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u14 Z663 14),(R Z5394 u124 124),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u15 Z1572 15),Z6418,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u103 Z2432 103),(R Z7228 u94 94),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3531⟩,⟨⟨Z903,(R Z5573 u120 120),Z903,Z903⟩,⟨(R u68 Z1854 68),Z6744,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2639,Z7379,Z2639,Z2639⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R Z5683 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1917 117),Z6789,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2678,(R Z7450 u94 94),Z2678,Z2678⟩⟩,⟨⟨Z251,Z4604,Z251,Z251⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z5857 u120 120) u124 124),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2147,(R Z6961 u94 94),Z2147,Z2147⟩,⟨(R u121 Z2931 121),Z7685,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z546,(R Z5213 u87 87),Z546,Z546⟩,⟨(R Z1417 u32 32),Z6206,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2328,(R Z7129 u94 94),Z2328,Z2328⟩,Z3263⟩,⟨⟨(R u15 Z712 15),Z5447,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1694 65),Z6518,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2481,Z7261,Z2481,Z2481⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3883,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5765 u106 106) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,(R Z6845 u94 94),Z1966,Z1966⟩,⟨(R u53 Z2735 53),Z7516,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4694 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,(R Z5990 u94 94),Z1288,Z1288⟩,⟨Z2215,Z7003,Z2215,Z2215⟩,⟨(R u57 Z2949 57),Z7730,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5282 u87 87) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1471 u61 61),Z6278,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z7177,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3353⟩,⟨⟨Z758,Z5489,Z758,Z758⟩,⟨(R Z1764 u106 106),Z6618,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7301,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4314,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1090,(R Z5792 u120 120),Z1090,Z1090⟩,⟨(R u103 Z2022 103),Z6901,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2754 53),(R Z7591 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z387,(R Z4728 u124 124),Z387,Z387⟩,⟨(R Z1339 u94 94),(R Z6062 u94 94),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2239,Z7053,Z2239,Z2239⟩,⟨(R u57 Z3013 57),(R Z7763 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5354,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u62 Z1518 62),Z6358,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2402,Z7198,Z2402,Z2402⟩,Z3456⟩,⟨⟨Z873,(R (R Z5547 u106 106) u120 120),Z873,Z873⟩,⟨(R u4 Z1825 4),Z6716,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2601,(R Z7353 u94 94),Z2601,Z2601⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4418,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,Z5822,Z1135,Z1135⟩,⟨(R u103 Z2065 103),Z6923,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2819 53),(R Z7646 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z487 u78 78),Z5165,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1377,Z6134,Z1377,Z1377⟩,⟨Z2273,Z7089,Z2273,Z2273⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u14 Z667 14),Z5403,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u96 Z1586 96),Z6434,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2439,Z7235,Z2439,Z2439⟩,Z3540⟩,⟨⟨Z914,(R Z5583 u120 120),Z914,Z914⟩,⟨(R u68 Z1862 68),(R Z6754 u94 94),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2649,Z7389,Z2649,Z2649⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z5701,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1942,(R Z6819 u94 94),Z1942,Z1942⟩,⟨(R (R Z2714 u120 120) u124 124),Z7471,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨Z277,(R Z4612 u124 124),Z277,Z277⟩,⟨(R u57 Z1248 57),(R Z5865 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2157,Z6976,Z2157,Z2157⟩,⟨(R u121 Z2936 121),(R Z7693 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5221 u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1423,Z6220,Z1423,Z1423⟩,⟨Z2344,(R Z7134 u94 94),Z2344,Z2344⟩,(R u64 Z3269 64)⟩,⟨⟨(R u15 Z716 15),(R Z5465 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1712,(R Z6549 u94 94),Z1712,Z1712⟩,⟨Z2487,Z7279,Z2487,Z2487⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4156,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5771 u106 106) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1971,Z6870,Z1971,Z1971⟩,⟨(R u117 Z2740 117),(R Z7529 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4708,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1305,Z6010,Z1305,Z1305⟩,⟨Z2220,Z7028,Z2220,Z2220⟩,⟨(R u57 Z2954 57),(R Z7736 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5295 u87 87) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1487,Z6298,Z1487,Z1487⟩,⟨(R u14 Z2363 14),Z7184,(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3375⟩,⟨⟨(R u96 Z803 96),Z5494,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1788 u39 39),Z6638,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7305,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4358 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1105,Z5797,Z1105,Z1105⟩,⟨(R u103 Z2027 103),(R Z6907 u94 94),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2760 53),Z7603,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z421 65),Z5079,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1347,Z6082,Z1347,Z1347⟩,⟨Z2243,Z7064,Z2243,Z2243⟩,⟨(R u121 Z3037 121),Z7785,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z655 14),(R Z5376 u106 106),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1564,Z6374,Z1564,Z1564⟩,⟨Z2413,Z7211,Z2413,Z2413⟩,Z3489⟩,⟨⟨Z887,Z5558,Z887,Z887⟩,⟨(R u4 Z1833 4),Z6727,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2607,(R Z7357 u94 94),Z2607,Z2607⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4556 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1154,(R Z5834 u120 120),Z1154,Z1154⟩,⟨Z2083,Z6930,Z2083,Z2083⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7650 u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5179 u120 120),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1387,Z6150,Z1387,Z1387⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7108 u94 94),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R u64 (R u62 Z3171 62) 64)⟩,⟨⟨(R u14 Z671 14),(R Z5408 u120 120),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u96 Z1638 96),(R Z6456 u94 94),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2454,Z7244,Z2454,Z2454⟩,Z3550⟩,⟨⟨Z935,(R Z5665 u106 106),Z935,Z935⟩,⟨Z1871,Z6764,Z1871,Z1871⟩,⟨Z2661,Z7412,Z2661,Z2661⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z5753 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1951,(R Z6829 u94 94),Z1951,Z1951⟩,⟨(R (R Z2718 u120 120) u124 124),Z7477,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4658 u120 120),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1268 121),Z5958,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6983,Z2189,Z2189⟩,⟨(R u121 Z2940 121),Z7707,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5248 u87 87) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1432 96),Z6238,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2348,Z7159,Z2348,Z2348⟩,Z3317⟩,⟨⟨(R u15 Z720 15),(R Z5472 u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1736,(R Z6562 u94 94),Z1736,Z1736⟩,⟨Z2495,Z7285,Z2495,Z2495⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4214 u87 87) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5776 u106 106) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1975,Z6884,Z1975,Z1975⟩,⟨(R u117 Z2744 117),(R Z7578 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4712 u120 120) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1328,Z6030,Z1328,Z1328⟩,⟨Z2224,Z7038,Z2224,Z2224⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7743 u94 94),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R (R Z5309 u87 87) u120 120),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R Z1498 u94 94),Z6318,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7190,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3417⟩,⟨⟨(R u1 Z814 1),(R Z5500 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1796 103),Z6658,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2576,(R Z7333 u94 94),Z2576,Z2576⟩,Z3694⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4368,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1118,(R Z5804 u124 124),Z1118,Z1118⟩,⟨(R Z2051 u39 39),Z6912,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 Z2785 117),Z7628,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5098 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1364,Z6102,Z1364,Z1364⟩,⟨Z2248,(R Z7072 u94 94),Z2248,Z2248⟩,⟨(R u121 Z3041 121),Z7821,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u14 Z659 14),(R Z5386 u120 120),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1568,Z6402,Z1568,Z1568⟩,⟨(R Z2422 u39 39),Z7221,(R Z2422 u39 39),(R Z2422 u39 39)⟩,Z3496⟩,⟨⟨Z894,Z5565,Z894,Z894⟩,⟨(R u4 Z1838 4),Z6737,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,Z7364,Z2613,Z2613⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4572 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1189,(R Z5840 u124 124),Z1189,Z1189⟩,⟨(R u57 Z2093 57),(R Z6936 u94 94),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2914 57),Z7667,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z517,(R Z5189 u120 120),Z517,Z517⟩,⟨Z1391,Z6170,Z1391,Z1391⟩,⟨Z2295,(R Z7118 u94 94),Z2295,Z2295⟩,(R u64 Z3218 64)⟩,⟨⟨(R u14 Z677 14),(R Z5414 u120 120),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6474,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u64 Z2466 64),(R Z7249 u94 94),(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3574⟩,⟨⟨Z942,(R (R Z5669 u106 106) u124 124),Z942,Z942⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6774,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2666,Z7431,Z2666,Z2666⟩,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27029 ok27029)
