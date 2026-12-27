import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s25563 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16913105031) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 138550545612852) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 1022418282294476848) (lf 7047028805) (lf 7047028805)) (node (lf 1728691) (lf 1153024869840420902) (lf 1728691) (lf 1728691))) (node (node (lf 9597722763) (lf 918829993038299180) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 138552291197006) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085573321) (lf 1153006176397639692) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195139) (lf 8560262135479863541828) (lf 3195139) (lf 3195139))) (node (node (lf 434197) (lf 1026915281094344748) (lf 434197) (lf 434197)) (node (lf 9002857885867424645268) (lf 1144037465016746070) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 141302345375905) (lf 7674539170375017906196) (lf 141302345375905) (lf 141302345375905)) (lf 3260753)) (node (node (lf 172045) (lf 123156980236334) (lf 172045) (lf 172045)) (node (lf 12819325103) (lf 1022405085738827788) (lf 12819325103) (lf 12819325103)) (node (lf 109412288176133264657432618) (lf 1153035863883120662) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 94565516541959))) (node (node (node (lf 1597575) (lf 119861129814102) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 981897980947316794) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 140754334220348) (lf 13758980291) (lf 13758980291)) (node (lf 8523800679) (lf 7674701315354766327856) (lf 8523800679) (lf 8523800679))) (node (node (lf 918828891648401540) (lf 9371756731943835041836) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7583703081) (lf 16913268940) (lf 7583703081) (lf 7583703081)) (node (lf 729157) (lf 1153018271025725452) (lf 729157) (lf 729157)) (lf 3326223)) (node (node (lf 14429642899) (lf 7896017207143898185774) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974287171734) (lf 15034171504) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 107598678076771388835266596) (lf 7010501419716539875348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539301)) (node (node (lf 104464343318670) (lf 8412553066105004310580) (lf 104464343318670) (lf 104464343318670)) (node (lf 4094107681) (lf 1022408384810631188) (lf 4094107681) (lf 4094107681)) (node (lf 7584194605) (lf 1153035864151556122) (lf 7584194605) (lf 7584194605)) (lf 123156980342830))) (node (node (node (lf 122887) (lf 15033475192) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 123159933567034) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 1044959922079203408) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1007675) (lf 1153024871048380472) (lf 1007675) (lf 1007675))) (node (node (lf 2214731789) (lf 112161729740844) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 139654889832574) (lf 3959840787) (lf 3959840787)) (node (lf 119311441649815) (lf 1153003977508569102) (lf 119311441649815) (lf 119311441649815)) (lf 3440941)) (node (node (lf 14563877015) (lf 837765196256067630) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559963) (lf 139652607492216) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407277777063) (lf 8560117993903508357140) (lf 131407277777063) (lf 131407277777063)) (lf 3359091)) (node (node (lf 88253503491431971867082756) (lf 927840486801653812) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907571876035) (lf 1044959918186889238) (lf 125907571876035) (lf 125907571876035)) (node (lf 8523735119) (lf 7010591498306157215776) (lf 8523735119) (lf 8523735119)) (lf 1026919680013271092))) (node (node (node (lf 1384583) (lf 138553900974087) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486564) (lf 9371972912422530613306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967695) (lf 6051198665889813790732) (lf 131405666967695) (lf 131405666967695)) (node (lf 14093884496544902529086) (lf 1153030368875036732) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7674638256168252850316) (lf 9371909854331165917228) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93091568025198314593337364) (lf 138552290443342) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159866687688) (lf 1153025967741452302) (lf 123159866687688) (lf 123159866687688)) (lf 3440955)) (node (node (lf 2214813709) (lf 9371873826633658515502) (lf 2214813709) (lf 2214813709)) (node (lf 499765) (lf 1144039658134306916) (lf 499765) (lf 499765)) (node (lf 66527500738633) (lf 1153035863748902932) (lf 66527500738633) (lf 66527500738633)) (lf 3408255)) (node (node (lf 10846892702916925472774) (lf 138553096306740) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118211393151171) (lf 1022420480244023328) (lf 118211393151171) (lf 118211393151171)) (node (lf 974947) (lf 8560172043696106668064) (lf 974947) (lf 974947)) (lf 102263642062906)))) (node (node (node (node (lf 286731) (lf 139651668041854) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 1144052855897833524) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 1044959919931719728) (lf 13490512069) (lf 13490512069)) (node (lf 991349) (lf 7969822198936891752496) (lf 991349) (lf 991349))) (node (node (lf 10403045515) (lf 8412499018511429255212) (lf 10403045515) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 1026938376475672662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 941365585509941392) (lf 6936696424625011425292) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3547567) (lf 140750776680518) (lf 3547567) (lf 3547567))) (node (node (lf 98966046916740) (lf 1035922480349102124) (lf 98966046916740) (lf 98966046916740)) (node (lf 16577454265) (lf 1035945569556414550) (lf 16577454265) (lf 16577454265)) (node (lf 140752589553824) (lf 6493974571253223391252) (lf 140752589553824) (lf 140752589553824)) (lf 3424597)) (node (node (lf 10805797007) (lf 1135033561612337198) (lf 10805797007) (lf 10805797007)) (node (lf 140200551866543) (lf 1022398488803180558) (lf 140200551866543) (lf 140200551866543)) (node (lf 1941707) (lf 6936696432321592819738) (lf 1941707) (lf 1941707)) (lf 94566053412871))) (node (node (node (lf 1335443) (lf 138552827101189) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 927843785336537146) (lf 3959791659) (lf 3959791659)) (node (lf 14698537163) (lf 1022431477776384068) (lf 14698537163) (lf 14698537163)) (node (lf 17114783959) (lf 1153025970023153712) (lf 17114783959) (lf 17114783959))) (node (node (lf 9961593105863934074886) (lf 981886984891351084) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318524526737) (lf 125358016757860) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544308436063285182484) (lf 7010609501709550452748) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 3277079)) (node (node (lf 2214797335) (lf 810743597954924590) (lf 2214797335) (lf 2214797335)) (node (lf 8120639513) (lf 1035953273251348580) (lf 8120639513) (lf 8120639513)) (node (lf 134705543946405) (lf 6789194534027151147028) (lf 134705543946405) (lf 134705543946405)) (lf 3457383)) (node (node (lf 15100813465) (lf 1135009372758818868) (lf 15100813465) (lf 15100813465)) (node (lf 1441185969646010400) (lf 1022425976996937748) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 15906676909) (lf 6936714450018637217824) (lf 15906676909) (lf 15906676909)) (lf 95666438078510))) (node (node (node (lf 1171591) (lf 1035953267681312868) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 119859250659386) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523139599) (lf 140752723837016) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056379) (lf 1153025970560024632) (lf 2056379) (lf 2056379))) (node (node (lf 5436088337) (lf 8412643133699505373228) (lf 5436088337) (lf 5436088337)) (node (lf 1532083) (lf 963883578008715342) (lf 1532083) (lf 1532083)) (node (lf 972895731106496662) (lf 7010483402019495477262) (lf 972895731106496662) (lf 972895731106496662)) (lf 3440943)) (node (node (lf 12416458905) (lf 119860459061294) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 125359358935140) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076870068535266394310) (lf 7305757411287486660628) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3252619)) (node (node (lf 99517413499043) (lf 981902378591240244) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412634141899923931268) (lf 1022418280818081818) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911023) (lf 828750298675085344) (lf 16040911023) (lf 16040911023)) (lf 1144013270325116980))) (node (node (node (lf 1384581) (lf 8926462064) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488437388) (lf 9371981919621785370682) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936862535504150670) (lf 6936642381429482881036) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153061709118619886) (lf 140750105591868) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1812127763) (lf 119858311069740) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 1144052857642664014) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159866572952) (lf 1153040261392826382) (lf 123159866572952) (lf 123159866572952)) (lf 3375425)) (node (node (lf 4093861909) (lf 963865985822670894) (lf 4093861909) (lf 4093861909)) (node (lf 139100906021037) (lf 126451891175526) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608659625) (lf 6493974572352735019030) (lf 128108608659625) (lf 128108608659625)) (lf 783720902088310828)) (node (node (lf 11745435815) (lf 123157382823988) (lf 11745435815) (lf 11745435815)) (node (lf 7896134315035445444742) (lf 1022431475360464928) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 111830139851395718072385586) (lf 140748226543648) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1144016568994218042)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026933973664432206) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 123158994042938) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 1022435875017654328) (lf 14027399365) (lf 14027399365)) (node (lf 958517) (lf 7010609521500759752752) (lf 958517) (lf 958517))) (node (node (lf 1155085) (lf 9371729710346070769708) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 1144031966787518550) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 720652912501719052) (lf 14698602707) (lf 14698602707)) (node (lf 3227913) (lf 140751984640088) (lf 3227913) (lf 3227913))) (node (node (lf 10256777027746147745798) (lf 138550008741932) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819259559) (lf 117655798153302) (lf 12819259559) (lf 12819259559)) (node (lf 1876195) (lf 7305631310497920057364) (lf 1876195) (lf 1876195)) (lf 3277145)) (node (node (lf 12819112079) (lf 138550143025198) (lf 12819112079) (lf 12819112079)) (node (lf 2089151) (lf 1022425976594284558) (lf 2089151) (lf 2089151)) (node (lf 1958059) (lf 1153009475872096282) (lf 1958059) (lf 1958059)) (lf 1144008872412823596))) (node (node (node (lf 106501) (lf 126458468016230) (lf 106501) (lf 106501)) (node (lf 11611234467) (lf 981902378993893434) (lf 11611234467) (lf 11611234467)) (node (lf 8043708269824413548682) (lf 140752723673156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023639) (lf 936845485825196080) (lf 2023639) (lf 2023639))) (node (node (lf 13892706443) (lf 837764096744439852) (lf 13892706443) (lf 13892706443)) (node (lf 97318457409680) (lf 126457528385638) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106488855) (lf 1153025967607234572) (lf 48934106488855) (lf 48934106488855)) (lf 3227941)) (node (node (lf 3825410069) (lf 918836590242381870) (lf 3825410069) (lf 3825410069)) (node (lf 101716906541208) (lf 126458467844198) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003056068993060733092) (lf 792714904586289172) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457387)) (node (node (lf 2617548835) (lf 119860459110452) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1044959918052671508) (lf 13356277955) (lf 13356277955)) (node (lf 1957999) (lf 7010555469509138186272) (lf 1957999) (lf 1957999)) (lf 1144009971924451374))) (node (node (node (lf 139269) (lf 125352379449351) (lf 139269) (lf 139269)) (node (lf 103915728511141) (lf 123157785477178) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232104534031) (lf 140754334580840) (lf 52232104534031) (lf 52232104534031)) (node (lf 1153060609606975724) (lf 1153040264211398712) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11879456911) (lf 1135020367338389548) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 1035947774887903310) (lf 12550824083) (lf 12550824083)) (node (lf 1108003719927611542) (lf 1153012773601722382) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3391797)) (node (node (lf 3959644171) (lf 112161863958574) (lf 3959644171) (lf 3959644171)) (node (lf 1548349) (lf 16913268848) (lf 1548349) (lf 1548349)) (node (lf 1908841) (lf 7305766418486741418004) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 125905692598437) (lf 963869284357554228) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 1022431474957811738) (lf 1630279) (lf 1630279)) (node (lf 1144045712428351662) (lf 8560136014899087638560) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 927843786880041018))) (node (node (node (lf 1646737) (lf 139646903238768) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 138550948331578) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071970524325265550) (lf 666609716973174796) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1148555360443678910) (lf 972881979425620030) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013707411) (lf 1026943871886327852) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 119861129707606) (lf 134702591025301) (lf 134702591025301)) (node (lf 1126020317460381850) (lf 6124994653782087483412) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3522881)) (node (node (lf 499739) (lf 1026940573485662254) (lf 499739) (lf 499739)) (node (lf 138551150198964) (lf 1144040757646000230) (lf 138551150198964) (lf 138551150198964)) (node (lf 1049465172316979368) (lf 6789149499130388987926) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 112161729863724)) (node (node (lf 127005338427555) (lf 1026919678603984948) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489704943750) (lf 140752723378208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007219) (lf 8560081973902582349860) (lf 2007219) (lf 2007219)) (lf 15034056709)))) (node (node (node (node (lf 1597573) (lf 113258758275150) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 112162669264954) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 140754334187576) (lf 15638077641) (lf 15638077641)) (node (lf 2023543) (lf 7969840213335401267248) (lf 2023543) (lf 2023543))) (node (node (lf 112711552868493) (lf 981883686356418604) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695688749) (lf 16913219788) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569875) (lf 7010555458514021908492) (lf 14698569875) (lf 14698569875)) (lf 3195149)) (node (node (lf 1253527) (lf 1144052855360962604) (lf 1253527) (lf 1253527)) (node (lf 855785096216887446) (lf 1144031961552978006) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1876069) (lf 8560009907512451268628) (lf 1876069) (lf 1876069)) (lf 3342687)) (node (node (lf 12819030159) (lf 7600896326860307644468) (lf 12819030159) (lf 12819030159)) (node (lf 4228325425) (lf 140754333843470) (lf 4228325425) (lf 4228325425)) (node (lf 1663147) (lf 1153022670011826202) (lf 1663147) (lf 1663147)) (lf 112161864081454))) (node (node (node (lf 1155205) (lf 16913219717) (lf 1155205) (lf 1155205)) (node (lf 12550791339) (lf 963872582355566650) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 124807858077766) (lf 130306155323533) (lf 130306155323533)) (node (lf 13872496543863466164280) (lf 140749300285488) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1140973581) (lf 123158993928236) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 16913105008) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 7010429358823966933006) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260711)) (node (node (lf 5973155865) (lf 1008908582789791790) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 14630715504) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 108203214782563847118798918) (lf 7010591491709087449108) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441009)) (node (node (lf 1351717) (lf 112162266611764) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 1022424877619511318) (lf 14161600707) (lf 14161600707)) (node (lf 7584210991) (lf 792721501656055840) (lf 7584210991) (lf 7584210991)) (lf 963869285364187188))) (node (node (node (lf 598041) (lf 126452763590758) (lf 598041) (lf 598041)) (node (lf 130304007577741) (lf 8486529196882861523002) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300615) (lf 7674485122781442850828) (lf 114912858300615) (lf 114912858300615)) (node (lf 1139548161054703804) (lf 7969876248729490063420) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14026940557) (lf 8412679162496524402732) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286613) (lf 1144034165944991822) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120901657) (lf 1153018271159943182) (lf 8120901657) (lf 8120901657)) (lf 3277113)) (node (node (lf 14698111115) (lf 1008919577906233390) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 1135033565236215908) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642343) (lf 8560145015501272629268) (lf 66528037642343) (lf 66528037642343)) (lf 3219847)) (node (node (lf 8412526037914533249156) (lf 1026940573888315444) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 1022407286104293408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13577312605488510795824) (lf 7969849211738563002400) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1035930177802911802))) (node (node (node (lf 7379454317793767374980) (lf 139646433427463) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 123159128408142) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396716465226540187664) (lf 5903651734897633214476) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17249059040) (lf 8560181070686570725444) (lf 17249059040) (lf 17249059040))) (node (node (lf 12013756563) (lf 138553498894380) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 1035951073959657558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 192422991355990) (lf 5903651739295679725588) (lf 192422991355990) (lf 192422991355990)) (lf 3457359)) (node (node (lf 4093911053) (lf 138553096257582) (lf 4093911053) (lf 4093911053)) (node (lf 4228341807) (lf 139654889193584) (lf 4228341807) (lf 4228341807)) (node (lf 909411) (lf 7305757412386998288406) (lf 909411) (lf 909411)) (lf 1026915281966759980)) (node (node (lf 1384489) (lf 1035926878395613236) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 140754334023716) (lf 5973286983) (lf 5973286983)) (node (lf 2023603) (lf 8560081975002093977638) (lf 2023603) (lf 2023603)) (lf 13691297904))))) (node (node (node (node (node (lf 548869) (lf 139651667968005) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 1144013269855240244) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 1022424879364341808) (lf 5973352521) (lf 5973352521)) (node (lf 9224480056518695862450) (lf 6936804530807277813808) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403029131) (lf 7895990184446622285868) (lf 10403029131) (lf 10403029131)) (node (lf 131404458762415) (lf 1144027568741007438) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709085573265) (lf 6125039685380314759180) (lf 123709085573265) (lf 123709085573265)) (node (lf 3260675) (lf 140750642462788) (lf 3260675) (lf 3260675))) (node (node (lf 810731505810817156) (lf 1135032461966475308) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819308723) (lf 8486529212276024311894) (lf 12819308723) (lf 12819308723)) (node (lf 140752589619408) (lf 693635712783958036) (lf 140752589619408) (lf 140752589619408)) (lf 3293521)) (node (node (lf 499733) (lf 138553498910766) (lf 499733) (lf 499733)) (node (lf 1564859) (lf 1022418279878557708) (lf 1564859) (lf 1564859)) (node (lf 1958125) (lf 1153049058022850582) (lf 1958125) (lf 1958125)) (lf 94567060602924))) (node (node (node (lf 1204363) (lf 119861129830486) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123428) (lf 1008919578711539770) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698520779) (lf 1022424880303865918) (lf 14698520779) (lf 14698520779)) (node (lf 8523800663) (lf 7969849220534656024624) (lf 8523800663) (lf 8523800663))) (node (node (lf 1171471) (lf 918836590108164140) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 139653010784382) (lf 7583703057) (lf 7583703057)) (node (lf 729109) (lf 828739303558807564) (lf 729109) (lf 729109)) (lf 3162391)) (node (node (lf 1761431) (lf 981883686490636334) (lf 1761431) (lf 1761431)) (node (lf 1107989973884518550) (lf 15034171512) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 130307766132901) (lf 7231862348601457147924) (lf 130307766132901) (lf 130307766132901)) (lf 3359079)) (node (node (lf 104464343285902) (lf 8486340042399976734772) (lf 104464343285902) (lf 104464343285902)) (node (lf 4094042145) (lf 1022413882368851988) (lf 4094042145) (lf 4094042145)) (node (lf 7315693613) (lf 1153049058291286042) (lf 7315693613) (lf 7315693613)) (lf 123156980359214))) (node (node (node (lf 188423) (lf 15033491576) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1026940574290968634) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027648652) (lf 124809066037336) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2072827) (lf 7674701319752812838968) (lf 2072827) (lf 2072827))) (node (node (lf 3288473613) (lf 1144026467081895980) (lf 3288473613) (lf 3288473613)) (node (lf 1482931) (lf 981902380336070734) (lf 1482931) (lf 1482931)) (node (lf 118211661586583) (lf 6051252710184853962766) (lf 118211661586583) (lf 118211661586583)) (lf 3457325)) (node (node (lf 10805780629) (lf 1135009372356165678) (lf 10805780629) (lf 10805780629)) (node (lf 103916399648923) (lf 139654889947262) (lf 103916399648923) (lf 103916399648923)) (node (lf 135805324288167) (lf 1153022669609173012) (lf 135805324288167) (lf 135805324288167)) (lf 3391859)) (node (node (lf 88255274378863047984037892) (lf 927840487338524724) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 140754333909014) (lf 125907840311491) (lf 125907840311491)) (node (lf 8523735087) (lf 7305739403486046912544) (lf 8523735087) (lf 8523735087)) (lf 98964972896308))) (node (node (node (lf 1646727) (lf 138553901244518) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 1035930176393625658) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 6124985642184786214924) (lf 113813078204559) (lf 113813078204559)) (node (lf 14093884496544902398014) (lf 1153035866433257532) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1204243) (lf 123159933452332) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 1144027563506401358) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123159866687640) (lf 1153029266276384782) (lf 123159866687640) (lf 123159866687640)) (lf 3473723)) (node (node (lf 4093911067) (lf 981902378188587054) (lf 4093911067) (lf 4093911067)) (node (lf 499757) (lf 138553766903908) (lf 499757) (lf 499757)) (node (lf 66527500738601) (lf 972858889681436692) (lf 66527500738601) (lf 66527500738601)) (lf 3441023)) (node (node (lf 10847144904496058220550) (lf 1144034164200161332) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127007486173379) (lf 1022421579755667488) (lf 127007486173379) (lf 127007486173379)) (node (lf 974899) (lf 8560226086891635212320) (lf 974899) (lf 974899)) (lf 138550948438074)))) (node (node (node (node (lf 548875) (lf 963883579015348302) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 927853685907243066) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 1022424879901212728) (lf 14027399367) (lf 14027399367)) (node (lf 8121131061) (lf 828759094768107568) (lf 8121131061) (lf 8121131061))) (node (node (lf 11476885643) (lf 783720900679024684) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 117661435297878) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229187940496) (lf 7010483400919983849484) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3383707) (lf 8560262142076933308496) (lf 3383707) (lf 3383707))) (node (node (lf 98966248267908) (lf 1135033561478119468) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416508055) (lf 1035945570093285462) (lf 12416508055) (lf 12416508055)) (node (lf 1153045214162190496) (lf 6789122476433113088020) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3359063)) (node (node (lf 12819112091) (lf 95665565597742) (lf 12819112091) (lf 12819112091)) (node (lf 17114325179) (lf 1022399588314824718) (lf 17114325179) (lf 17114325179)) (node (lf 1941675) (lf 7305631313796454940698) (lf 1941675) (lf 1941675)) (lf 94567060668460))) (node (node (node (lf 1597587) (lf 138552827486294) (lf 1597587) (lf 1597587)) (node (lf 3020251147) (lf 927843785873408058) (lf 3020251147) (lf 3020251147)) (node (lf 13893197963) (lf 1022435875822960708) (lf 13893197963) (lf 13893197963)) (node (lf 2089207) (lf 1153029268558086192) (lf 2089207) (lf 2089207))) (node (node (lf 11745239183) (lf 1008908582655574060) (lf 11745239183) (lf 11745239183)) (node (lf 797232803100295312) (lf 138553767592036) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 1153024868095590412) (lf 1761367) (lf 1761367)) (lf 3293463)) (node (node (lf 3825410071) (lf 810743598491795502) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289616048152) (lf 125358956281956) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9003074085041039229124) (lf 6936768486617095995412) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309929)) (node (node (lf 15100813457) (lf 9371783757939645825076) (lf 15100813457) (lf 15100813457)) (node (lf 1441185969645944864) (lf 1022431474555158548) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 16980484301) (lf 7305658338692754096160) (lf 16980484301) (lf 16980484301)) (lf 95665565057031))) (node (node (node (lf 1237127) (lf 125353251962980) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307602444) (lf 138553096355898) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232238784583) (lf 17180680286) (lf 52232238784583) (lf 52232238784583)) (node (lf 141304224719037) (lf 7969876246530466807864) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5436219409) (lf 8486430109994477797420) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 1135024767666667598) (lf 1466531) (lf 1466531)) (node (lf 1108004270019068054) (lf 7674566188674247294990) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3457327)) (node (node (lf 14563942553) (lf 123158993944622) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 1144039664711090276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076870068535266394278) (lf 7969840197942238478356) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375481)) (node (node (lf 125905692565667) (lf 1008923976355463220) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026930679425286276) (lf 1022420479841370138) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114718415) (lf 8560118000500578123808) (lf 17114718415) (lf 17114718415)) (lf 1144013270459334708))) (node (node (node (lf 1646725) (lf 9060679792) (lf 1646725) (lf 1646725)) (node (lf 1433647) (lf 102262635364410) (lf 1433647) (lf 1433647)) (node (lf 8781587041621250719886) (lf 7010429357724455305228) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445881521099734106302) (lf 1153049060572987452) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3422773267) (lf 119858311135276) (lf 3422773267) (lf 3422773267)) (node (lf 103916265447573) (lf 123159933796438) (lf 103916265447573) (lf 103916265447573)) (node (lf 137453652033738) (lf 140747018584078) (lf 137453652033738) (lf 137453652033738)) (lf 3408193)) (node (node (lf 221205) (lf 1135024765519183918) (lf 221205) (lf 221205)) (node (lf 139100905971885) (lf 138553901056102) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108541542600) (lf 6789122477532624715798) (lf 128108541542600) (lf 128108541542600)) (lf 783720902222528556)) (node (node (lf 127005338443943) (lf 123157382889524) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486430125394151096454) (lf 1022435873407041568) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023669) (lf 6789194542823244169252) (lf 2023669) (lf 2023669)) (lf 113263388958798)))) (node (node (node (node (lf 1138821) (lf 1035941172919189582) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 1026932877709574202) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 124806918553656) (lf 14564270277) (lf 14564270277)) (node (lf 16980549861) (lf 7231970450385677025328) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887652990688889487364) (lf 6862999537914772619308) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 15034171596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 8560009903114404757516) (lf 14430134467) (lf 14430134467)) (node (lf 3260681) (lf 140753058463838) (lf 3260681) (lf 3260681))) (node (node (lf 1252047977019793414) (lf 1144008871808729132) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12013854871) (lf 138552827314262) (lf 12013854871) (lf 12013854871)) (node (lf 1892579) (lf 7674566191972782178324) (lf 1892579) (lf 1892579)) (lf 3244383)) (node (node (lf 10403111055) (lf 1144009971320422446) (lf 10403111055) (lf 10403111055)) (node (lf 17114325167) (lf 1022431474152505358) (lf 17114325167) (lf 17114325167)) (node (lf 1859787) (lf 7010555466210603302938) (lf 1859787) (lf 1859787)) (lf 810743599364210734))) (node (node (node (lf 172037) (lf 14630822000) (lf 172037) (lf 172037)) (node (lf 12550774955) (lf 1008923976758116410) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082885) (lf 140754334285892) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528306077785) (lf 1153035865627951152) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892968591) (lf 1135009372221947948) (lf 13892968591) (lf 13892968591)) (node (lf 97318457376912) (lf 138553901809766) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232641372183) (lf 1153035863212032012) (lf 52232641372183) (lf 52232641372183)) (lf 3309861)) (node (node (lf 5972893717) (lf 7600896323561772761134) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 126458467909734) (lf 1531963) (lf 1531963)) (node (lf 9003074083391570215076) (lf 8560081965106489327636) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3285391)) (node (node (lf 11208532131) (lf 123158993993780) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 140754333892628) (lf 13624713411) (lf 13624713411)) (node (lf 7584211047) (lf 7305703374689027883040) (lf 7584211047) (lf 7584211047)) (lf 837768495663366196))) (node (node (node (lf 204817) (lf 138553767010404) (lf 204817) (lf 204817)) (node (lf 97318390243469) (lf 123157785542714) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104501263) (lf 5460875833932270125068) (lf 52232104501263) (lf 52232104501263)) (node (lf 9445872513900345131196) (lf 140749837156408) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14026940559) (lf 9371873825534146887724) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 119860592771150) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 6936768483318561112078) (lf 1777753) (lf 1777753)) (lf 3424565)) (node (node (lf 12550627475) (lf 138552156733486) (lf 12550627475) (lf 12550627475)) (node (lf 4094124085) (lf 16913268856) (lf 4094124085) (lf 4094124085)) (node (lf 62129454243941) (lf 7674701299961603538964) (lf 62129454243941) (lf 62129454243941)) (lf 3473785)) (node (node (lf 125906229502117) (lf 1135024765921837108) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834057990211) (lf 1022435873004388378) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454063665) (lf 1153024869437767712) (lf 62129454063665) (lf 62129454063665)) (lf 963872583899070522))) (node (node (node (lf 1384601) (lf 139647037456496) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 1144016568390189114) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 8559955859918876213260) (lf 1712209) (lf 1712209)) (node (lf 141304359002337) (lf 1153040264614051902) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14161191059) (lf 1035951071141085228) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 138553096585302) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126020317460381850) (lf 6789077440436839301140) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3547567)) (node (node (lf 2214764557) (lf 1035947772740419630) (lf 2214764557) (lf 2214764557)) (node (lf 138551150198956) (lf 1144052859253276774) (lf 138551150198956) (lf 138551150198956)) (node (lf 128108541313192) (lf 7010555464011580047382) (lf 128108541313192) (lf 128108541313192)) (lf 927836090298646572)) (node (node (lf 15503515811) (lf 1026919679140855860) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 140754333990944) (lf 1646665) (lf 1646665)) (node (lf 2056439) (lf 8560118002699601379364) (lf 2056439) (lf 2056439)) (lf 15034056837)))) (node (node (node (node (lf 1138823) (lf 138552290615374) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 138552156831802) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 1022424880169648188) (lf 15638143177) (lf 15638143177)) (node (lf 8523817079) (lf 8560136023695180660784) (lf 8523817079) (lf 8523817079))) (node (node (lf 774698310208405636) (lf 1008905284120641580) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719377) (lf 139652608131198) (lf 3288719377) (lf 3288719377)) (node (lf 981902380672499858) (lf 7674638245168773726220) (lf 981902380672499858) (lf 981902380672499858)) (lf 3162383)) (node (node (lf 14429659287) (lf 6862999539014284247086) (lf 14429659287) (lf 14429659287)) (node (lf 1107989974287270054) (lf 1144052858179534934) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 57731139018789) (lf 1153009475469443092) (lf 57731139018789) (lf 57731139018789)) (lf 3391845)) (node (node (lf 855771900466610318) (lf 7896044232040197341236) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4228325409) (lf 1022399588717477908) (lf 4228325409) (lf 4228325409)) (node (lf 9224444023323630321834) (lf 1153024869035114522) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 927837189810274350))) (node (node (node (lf 1220741) (lf 16913219719) (lf 1220741) (lf 1220741)) (node (lf 11745452171) (lf 963872582892437562) (lf 11745452171) (lf 11745452171)) (node (lf 1062963875027697860) (lf 1044959921408114758) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13872496543863466033208) (lf 1153049059767681072) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214731791) (lf 1026932876770050092) (lf 2214731791) (lf 2214731791)) (node (lf 3557187619) (lf 139651667968112) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038389123694614) (lf 1153002877996924942) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3309863)) (node (node (lf 10268893333) (lf 8412553062806469427246) (lf 10268893333) (lf 10268893333)) (node (lf 94905178115550791936065562) (lf 16913219696) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 108203214782563847118798886) (lf 7231952420594004721684) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457393)) (node (node (lf 29140078338083) (lf 1144026467618766900) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161633475) (lf 1022425977131155478) (lf 14161633475) (lf 14161633475)) (node (lf 8523735143) (lf 8560081971703559094304) (lf 8523735143) (lf 8523735143)) (lf 119858848112692))) (node (node (node (lf 79791760605869320014184452) (lf 126452897808486) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460010125) (lf 1026922977138868282) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 5534689831825006821388) (lf 114912858300559) (lf 114912858300559)) (node (lf 2089087) (lf 1153029269363392572) (lf 2089087) (lf 2089087))) (node (node (lf 11879587985) (lf 963864885774172204) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 1035941171509903438) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900403601495359512) (lf 8560117990604973473806) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3309881)) (node (node (lf 14698373275) (lf 927837188266770478) (lf 14698373275) (lf 14698373275)) (node (lf 4094124085) (lf 9371981942711529554020) (lf 4094124085) (lf 4094124085)) (node (lf 66528037642341) (lf 1153025968144105492) (lf 66528037642341) (lf 66528037642341)) (lf 3416479)) (node (node (lf 8412526040113556504708) (lf 1035947773143072820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393167559) (lf 1022408385615937568) (lf 118211393167559) (lf 118211393167559)) (node (lf 13577312605488242360368) (lf 855771896439357472) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1035930177937129530))) (node (node (node (lf 1138699) (lf 139647037456504) (lf 1138699) (lf 1138699)) (node (lf 105015240155307) (lf 1026933978429161550) (lf 105015240155307) (lf 105015240155307)) (node (lf 1513271052884049936) (lf 6493947545257412608012) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 17249042656) (lf 7969930296323065118788) (lf 17249042656) (lf 17249042656))) (node (node (lf 14161240211) (lf 1144037462198173740) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 123159664525398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 141302345441489) (lf 6493947549655459119124) (lf 141302345441489) (lf 141302345441489)) (lf 3178833)) (node (node (lf 270349) (lf 1144034163797508142) (lf 270349) (lf 270349)) (node (lf 8523341883) (lf 139654889193592) (lf 8523341883) (lf 8523341883)) (node (lf 909355) (lf 7969840199041750106134) (lf 909355) (lf 909355)) (lf 1035922481221517356)) (node (node (lf 2751782949) (lf 1135033562014990388) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 1022413883576811558) (lf 7047028807) (lf 7047028807)) (node (lf 2056403) (lf 1153018272770555942) (lf 2056403) (lf 2056403)) (lf 13691297912))))) (node (node (node (node (node (lf 286727) (lf 139651668025470) (lf 286727) (lf 286727)) (node (lf 3825541157) (lf 138550545678388) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 1022431476434206768) (lf 7047094345) (lf 7047094345)) (node (lf 2007157) (lf 7010591507102250238000) (lf 2007157) (lf 2007157))) (node (node (lf 11476770955) (lf 981880387821486124) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 119861130395734) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085556937) (lf 6493974566855176880140) (lf 123709085556937) (lf 123709085556937)) (node (lf 3449251) (lf 1153049061109858372) (lf 3449251) (lf 3449251))) (node (node (lf 83572884127876) (lf 9371972904725949218860) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819308711) (lf 1135032464785047638) (lf 12819308711) (lf 12819308711)) (node (lf 123709555343520) (lf 1153006176934510612) (lf 123709555343520) (lf 123709555343520)) (lf 3342673)) (node (node (lf 499725) (lf 9371972905825460846638) (lf 499725) (lf 499725)) (node (lf 17114325179) (lf 1022424876948422668) (lf 17114325179) (lf 17114325179)) (node (lf 1941731) (lf 6493974574551758274586) (lf 1941731) (lf 1941731)) (lf 94566053412869))) (node (node (node (lf 1335435) (lf 1035945571099918422) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8412643141396086767674) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1044959920871243838) (lf 13758980235) (lf 13758980235)) (node (lf 7986798679) (lf 855780692532379696) (lf 7986798679) (lf 7986798679))) (node (node (lf 9961448974183116652550) (lf 7600896322462261133356) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91882494582086001678942224) (lf 1035953272311824484) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5973254165) (lf 8560117989505461846028) (lf 5973254165) (lf 5973254165)) (lf 3211543)) (node (node (lf 1253401) (lf 1008905284254859310) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 16913268954) (lf 1515577) (lf 1515577)) (node (lf 134705812644037) (lf 1153011674492731412) (lf 134705812644037) (lf 134705812644037)) (lf 3408231)) (node (node (lf 104463940632718) (lf 837768494254080052) (lf 104463940632718) (lf 104463940632718)) (node (lf 3825606689) (lf 1022418280415428628) (lf 3825606689) (lf 3825606689)) (node (lf 16980484325) (lf 6493992592248802672672) (lf 16980484325) (lf 16980484325)) (lf 1026916381478387758))) (node (node (node (lf 319495) (lf 16913268871) (lf 319495) (lf 319495)) (node (lf 90671650296583557193433100) (lf 1035947773545726010) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1695823) (lf 1044959922616074328) (lf 1695823) (lf 1695823)) (node (lf 2089211) (lf 7969849224932702535736) (lf 2089211) (lf 2089211))) (node (node (lf 5435957261) (lf 7896134299634698403884) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 8486466157483194499150) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 6493974567954688507918) (lf 135804116066455) (lf 135804116066455)) (lf 3522861)) (node (node (lf 12416393365) (lf 9371783754641110941742) (lf 12416393365) (lf 12416393365)) (node (lf 103916399583387) (lf 1035953273654001764) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108608413863) (lf 7010609506107596963860) (lf 128108608413863) (lf 128108608413863)) (lf 3424627)) (node (node (lf 88255274414894044227608580) (lf 1135020367875260468) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125907840344261) (lf 1022405086678351898) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114718439) (lf 7674674284960909033504) (lf 17114718439) (lf 17114718439)) (lf 98964099989511))) (node (node (node (lf 1187973) (lf 1144040758115811430) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486540) (lf 1035930176930496570) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532684431) (lf 6493920523659648335884) (lf 131405532684431) (lf 131405532684431)) (node (lf 14093884496544365527102) (lf 972880879913992252) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1543675923) (lf 1026940573351444524) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 138552290508878) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311374549144) (lf 1153030365788028942) (lf 119311374549144) (lf 119311374549144)) (lf 3522875)) (node (node (lf 270363) (lf 1008923975952810030) (lf 270363) (lf 270363)) (node (lf 103916399665325) (lf 1144039658134372452) (lf 103916399665325) (lf 103916399665325)) (node (lf 108807751456828358694338600) (lf 1153040261795479572) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473791)) (node (node (lf 10847144907794660253702) (lf 1026943872423198772) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127008023044291) (lf 1022424878290599968) (lf 127008023044291) (lf 127008023044291)) (node (lf 811059) (lf 972865486751203360) (lf 811059) (lf 811059)) (lf 138550948454458)))) (node (node (node (node (lf 286739) (lf 119860592943182) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 963882482926272570) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 1022425979412856888) (lf 14564270279) (lf 14564270279)) (node (lf 958565) (lf 8560118009296671146032) (lf 958565) (lf 958565))) (node (node (lf 13624369291) (lf 783720901215895596) (lf 13624369291) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 117661435363414) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 7674566187574735667212) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 1153040265822011472) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 9371981911925203976236) (lf 1237015) (lf 1237015)) (node (lf 16577405095) (lf 1135033564296691798) (lf 16577405095) (lf 16577405095)) (node (lf 827491) (lf 6936696429023057936404) (lf 827491) (lf 827491)) (lf 3424599)) (node (node (lf 10805764239) (lf 138550142959662) (lf 10805764239) (lf 10805764239)) (node (lf 1564847) (lf 1022405085873045518) (lf 1564847) (lf 1564847)) (node (lf 1958115) (lf 7674566195271317061658) (lf 1958115) (lf 1958115)) (lf 138550008913964))) (node (node (node (lf 1597603) (lf 138552827502678) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 1135020368277913658) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 124807723860036) (lf 14698504387) (lf 14698504387)) (node (lf 16577781975) (lf 891809489551409200) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 8412553061706957799468) (lf 13892722831) (lf 13892722831)) (node (lf 97318457409704) (lf 1144039663368912996) (lf 97318457409704) (lf 97318457409704)) (node (lf 52232775721031) (lf 855760901323079692) (lf 52232775721031) (lf 52232775721031)) (lf 3326231)) (node (node (lf 5972893719) (lf 1135006073821233198) (lf 5972893719) (lf 5972893719)) (node (lf 12416622761) (lf 138553767706724) (lf 12416622761) (lf 12416622761)) (node (lf 9003074085041039229092) (lf 7010555462912068419604) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359083)) (node (node (lf 123156108083344) (lf 927853685504589876) (lf 123156108083344) (lf 123156108083344)) (node (lf 1441184869865881632) (lf 1022435872601735188) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16980484269) (lf 6789194540624220913696) (lf 16980484269) (lf 16980484269)) (lf 138550143131694))) (node (node (node (lf 1368199) (lf 125353386180708) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 1144034164602814522) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523106831) (lf 17181728862) (lf 44535523106831) (lf 44535523106831)) (node (lf 141304224653501) (lf 1153029269094957112) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 9731956877) (lf 927836088755142700) (lf 9731956877) (lf 9731956877)) (node (lf 1466515) (lf 123159933730894) (lf 1466515) (lf 1466515)) (node (lf 9076770979996205891734) (lf 1153009475066789902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309873)) (node (node (lf 14564139161) (lf 1026932876904267822) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 126458870497382) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076843046387410583718) (lf 8560136008302017871892) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408249)) (node (node (lf 125906229436579) (lf 8486466143189543338036) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878448541828) (lf 1022424877887946778) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17114718383) (lf 1153022670414479392) (lf 17114718383) (lf 17114718383)) (lf 112162669371450))) (node (node (node (lf 1253521) (lf 16912523376) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 138550948266042) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416656526) (lf 7231790286609372577804) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1153061709118619838) (lf 7969885257028256448574) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10134659219) (lf 138553096241196) (lf 10134659219) (lf 10134659219)) (node (lf 134702859493557) (lf 1026940576170016854) (lf 134702859493557) (lf 134702859493557)) (node (lf 137453652033690) (lf 1153049057485979662) (lf 137453652033690) (lf 137453652033690)) (lf 3440961)) (node (node (lf 4093861901) (lf 9371909855430677545006) (lf 4093861901) (lf 4093861901)) (node (lf 103916332548268) (lf 1144040757645934694) (lf 103916332548268) (lf 103916332548268)) (node (lf 128108541542568) (lf 7010483406417541988374) (lf 128108541542568) (lf 128108541542568)) (lf 810742499852582956)) (node (node (lf 15503532199) (lf 1144037462735044660) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 124805307940896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007267) (lf 6936768495413189017636) (lf 2007267) (lf 2007267)) (lf 117661435469910)))) (node (node (node (node (lf 1204357) (lf 1035941173053407310) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 1035940076964331578) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 1044959920468590648) (lf 15638012101) (lf 15638012101)) (node (lf 16980549813) (lf 7305757426680649449520) (lf 16980549813) (lf 16980549813))) (node (node (lf 95117487743115) (lf 918833291573231660) (lf 95117487743115) (lf 95117487743115)) (node (lf 1450033) (lf 14631403632) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1153009474932572172) (lf 14430134419) (lf 14430134419)) (lf 3293449)) (node (node (lf 1252047976952643590) (lf 138550008807468) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12819161239) (lf 1144031961552912470) (lf 12819161239) (lf 12819161239)) (node (lf 1859779) (lf 7969714097152671875092) (lf 1859779) (lf 1859779)) (lf 3277151)) (node (node (lf 12819062935) (lf 1144052855495180334) (lf 12819062935) (lf 12819062935)) (node (lf 4228358201) (lf 1022435872199081998) (lf 4228358201) (lf 4228358201)) (node (lf 1859755) (lf 792718203121172506) (lf 1859755) (lf 1859755)) (lf 810743599498428462))) (node (node (node (lf 303109) (lf 14630822008) (lf 303109) (lf 303109)) (node (lf 11611234443) (lf 8412679170193105797178) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 1022431477910601798) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500640313) (lf 8560262124484747264048) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7600842263877932630150) (lf 9371783753541599313964) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318323159184) (lf 1144040762880540774) (lf 97318323159184) (lf 97318323159184)) (node (lf 103367511432038939215151174) (lf 1153049057351761932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211559)) (node (node (lf 3825475609) (lf 7896044228741662457902) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 138553901924454) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892455) (lf 1153018271562596372) (lf 1892455) (lf 1892455)) (lf 3375473)) (node (node (lf 12013838499) (lf 1035940076561678388) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1022401787874983958) (lf 14161584323) (lf 14161584323)) (node (lf 8523751535) (lf 7674638256163890004000) (lf 8523751535) (lf 8523751535)) (lf 112162266718260))) (node (node (node (lf 335889) (lf 1144039658604183652) (lf 335889) (lf 335889)) (node (lf 103915728511117) (lf 138553499009082) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 5903597691702104670220) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153060609606975676) (lf 855787289602146364) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10805715085) (lf 981902378054369324) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579237) (lf 119860592836686) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901719) (lf 7674638246268285353998) (lf 8120901719) (lf 8120901719)) (lf 3473717)) (node (node (lf 14698111123) (lf 1144026467216113710) (lf 14698111123) (lf 14698111123)) (node (lf 4094124077) (lf 139653010145400) (lf 4094124077) (lf 4094124077)) (node (lf 66527500755045) (lf 7969849205141493235732) (lf 66527500755045) (lf 66527500755045)) (lf 3539321)) (node (node (lf 6641602578041397330052) (lf 9371909858729212428340) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 124804905287706) (lf 56630687948871) (lf 56630687948871)) (node (lf 13577312605488510992464) (lf 7305766425083811184672) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1026922978548154426))) (node (node (node (lf 1646745) (lf 16912523384) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122137102) (lf 1144052856300486714) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434569) (lf 1153002877862707212) (lf 62127843434569) (lf 62127843434569)) (node (lf 17249059068) (lf 1044939574134685758) (lf 17249059068) (lf 17249059068))) (node (node (lf 10403111059) (lf 123156845953068) (lf 10403111059) (lf 10403111059)) (node (lf 134702322458773) (lf 1144034166481862742) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825364418639) (lf 6936651393026784149524) (lf 69825364418639) (lf 69825364418639)) (lf 3260743)) (node (node (lf 4093911061) (lf 119858445287470) (lf 4093911061) (lf 4093911061)) (node (lf 138551150149804) (lf 16912416880) (lf 138551150149804) (lf 138551150149804)) (node (lf 128108407095464) (lf 1153018271696814102) (lf 128108407095464) (lf 128108407095464)) (lf 963864887317676076)) (node (node (lf 15503581351) (lf 9371972909123995729972) (lf 15503581351) (lf 15503581351)) (node (lf 4899528773) (lf 1022424878559035428) (lf 4899528773) (lf 4899528773)) (node (lf 2023651) (lf 1153024869706203172) (lf 2023651) (lf 2023651)) (lf 15034056711)))) (node (node (node (node (lf 1204359) (lf 138552290631758) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 1144026468021420090) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 1022431477239513148) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 1153024870511509552) (lf 8121147495) (lf 8121147495))) (node (node (lf 918813498284261508) (lf 8412526040109193527340) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7583703087) (lf 15034056816) (lf 7583703087) (lf 7583703087)) (node (lf 5973368901) (lf 792710506539778060) (lf 5973368901) (lf 5973368901)) (lf 3244303)) (node (node (lf 1237139) (lf 918833291707449390) (lf 1237139) (lf 1237139)) (node (lf 1107989974287270038) (lf 125359359737956) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 107598678076773038304280644) (lf 6493992585651732906004) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424613)) (node (node (lf 87971266216078) (lf 981886985428222004) (lf 87971266216078) (lf 87971266216078)) (node (lf 4228259873) (lf 1022401787740766228) (lf 4228259873) (lf 4228259873)) (node (lf 1941613) (lf 855768597904474138) (lf 1941613) (lf 1941613)) (lf 963865986829303854))) (node (node (node (lf 1351813) (lf 139652607549566) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 1135024766324490298) (lf 12550758563) (lf 12550758563)) (node (lf 936861435992506508) (lf 1022435876628267088) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13872496542763149099064) (lf 7010609525898806263864) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3288473615) (lf 1035940076024807468) (lf 3288473615) (lf 3288473615)) (node (lf 3557187603) (lf 16913105016) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748167) (lf 5903633721598635327502) (lf 119311441748167) (lf 119311441748167)) (lf 3375405)) (node (node (lf 10805780631) (lf 8486340039101441851438) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124557991190806554) (lf 139652607492208) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 108203214782563297027211302) (lf 7969822183543728963604) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3482023)) (node (node (lf 55528894308389) (lf 7896134304032744914996) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 1022435872735952918) (lf 1613893) (lf 1613893)) (node (lf 7449927759) (lf 1153018272367902752) (lf 7449927759) (lf 7449927759)) (lf 123157382996020))) (node (node (node (lf 1187975) (lf 126452897874022) (lf 1187975) (lf 1187975)) (node (lf 130304812884109) (lf 1026922977675739194) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967751) (lf 5682263784414951669772) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438225983) (lf 7969885255928744820796) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14027071633) (lf 963864886311043116) (lf 14027071633) (lf 14027071633)) (node (lf 33538661720085) (lf 1135033563759820878) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709622509769) (lf 1153022669206519822) (lf 123709622509769) (lf 123709622509769)) (lf 3359035)) (node (node (lf 981886983751221386) (lf 927837188803641390) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094124077) (lf 125352379547748) (lf 4094124077) (lf 4094124077)) (node (lf 62129454227529) (lf 882786897133862932) (lf 62129454227529) (lf 62129454227529)) (lf 3359103)) (node (node (lf 8412526040113757855876) (lf 119858847940660) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007486189767) (lf 1022413883174158368) (lf 127007486189767) (lf 127007486189767)) (node (lf 13577312604388730732592) (lf 1153025968949411872) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 102263507779642))) (node (node (node (lf 1006739467) (lf 139654889250942) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 113263388786766) (lf 105015240155303) (lf 105015240155303)) (node (lf 123709085573325) (lf 6936669403027247153164) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162371) (lf 8560226106682844512324) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 8486529189186280128556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 123159664590934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622460577) (lf 6789095454835348815892) (lf 123709622460577) (lf 123709622460577)) (lf 3211601)) (node (node (lf 499745) (lf 1035951071275302958) (lf 499745) (lf 499745)) (node (lf 8523341871) (lf 1022398488668962828) (lf 8523341871) (lf 8523341871)) (node (lf 811051) (lf 846759199626461206) (lf 811051) (lf 811051)) (lf 94565516541957)) (node (node (lf 3288670247) (lf 9371981916323250487348) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 1022424878693253158) (lf 5436416069) (lf 5436416069)) (node (lf 1859795) (lf 7231952430489609371686) (lf 1859795) (lf 1859795)) (lf 13691191303))))) (node (node (node (node (node (lf 155659) (lf 139651667968007) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 1144013269855305780) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 1022435874480783408) (lf 7047159881) (lf 7047159881)) (node (lf 8121131109) (lf 7674674293757002055728) (lf 8121131109) (lf 8121131109))) (node (node (lf 13624254603) (lf 1008901985585709100) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 123159665279062) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085556881) (lf 6789122472035066576908) (lf 123709085556881) (lf 123709085556881)) (node (lf 3482023) (lf 1153035867104346182) (lf 3482023) (lf 3482023))) (node (node (lf 810731505810817156) (lf 1035922479812231212) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819308695) (lf 9371972927815693402198) (lf 12819308695) (lf 12819308695)) (node (lf 140752589619360) (lf 6051252713483388846100) (lf 140752589619360) (lf 140752589619360)) (lf 3391829)) (node (node (lf 10805797015) (lf 1035923579323858990) (lf 10805797015) (lf 10805797015)) (node (lf 12819325103) (lf 1044959917515800588) (lf 12819325103) (lf 12819325103)) (node (lf 2056429) (lf 6789122479731647971354) (lf 2056429) (lf 2056429)) (lf 94566926450732))) (node (node (node (lf 1597579) (lf 117656804786262) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 8486430117691059191866) (lf 3154485291) (lf 3154485291)) (node (lf 13893198019) (lf 1022425980218163268) (lf 13893198019) (lf 13893198019)) (node (lf 17114783975) (lf 8560145030894435418160) (lf 17114783975) (lf 17114783975))) (node (node (lf 9961593089371192508422) (lf 7896044227642150830124) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318524526761) (lf 125358016692324) (lf 97318524526761) (lf 97318524526761)) (node (lf 565269) (lf 1153022669072302092) (lf 565269) (lf 565269)) (lf 3227927)) (node (node (lf 1677910037) (lf 8412526041208705155118) (lf 1677910037) (lf 1677910037)) (node (lf 8120639541) (lf 139653010899070) (lf 8120639541) (lf 8120639541)) (node (lf 128108474179749) (lf 7010510426915794632724) (lf 128108474179749) (lf 128108474179749)) (lf 3424615)) (node (node (lf 1318945) (lf 837768494790950964) (lf 1318945) (lf 1318945)) (node (lf 1441185969646010416) (lf 1022424877485293588) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 15906676941) (lf 6789140497428692369440) (lf 15906676941) (lf 15906676941)) (lf 95666438012974))) (node (node (node (lf 581639) (lf 139653010202750) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651620) (lf 119859250593850) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784587) (lf 140751984681048) (lf 52232238784587) (lf 52232238784587)) (node (lf 2056411) (lf 855785090578890808) (lf 2056411) (lf 2056411))) (node (node (lf 3288604689) (lf 981897980007792684) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 963883577471844430) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270019068102) (lf 6789122473134578204686) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3359023)) (node (node (lf 14563877013) (lf 963882482120966190) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 125359358869604) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 131407143297191) (lf 7231970434992514236436) (lf 131407143297191) (lf 131407143297191)) (lf 3539315)) (node (node (lf 125905424130211) (lf 9371873829932193398836) (lf 125905424130211) (lf 125905424130211)) (node (lf 918844288368394372) (lf 1022413882771505178) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911055) (lf 7969822190140798730272) (lf 16040911055) (lf 16040911055)) (lf 138550545784884))) (node (node (node (lf 1253509) (lf 1144040758250029158) (lf 1253509) (lf 1253509)) (node (lf 8707709974640019669132) (lf 1135033562417643578) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416656582) (lf 6789068428839538032652) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 115457101795695841518534718) (lf 1153040264479834172) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1812111379) (lf 1035947772606201900) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995749) (lf 1144027563506466894) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008925627905540248) (lf 1153035863346249742) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3350935)) (node (node (lf 1812111373) (lf 963865985285799982) (lf 1812111373) (lf 1812111373)) (node (lf 139100906021045) (lf 1144052859119059044) (lf 139100906021045) (lf 139100906021045)) (node (lf 108807751488355205353373736) (lf 1153049057888632852) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3539327)) (node (node (lf 11342766243) (lf 1035951071677956148) (lf 11342766243) (lf 11342766243)) (node (lf 127008023109831) (lf 1022425977802244128) (lf 127008023109831) (lf 127008023109831)) (node (lf 679987) (lf 1153040262600785952) (lf 679987) (lf 679987)) (lf 1144016568860000314)))) (node (node (node (node (lf 548883) (lf 119860592959566) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 119860459159610) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 1022431476971077688) (lf 15638012103) (lf 15638012103)) (node (lf 7852564533) (lf 1153022671488221232) (lf 7852564533) (lf 7852564533))) (node (node (lf 7453250302387237781643) (lf 1135002775152082988) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 138552828067926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 712787) (lf 7969714092754625363980) (lf 712787) (lf 712787)) (node (lf 3211529) (lf 140751447769168) (lf 3211529) (lf 3211529))) (node (node (lf 1252013892092182534) (lf 94566053969964) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 16577405079) (lf 9371981935014948159574) (lf 16577405079) (lf 16577405079)) (node (lf 843875) (lf 7010483405318030360596) (lf 843875) (lf 843875)) (lf 3178841)) (node (node (lf 12819112087) (lf 1144009971320356910) (lf 12819112087) (lf 12819112087)) (node (lf 17114325167) (lf 1022424877082640398) (lf 17114325167) (lf 17114325167)) (node (lf 1958091) (lf 720660609083113498) (lf 1958091) (lf 1958091)) (lf 1144008872278605868))) (node (node (node (lf 7158066364012550996100) (lf 125358956388452) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 9371873833230728282170) (lf 11745468587) (lf 11745468587)) (node (lf 14698504331) (lf 1044959921273897028) (lf 14698504331) (lf 14698504331)) (node (lf 2023655) (lf 1153030368069730352) (lf 2023655) (lf 2023655))) (node (node (lf 11745222795) (lf 837764096207568940) (lf 11745222795) (lf 11745222795)) (node (lf 797232803100295312) (lf 126457528320102) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775720983) (lf 8560145011103226118156) (lf 52232775720983) (lf 52232775720983)) (lf 3195173)) (node (node (lf 2214797333) (lf 9371756733043346669614) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 1144039664308437092) (lf 12416622745) (lf 12416622745)) (node (lf 8707908163813707907236) (lf 7305703368091958116372) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3391851)) (node (node (lf 1335331) (lf 963882482523619380) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 124804502634516) (lf 4765294659) (lf 4765294659)) (node (lf 15906480301) (lf 6936768493214165762080) (lf 15906480301) (lf 15906480301)) (lf 1144009971790233646))) (node (node (node (lf 1630343) (lf 125353252028516) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 1035951072080609338) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784527) (lf 140753059471464) (lf 52232238784527) (lf 52232238784527)) (node (lf 139104664527037) (lf 8560226100085774745656) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10805715087) (lf 927836089292013612) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 1026940575633145934) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270018969750) (lf 1153011674090078222) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3375413)) (node (node (lf 1269787) (lf 112161863893038) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 15033368688) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870067985174806694) (lf 1153024868632461332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424633)) (node (node (lf 99517413531813) (lf 963869283820683316) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878649892996) (lf 1022425977399590938) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040714415) (lf 7674692299359418548256) (lf 16040714415) (lf 16040714415)) (lf 112162669387834))) (node (node (node (lf 1384593) (lf 16912539760) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 1144016568390123578) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074416623758) (lf 7674512144379207122956) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1153061709118554302) (lf 891817186132803646) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10403094675) (lf 1144034163663290412) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 119861129642070) (lf 101716973625493) (lf 101716973625493)) (node (lf 137453651968154) (lf 5903633724897170210836) (lf 137453651968154) (lf 137453651968154)) (lf 3473729)) (node (node (lf 221197) (lf 123159933468718) (lf 221197) (lf 221197)) (node (lf 1135011022429913260) (lf 138553901121638) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1049465172316979368) (lf 6125057705276382412822) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 837764097616855084)) (node (node (lf 11745419427) (lf 8486529193584326639668) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489772093574) (lf 1044959918857977888) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2007251) (lf 7231916400593078714404) (lf 2007251) (lf 2007251)) (lf 14631403653)))) (node (node (node (node (lf 1335429) (lf 113258624057422) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 112162669199418) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 140752723574840) (lf 14564335817) (lf 14564335817)) (node (lf 16443547829) (lf 7674692308155511570480) (lf 16443547829) (lf 16443547829))) (node (node (lf 112711552835723) (lf 7600869300864496861228) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719405) (lf 14631403640) (lf 3288719405) (lf 3288719405)) (node (lf 14698569923) (lf 6789140486433576091660) (lf 14698569923) (lf 14698569923)) (lf 3326217)) (node (node (lf 118207768879251) (lf 1144008871808794668) (lf 118207768879251) (lf 118207768879251)) (node (lf 16577257623) (lf 138552827379798) (lf 16577257623) (lf 16577257623)) (node (lf 1859747) (lf 720657310548230164) (lf 1859747) (lf 1859747)) (lf 3318163)) (node (node (lf 12819062927) (lf 918836590645035060) (lf 12819062927) (lf 12819062927)) (node (lf 4228358193) (lf 140752723230734) (lf 4228358193) (lf 4228358193)) (node (lf 2056363) (lf 1153018271965249562) (lf 2056363) (lf 2056363)) (lf 837765197128482862))) (node (node (node (lf 565253) (lf 14630715399) (lf 565253) (lf 565253)) (node (lf 11745452195) (lf 8486466146488078221370) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 1022435875957178438) (lf 114912724033677) (lf 114912724033677)) (node (lf 13872496543863466164312) (lf 1153040263674527792) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187857) (lf 119860459044908) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 13691191408) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 5903624714399380570126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227943)) (node (node (lf 5972959257) (lf 981886985025568814) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665754) (lf 1144040763820064870) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 57731273252903) (lf 6936804515414115024916) (lf 57731273252903) (lf 57731273252903)) (lf 3408241)) (node (node (lf 8338730055520019054755) (lf 112162266546228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 1022405086409916438) (lf 13624729795) (lf 13624729795)) (node (lf 7584211023) (lf 7969786161343779700768) (lf 7584211023) (lf 7584211023)) (lf 927840488345157684))) (node (node (node (lf 598033) (lf 1144039658738401380) (lf 598033) (lf 598033)) (node (lf 130304812916909) (lf 1144037463137697850) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929432590) (lf 6493893502061884063756) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153060609606910140) (lf 1153025970828460092) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 11879456909) (lf 1008923975818592300) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286629) (lf 138553096519758) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120901705) (lf 792711606051405838) (lf 8120901705) (lf 8120901705)) (lf 3522869)) (node (node (lf 12550627467) (lf 981897980142010414) (lf 12550627467) (lf 12550627467)) (node (lf 499771) (lf 139654889996414) (lf 499771) (lf 499771)) (node (lf 57731273498665) (lf 855765299369590804) (lf 57731273498665) (lf 57731273498665)) (lf 3187075)) (node (node (lf 8412490009117514285188) (lf 123159933517876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 1044959918455324698) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13577312605488510992432) (lf 7674701306558673305632) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1026922978682372154))) (node (node (node (lf 1646761) (lf 139646903238776) (lf 1646761) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 963883583645859918) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513254010252492816) (lf 5903633720499123699724) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 141304291885280) (lf 140750239809598) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 14161207443) (lf 123156846018604) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 1026943874704900182) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 192420910907470) (lf 1153003977911222292) (lf 192420910907470) (lf 192420910907470)) (lf 3342663)) (node (node (lf 270357) (lf 119858445353006) (lf 270357) (lf 270357)) (node (lf 1564735) (lf 139646433427568) (lf 1564735) (lf 1564735)) (node (lf 892971) (lf 1153022669743390742) (lf 892971) (lf 892971)) (lf 119858311241772)) (node (node (lf 8486285992611741450374) (lf 1035926877858742324) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 1044959919126413348) (lf 5436416071) (lf 5436416071)) (node (lf 2023635) (lf 6789194543922755797030) (lf 2023635) (lf 2023635)) (lf 126457528492134)))) (node (node (node (node (lf 1335431) (lf 1144027563976278094) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 7896134307331279798330) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 140752723607612) (lf 13893214411) (lf 13893214411)) (node (lf 8121147479) (lf 7305766433879904206896) (lf 8121147479) (lf 8121147479))) (node (node (lf 918828891447050372) (lf 810742498443296812) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7583703085) (lf 15034056824) (lf 7583703085) (lf 7583703085)) (node (lf 5973368853) (lf 8560081960708442816524) (lf 5973368853) (lf 5973368853)) (lf 3260687)) (node (node (lf 14429642899) (lf 7600869301964008489006) (lf 14429642899) (lf 14429642899)) (node (lf 1107986675349635222) (lf 126458871365734) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 107598678076773038304280612) (lf 6789140490831622602772) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457381)) (node (node (lf 104464343318678) (lf 1008908583192444980) (lf 104464343318678) (lf 104464343318678)) (node (lf 4094107697) (lf 1022405086275698708) (lf 4094107697) (lf 4094107697)) (node (lf 7584194661) (lf 1153025968546758682) (lf 7584194661) (lf 7584194661)) (lf 119858445459502))) (node (node (node (lf 1613957) (lf 139652607565950) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 9371909862027747311674) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697804) (lf 124808529166416) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1040507) (lf 7674692312553558081592) (lf 1040507) (lf 1040507))) (node (node (lf 5435957263) (lf 112161729675308) (lf 5435957263) (lf 5435957263)) (node (lf 3959840803) (lf 139651667968120) (lf 3959840803) (lf 3959840803)) (node (lf 135804250415303) (lf 6124994650483552600078) (lf 135804250415303) (lf 135804250415303)) (lf 3391789)) (node (node (lf 12416393367) (lf 837765195719196718) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559979) (lf 16913219704) (lf 105016045559979) (lf 105016045559979)) (node (lf 131407277777095) (lf 828743701605318676) (lf 131407277777095) (lf 131407277777095)) (lf 3539313)) (node (node (lf 55528894341157) (lf 981897980544663604) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778560579) (lf 124804636852246) (lf 6778560579) (lf 6778560579)) (node (lf 7449927727) (lf 6936804522011184791584) (lf 7449927727) (lf 7449927727)) (lf 123157383012404))) (node (node (node (lf 1253511) (lf 138553900974085) (lf 1253511) (lf 1253511)) (node (lf 6936768500368374268044) (lf 1135032462905999418) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 5903624713299868942348) (lf 114912858267791) (lf 114912858267791)) (node (lf 14093884496544902529118) (lf 891816086621175868) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14027202705) (lf 1135024765384966188) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 113257751642190) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509721) (lf 1153024868229808142) (lf 123709622509721) (lf 123709622509721)) (lf 3391803)) (node (node (lf 2214813717) (lf 1135020367472607278) (lf 2214813717) (lf 2214813717)) (node (lf 4094074925) (lf 138553766838372) (lf 4094074925) (lf 4094074925)) (node (lf 62129454227497) (lf 8560181044298291658772) (lf 62129454227497) (lf 62129454227497)) (lf 3383707)) (node (node (lf 1368103) (lf 119858848006196) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1022418281220735008) (lf 127008023060679) (lf 127008023060679)) (node (lf 958515) (lf 7674728328156437577760) (lf 958515) (lf 958515)) (lf 102263641997370))) (node (node (node (lf 1812062219) (lf 139654889267326) (lf 1812062219) (lf 1812062219)) (node (lf 97318524477583) (lf 113263388852302) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858316945) (lf 693631314737446924) (lf 114912858316945) (lf 114912858316945)) (node (lf 3187075) (lf 1153035866970128452) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 1026915280557473836) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 138553499238486) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 141302345441441) (lf 6936669407425293664276) (lf 141302345441441) (lf 141302345441441)) (lf 3244369)) (node (node (lf 4093812749) (lf 123156980170798) (lf 4093812749) (lf 4093812749)) (node (lf 69823216705583) (lf 1022401787203895308) (lf 69823216705583) (lf 69823216705583)) (node (lf 614443) (lf 1153024868766679062) (lf 614443) (lf 614443)) (lf 94566926385196)) (node (node (lf 3825541159) (lf 98964100481076) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 1022435873809694758) (lf 5973286981) (lf 5973286981)) (node (lf 1859763) (lf 8560118003799113007142) (lf 1859763) (lf 1859763)) (lf 16913105029))))))
set_option maxRecDepth 524288 in
private def p25563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf221e3c03f078d0f3601f83cc879700fc1e543cf807e0f3a1a3c649068d0d263248348869719241a5434d8c920d32297c5110a5d14ce28885328cb3190c32c46578c86195a329c6430ca5194632186509ee3191c7b84f37809a3cda6f1c03f1bc519f633e80109f87032c1fb8478911f3f0c14e829f111d3f0e4c6829712213f064c8829d16e93efe1f685150772180a7dec595047e08f43018fbb892612540174fb99ba639041d28e1c9f6f16ec29d445988b23ed61db83ea9bdb37b41ce8da8851b0124026828c9f67168c0df82469f630b241c18f429f5f013c2644fad8a2e16540ec82629bd3394c1d28de89f5718843118b0c9f53170c2dd89889aa7052c0d64d0f82ee05ec6384c8b991606046874cc99972354c2268d508dbb3754664844d1bad1b0e39e86c3048d1a2e34586dc9f4f1cf43614f67834e0ea2363cf670d8d3a8675083a89d6308b475846f98e7a1be225ec4bd0c053e8e0df8fa29f4b0ae416f471f85be1c7c39e86d49f47183c28685a3052e089c1af851f048e1c743a886c09f330a5c7cc4fa18ebe1b1a7cfc23907020a4a7cec03b007200fc639851b18d93e6e76786e89f33089c1384f978e7a1c7a33fc0410cfd3e1e2dd85388d231d24348805a88f311e47c3805a84fb09f40fb4f958982068a387c70f0d471d5c3514f8b82923e2a3a1c75b0e8617a27c9c0e502213e461bd837913293e3e025804d06451d163a887450bd11b463ad86d08dfb2bcc27a8ad68d331bf43ac86989f1b048c18f4f8b81b601e27c4c04b009a0c7a7c3c6910e921bfa42bc04905251ac63a486b090ab215442b80789f0b034c03c4f839d420e9a09cc12b027212da7c0c49107720fa27bfc6470b9610a433885f709d53de632384ef09da163c7bc4f7d85a20b3c7974f7b8c8a189c2e2866a8e1b1d4438646e58de61b92394c73d0e51198631f86610bc60cd27bcc5f70ce13dde2c3858307223a5a7bac6490ca617c41a34f178b423c5a342c50f0d093dce31085bb0cbd3dc62c985fd09e13dbe1ea85389edb154c2eb4f6b9d2a3da610e83309ecf1d7c3744f358c92162c79a4f65852e0eaa7b1c41f08753cd6164834c9d3b19247b0834d1d3a0b3c1688f349d8f192432a86570be23b1a349c69300b53d863248599047a08fc74d46db8e2e1b6a7afc5450ae11a2e34586bc8e6316d432f45818e621602799c6550bde13aa279c6490c020b3c1688f3309e53d760ad8f5b8c9213b4300834e9eb30b247884f5782ca0eaa7aac2390b353d4e16782d11e5e166a7a8c41f1e9f02cc23646658c7e19927a6c3e71d313abe3248eae9e9708fc0ab8f2187063c827a4c64905920e0c1a444e38b223d1a270c4e100ea138a158c123033d0ab6158806f05593d1e32483851d2d3d16324815b1d4d3d0e31881230645133e09184c9899e17dc2644f418856109c0174f3f8c7e18842dd86608a7b143c29e4f3d8a26171c1f3862d0a9d3cee1c7866a9e730854107852c9e6f144c28b81f68e5b1a2c39685809e6b10bc799c42d005d3cc61198f0d8c920b247864f2f884a10840174f2d8c063cae04683bb01f600ba794c3690b5a0982793c29f0bad3c9639387629e47145428b802e9e431924164834e9e3f188c27a865e8d3716ac32b467f8cfe1a6c0534f1d9d3e1cd278dc5b51e3318fc3304f17853e176278ac5110c2616942964f13816608e41c3828e9e2318c4091831c9e1f1804268475d8c7e3c3a364c6c90e4f1d44393472f845a09c2365c227053209c2343c72f0b011a161ea853c84eb143c2d8858f0cc21d743b187650d161a1434387350e4e1b2c29e827104ea0f442bb80a308d211cc2ec4f0f844e0df414b86671dfe09c2786c383068d3c2e24784b49e0f16342c18f069e131244318812309a1197e31f865e9e0f184c2964f05829a0cc2781c22d053a09c2780c73d0d9509de31f822d06fe09dc3338eff8d961cf43b246938e661a4a77ec2cd0c0603dc18e4efb87620faa180c03d041e06cc0ec42f785ee17c4180409b8072095404d4ef9892213b2078c0f301e2180a77bc2c5068d3bd6161831c9d3318bc74c4ef38076051403c4ef18366075a777c04f076e107c1f44de38a2214541e44de19bbe37841fe8de29bbf10142008dde9ddb1024205843a9dd71924119859a9dd3171c773c41f0b353b96026821300f1040e07781029dc703bc0a281029dc308bc2d784230b353b7e12a82b49dbb00e404d46af8eb21aba76dc48500f13b6632185a50c26194a76bc41900f13b5607681089d6f191c75b4ed38b9e11c2768c15502b200ba754c4910c8e3aa4279842d07d53b3e3af86dc9d9b048c0d24ecb87c200ba764c63f06fe170c11686651d660ce2290c50d0c1e168c2904ec78b160d1a762c12309953b0e16282fe8a5714442954ec18c62180a75fc6430b56108c32c85ef09e11bc63b383ab0d131a243784ebd8592180a75dc3c3005d3ae632384911d6f10a42754eb58c920b241a34eb38ec21b7e3ad86de9d630ae419a4eaf859208e41a34521837e1482756c4150ae53aae34d87570df53aa62148ea7892213ca397c75b0e5d3a9630583270c753a8e14b85c306fa0e9c3308ea18dd23a7e3af875c9d3b13c4300834c9d3713c424b8499005d3a6628985c903ea153a74bc62b0ce13a560368073056915b61168229111915ae2b580770ad9) (q (ReplayFast.packedGroup 6 0xa9634786bb054940c60399030801b043c00681e0a16705240d650b18c564282857c071035942b62c1858f087d42ae2d79012a153052c27350a78dd20ea233fc07f0cfd42960768104a147036c1598073035942861c8866ca13f18ac339866c9e1f18c40918f0f1e85427631785c903ea152a84dc3ad0bae426638e86eea12f16242cc8260a12b16b421cc6150cb10c8621a84390b350c6619085f90631407e110901ea12712c4088509181f2020c1a1815ca11f03e4301508d8586180a293c5270ae9422e0778104a11315142b950878c62132a842c08301391a8e351873aa1070b340175063a0c61a72330ce9f1d9e1982840c6eb0dd21b7c74f8660a0ff17fc2fa831ea0fb19042f085810dc61d9433045e18bc2179483dcf191d660cd283cc42909e13b2e7dd905b098e047c7655077842e076281fcf41207d41d610c81d6801f1a4c02d86a90dee044400783d6a0e71c1c3a650718e3218e2837c6950e9541b62f18334a0d702f405d8db4a0d305141758330a0cf01fc0535065819202fc66250638d4e043a691c033006e00d469150618c5e153a82fc4031881078e0d881e297ff30dc5ff853718891c0e34b87028d8f1b1c1d3505d8c121844503505b9f76132a82cc6211e7e3c9439950578c02132a754c4091d514156118859aa0a71c643b1505183620702827c25303ad41363099027879610ea7e4c52b1f923aa215dc2330576409a825c64905923b02824c14702150aee2f8834c83770aec0dd82e2a08f0b248175045873e3732821c0d5014141062e381f30a9d40fe2e3859aa07b170c333503b8b160d3281cc10105c140de08089cea04b081c349466b85920e14812866aa06b0b241c28348a0670ae41a98336a06301b4159502f870240b611c834ea05727a45a381bf11e940a630d8662a04f16b41b486528d3307d41914093818a11ec34c80928cd718ac1c2866aa04b16441a750238b5a194a810c5c70c5a0f9c2a4501f883615d280ec1bf0c1e147a80dc6150ca51d0631585cd0e81406616581f6a02f15dc19d50158c2e180a809c22f0b3540462e683890ce1403e1628fbd1ded40367de834ca01718b4301500988fa107c7efc5c71fbd401e040802e930f170c4c3500589aa12da801c1d30a594006316854a9fff15442a54ffd8e3218ea7fdc6910d393fe62cc82649fef1b5c2f44ff58aa214b26f2c50109f637927e8c48f1fa13fce0e98ff18b5214ca7f7c5a707953fb61aa822906713fae2e7859a9fd308cc1a34fe7858a180a7f2c2331ded3f8e0428edc9fc3108c2754fdf87ce119a7eec3b5078d3f6e31385c50cd13f662a883d10a913f5e26986369fab0ec41f44fd3883615227e8c4d509693f3e2d286130ca13f363ac8fcb8c6e1c2e385874a9f93169c1e2852a8a17120c2854fc7829a13a27e2c2210add3f0e30385550c713ede11085729f5b08e41a34e9388fa1422729ce531d253e4e08886a30d053e2e2c486509f0f11f420f84669edf16ac3284f3b87a214e2799c21f0add3b7e24884ea867b08b419e4eb1843e15ca234c58f08d1394e72986351d213aa61d883ec9d47135431b42758c7e09d274dc0471f851d7e2888fac8ebb191c74d475b8c7e3a8a3acc6251edd1d5e3238f328ea3170c3ae42778b8609da3a7c04f1d511d262878fb68e8f18c476247418c8a3cea39ec6411d611cee0218f928e67143c7c3427d809a09f2395c21d1f151b2e2dc86ca8e47035c76f43398c820ce228ec50d0a3914e62878538838700d40e141c1806a0702049c031012504460218110822b010c08a41138086044a087c043021d029602080a4814f010405340a9808202a20f1c04503c5078602281e0838b00d40e241e5808a07921ecc04707b10f5e02383d68cc718fc331453b8a1e14ea35fc75b0d7d1c1e3ad87068e371d6c38d46958ebe1a52385c75f0e451c063af870a80231ccc00846b98e661ae234fc7330d3d1bd639987008de71ccc37a46b78e921ada353c7490d4d1b5e37986d68d8b1bcc36245818e7a160238ec73d0e751c663a8874e8da71d4436947098ea21c2238bc7510e391b9e37387188e0b1b9c38246f78dce1bda366c7170e551aee38b86cc8d671c5c35d46978e2e1aca340c7590d0119f63ab867c8bd31d1c2f446958e8217a202dc69700b51a3e34a805a8d1b1a3c02d46838d1a016a008c68300211a063408010866b190419a433d8c820cf219bc641066d0cee320833a8ccf18fc333451f8a1a147a7dac04f1f69116602784589f03013c7c0409b81ae026a79cc5111e713bee0278efa9e5308cc7944f138b9e3c4a34dc6430d353c7e2e08f1e9d4f191c7534ef98c8e3be277bc6491ded3bc61078ef09dc700ec77141038076040a0fbc04d03ed0fb602783ec87e3013c1f843eb809e0faa1f4c04f07d10fbe02783ee8cdb1914336466b8c8a19aa337c6450cdd19a632286688ce319143384e978c8a3a5a0ebc03d03ad13be32384ee89db191c276434f8c920d3a275c64709d513c632384f08cab190c32a409f8072027a04ec039013906de28b81b6821300ec08441058076041205ac0490169153e289854e9dab00ec76a40a180720282083c03b020d042e01d810a8a5b144429645318a2214c22a6c5130a99152e289854a8a93144c2a441d5807a07520eec03d03b9076601e81d883b700f40ed43c9807e) (ReplayFast.packedGroup 6 0x2e9627f8650968f140432849f393e61ef41b585930bfa13ac2fa85ff169a2d1c5d6816b17a62e0e0c5818706392d1e28985110ad62d1c5a68bb102d606045eb8b8704aa062c604839918492d360a1810a968f144c31a8ac71666154c59c4ac78a222caa4f9c7bd0ebe144428985ad182e140427f856b182230544f984a1181527ce6078c11182617d42c685930bfa144428a83cd07963bb421f8c0d08ce131c12a844b095a30042e98ac68f7b1ef45ef836b02f605dc0b28b83174a2d1c5e447bd8f7a2d341d28b7d04aa05dc5d147bd969a1ef43af836b0a22144c5f88b9f03022e0412d825519c62f745f189f913e6154c4ff4be38a22144c31a8beb09f62fa42e989f10aaa27da5a6c7bd0ebe0da41b58351169a2fc43398cbb178a05bc5c0825517ba2f8c31a904917d52f8e1cc8be296ff02e43494b4d86d605941d2817b169a2dfc65dc0ef02112d3612a8bc7168f040c02f8ccc8f7b45041b591490076449a3afc7bd0b5a0dac5a3875f225e45045f7475f968e1ef465d836b0b5a2d345ef912b0ebe354c0d68c110286128c5d24b4d8a22144c5a68555064e27925a6c32713cd2d1e3de8cbb06d6144428985ad19ba1efc5f78b47169944962089138968f1ef42d6836b19ba32ec3df8bef0a222d1a3dfc5110a2608842b8807506611ef665d91510f790766288851703b11ef68aa914119760dac2d68b87224a455c60a83270f7e1ef46675157843a41a40b98bb0a24b1654288851704c607648925155a282069c65d836b007245448935153968e2d328a8c51122a22d1e2aa8559168d45462888513169b2d345a2514f86f60ae40bb816505c240cc8a6cecf0d9d2d362ad8b4ca297117c1f5514997de05dc5d85147808e010c5dd5145813a008c0835143894e2eb28a0c5110a2615aa89fc177175944f62fa85fd099502b6056846ca277086c13151398a2214541e551378d9a1a3a89ac6df066944ce20883c8a263085418d4be397c6164c2fe851309e2277c5a08b3314923cfc3b0838d0dbe1cf44bb4f898bea17fc7c44ccd80763332897d12b0ebe44b60d68073027a17d42ff85130a2e0c7418f838d03ed44ae0328067035944a60a2810a8917104406c84370915449e5f7816502ee333c5eb8bb100be040a5bec17702f62df2892cc15074a3022801c5110a2a3efe20983ca9ebf3d7c5c0816502ee2dfc88a8b7c9ebf05ec0b78181178a44545cf4cdd99ba052403281ac99db05940bb8bd31dc62eb2667c165199d33a60a68079043a086413141d984320762671cbdf17b20b6c5cf4ce18bda16b43284bbf9872310c2588bbe99bb1d7c8594cd18bda1942667cbd702ee05ec5d88b87199b03bc0418f228ebf01bc06d80d50ebd330603781ac9977164c2fe84eb16452e661bb837906f626045aa8b978b9a3a5a43cc6130cb121462e58e968f8b16d430d8f188a53185c8014525881e214217ac04305ea3302189c5830b160a3a17ac04519a2011c6728313061633742928617098a33a4294840f081233b417a8ce28a53185c0228cd1008e33943d58ce310a233b417ac7c5199e129417a8cba8a4b011c6728525098a33a2292ced51976011c67284a519c6102476a8cbb0626011c67283b10f5614942948cec90a308547af47c58c6a146c42847ab87620f2a294c313008a33441858cdd0c6a1f1425282db19c6333c29483ca8627011c6728313098b050426084c3881a139218ac42908d90c4e2628ccd19d20114668804719ca012c5cc8b97062a0c5c189830b19c23bf430184c319ba0ee424d839919b219b410880db0f563efc1f8840b085211b414082b28f570114668804719ca15140fa8ced0c6a21e41be87aa898b01146688315061633841cd8cdc8987130c2628602a24706cc0ea512181ae3b7288fc2c90c5e0c7288ec2cf047a0d1a88dc533043614aa88cc5a7078614ca88bc5af04cd44560a38102a197181c865511381aa10fa888c04b00920692887c15b09e6442a886c42309dd442e0ad8f61069d13ce30084f2a213036c6a94ffd9ffa1d8a883c22102920cc2882c21903b910e61b38438a2070d9c80d47598a1e1d626ebcdb51bae0e646e24fcd8b6e143c2ac8fcca2033a5c2c784ea89e713c421784f2a1ff07cc18f4f459e8a056c2cc834ea1fb156c31b50fb8b5a196287cc5ab0cb13ba62898ee89d7b192475e50f78e3218da87ac4231d4d43ce0fb831aa19b168c19381bf21994326864851ea1e3154c2d98f26a1df0b0c318831ca1db056c7a450eba19218da874c6d10e99439e78c90e58af60cd224fc6d30e321d14170849f0c75438e79390e18c72437e38c8738a1bb0a7c1234fa5864e3e92793c5a11e4d436e8298f188a1706ac28550d9882a0f3a83ec5b506f641f222ac3d51e3e13d43b286f908a93e6e7cd83a6a1af08a419a4f6388fa3d8a862d0c50ec94356211815b09dd434e1628ec305f2051408250d18bf20d3238dc71b0e6d41c68388762a19f156c866c51f219218e2865c55b0a39432638d874ca18f3a7c78c50c58e3a175a801c5a92005403e324900e822f00a4011811720b5430e07890ba83830b6c0e050c1883e173c85550bf8dee1a8285ec5c90515110e2218589087942ee0a181049dcf0f2c1e385a71dcd42e601880c50d0542de2c58599087d42d630b853288df1bdc356446988d211ba35dc5c50ce1))) (q (ReplayFast.packedGroup 6 0xd9c8c144e78296139a8b8c42522e1149e10d8526a0a307ec82850cb8b3e432a3acc5bd0eb10aee1b482baa08318bc820504f842e413a835c0bf20d5419606590648e9318843a4473b824e1cea399c6210e6509f6108827c8e4708743914ce38102338a428c14321150bd602082f48f5710243d547bd819a1ef235dc39110a1189e31386ba9fe7185c7f94fd588123f5222cc40b08b13bee2048efa9de300f477851bd8b9e02cc14951bb86a60a748dc4fa58c163e928dcc3791f3633828dbc3911d2d406e1b5901aa36b0bf409d831ea3670da479851b1829e44328d7c7290a7546b62118edea35717dc27851a9842e07528d3c419043f087c2ba4003828a000a8d2c3c722d20f2a8c4c0d901410bc620b84e4801f0d4c8c4400385e241a2000c0470962003c00180011749468e03b807105654686021812d0d21467e03b807105694676100851b0362070a8cdc54507d546662278476a32f035c8ba51958b221664238519381ba06b2142c2850b3546462c1859104c10ece1d983c6a31f03746a9518d886e44ba607c21f181d462e046808b0b3514fe29f845d07d5459606c9164a3130ae4670914d05c13f9e3248fe69dcf145428985fd0bea131c20583ea85233b9c1e342898522164414451878b7209ca7a8cabf13263d445735185884616ac27585ef0cb121e62d28878a3073bdc30a91818b161962773d0b71dcd45be8b7843aa2ff072c0db4fef9fde10fa21ec43d087e169c3d5517d828645ee082908b01e613c28bcc5f1063945de06a917581063b728b9ccad0302355a7e6c62509aa3f328b8c097011f08d4047516f8b5e3b74221516d9d3e3c7a8b5c18b09dd42561fe83af08964252388c6930e22136a89bc4691d5244bc77785c708d9423e1e3912f0766119a2b2d1370ac903ee07d908e998301cc66051698b4e14b28b3c40d00f1378e03f8de2a2cb10dc04e42698d3a419a12fc25f0b1609a28b1c14b08c145860bb8daea2bf15042b9515d829a41da8adc4150795456620783eca2af104c2725155829a106c272514f81aa02728a4c0d51db940561619014a25f0ec420483c6a24f088403c512380fa02e405350af881a0fa2852c081019a027284ac4b307ad422618483030c0541de110833089cf105c27e84e6982703bc6094015802a007403c40138026006c03c506981e2041281bc3f7089611da813c06d00e213a2812c5c70a953b5e1758ee2810b0214043859a9d37083c8914de3889a029a676c26d0149338e0668edc88c300e406a807888b7116c230859a8b97172c3384ce186a60de439e44b98c3e123c304863b0e961c0425c4cdd86f608a43304c4186d64252612c3b50799119623184650b35092e03980752111091612285770495149e20a8526982f00d40968043080e409260ac0270169304e0a381049823088410c852c80071bcc349800307ad303e06f8ed6981b09fc0fb80250169302601b83ff0d25301e03f80a485e30bc48944c0184c2099c06b809c978312c45e04bfb8092017414982b2972702ec5c94bf78ba62fa25f6c13b176d2f8e09380e5021d2ac62a98ab094ef29dc61783fd18812eb616e90508d4704dc0978bac8d071a8c3414bb5807a00e41334baf8a22145c83b4bab828e13a25d4c10505f52e8603a90ae827704ec8524b9b8d261b641954b7d828603540d641138b5a17b4089865894ef10142008c2894b7008c08249f38036017404e47bf85de07623dec08101691d7e1c682928c67053420684e8822716342c985950a22144c28a85ad06d61d7c3de89f30226053467084fb0f7e2b1c581833100c201a40fc821d042633a4894863307d611b41e5808108760272319ca5b0b2616342338b9b0c66449c5d083fb14ee2fa42e98b7c94ef011c019812f14ee031c34980e509662e963548110974305dc5ee4b7d889600cc2898b7d17b62fec0978e9a8c6718cc5f34b9b8a262ec45d58ba31742174c5d48b7d889614dc56d4a5b97da05dc52d8ee3175d2d765f2815f1799044e2f685ad02261942584cba909622e6a581c06f00da0cc2089c7bd06d617f4289851502262b1c3a383ec958f01d403b83308c6718cc0bb8ee3175129de53b8ee316fa00e40418ac7009603d47914ac782ee2e6a53bc17702ca2e7476a8bb494b705945ea463382ca2f3a089c36b0f7a1efc4f98a770bea17f426381d90a26145c3198bd917de2f9c5f68035040e101c02384ad14b614dc5ed830b060a084c0fb8bb7034641a4096811304fe2e7c3548bdd206e0a8c3494a5b8a22144c5818b0b0ab62c22319c7bd06d61d7c3df89f303b20c941b4867306a21444289817717c62b1c5ae8633174a155452d89f1229e2d825d2cb6d13ee453c5314b5d8ce60d442888b5d13fe29ac5bb860f229d2b1e0bb8be30bfa164c275867306a2144c5d28ac70aa62cca5d2c17717c605ec2888513174a15643198b5b14b2453c4f74be3a24e00ec5d84ba58ab62fdc7ce912694ef33b45f549f38f7a1d7c1b5858d0b2617f428985150bda16b40a48b47174a1efc198874700ee087410983ed08ce27cc61e8c43188a301c5ff8c370ba6112c56d49f382920cc428a80770b261444813858d0b2614542898149066201dc1f684671bc644a44f984a1185127ce4f98a77185a12945d74a77889612b453b49f39752129461347bd8ebe17b42d687bd13e6) (q (ReplayFast.packedGroup 6 0x423e7d1861f0c923c1c289862f1d7a0eec24d859b076a16c421d908f0ab62cba8d3cf210342067c2c88599047e046426284e508ce01c405a5073a42a0b241bb8f112416411c59e815702a608e482e9073030e0c7488f83190c32077c5ad507386ee1414795847306ee3c4490d8295234e448406f909d056a01dc03481e9042e46f418d831923aa122430c81931e5e110414983bd0b6241ca90dcdb709aa2bd2905cfa309aa482c90ac32713c5482e1568e0923f723bc8f6c29f052e263a8d4cb370c3a46a234cc62f0d314726501891316c2470c4c751a99e0e183e501891316c22db42aa860e96b747d44fe890d16b6156c3074dc7855a3e8c26a8db79b8e0e641cd8db69f472c5458389d511c225b42ad8fa2a237472427550f3a2ea10fa839d0730e72176c2ec855b0b422412839c7170e32432c31c8f5d8ab22d6a796c08d010610fa6e3ce09073a371a187cf5d061e21e2795c04b0092068a2a1d0730c6d0c3e33985a50c260ddc324836706d24564187823901570b24790811b02ae02ac30c86310a863c4c8794f0796822cdc82e91e915e9150e2d286132242150c8fd8e9b2352071c8f645438b4a184c7838281233e00b40db81d5078e071c88d428d81be0ad2055c5110b92166c1468f2b056a019402e80ab0526150c0f88f2c9e5715a410b852c87770eec24d428d8a2217242cd828d05163a6c2a181f10a66180c01f8f2aa2b3056c7adcf5b0b3213ba847cf2711850c3e1b483670ce61694309851106ee19249028f2102361864318862f21e60c3c84791e30a56075401691590836482c234508f9d52423c908c4690826482e0c48504861f41741878b40a11f1444905859b083e423a187c62f0c62186423984fb0a02116c90d830f0345482e89b8ce3031242b428283c7241a00b490350f3a0ba2cdc57a8b3d23d22d0208dcf2102ae054c164836906ce169430985110c923e3c75e811b005a126c7a181f321e54816164905d0a2216442cc823d068a08fc8f1920524221864318862f240e3aa4906920b242a119c2398501033e0c3c5a0921b855a2cdc90c8a031226263c58a8327052e135470452198ab216cc90c87390e3218e431b832709aa275290ccf270bb6485e14e8890a42b478c01f905d222200bc1e18b41166e2cf454891e98b66156426a8fcd0c6e47a4469520b823a482c18c5213823a00ba908c03f059219247c78ebd1f7a0ed424d811d1dfa0c8c5818ee5241f06a40cf511b856a037c85650938c020d0c27845439d36150c2964f078c2616949028eb123523c1a0ead11b0ae614aa08dc5a50c26478c01f92050a22180c07d8f2b076a166c24d811b06363a6c8498f068237184c2d29205182207541988f070236424c191520d89ca05040a68318a40b478c03b84152409482e2fb9129061e03f2904c2c9069e166411e823f09e2478c2fb8499092e00fc7c7802ea40f3ce40fb520583aa14b27aecf5d24070ddc33a92019d6a164474b51f58c3a16cc2ac853b0e1618e28f9c5a1049143ce1648f8f0a223af48988493007a3a6c017831b0646071c8f94f5d86ee43cc1198f5d21e60d948fa51ff9e7214b47568532a3fb16a412891fb8a5a14cc20a8eb0a3eb19d41bb86270c563d1c8088b3516760ddc2d482c90cea18ac8fa91310c0a16c435d8ad7167e15648fcc61d13c20c9c31c87530e5214ec3ac81df1f622bca8fbcac71f6d44c62968533082a3ab47db9130a3eb072c0e881f706360c8c8f9c119066143ce33a83770c4e43cc0ad911106ea443c30b806b00d200fc01e85730a6143ce33a837721e547c686f8636a3df01cc109810505f947b614991eb81a20ad27e6c6091f9947a686f8f26a1e7189c32482c90c563d1c7bb90110b223c840a983750c2e4054879849b1e220ba42968533082a3eda879c617005a0ed485a911b05d243ca8f3c87d10fe443c5a151e58166068275dc1cd1d75478e299911b03a93d3e2e78f4ea3c30b14817815702a63c8c1c38fb11e2218c40f782ed1f763f9a869c083013d1cb6793872d0e692ea61628ba89d87185488e82c51fca0d245d4cba901de3b0c83a82fa97530b1486981d700e608645d442218442103c2ba51df858607248ea51dd83ea18bc84e831b0aa20c9431c51db8aa2175a8ecc2391ded475e14e90c4a3ab08dc0f781b68b47168c14b824923a705841d551d189da13bc24c91cf885e00ba8e6c1f3036d472e24b842d09d541060e481b69fbf18bc09183e71fbe134482084951e8147262fe859a9db7121c76d51c78c0213aa8e2c55b20e341c43e251c1958e45361108574a18b16d42cf87c50ab643127d2c353037e0d648a68fa48d170d4c2cf91c10d160d628e1c35f052e089c7d951c1837e08a486e51bf84663ad28dcce99213a466620783e89edb0a747b650e18b860a7437886648eaf195c2c48756a1af43842eb50cd804a08c46004f758b5a08cc7ba503fa0a61f121acc2b906b2435a806c513207d0fe6324900c80030fe40004bfb80c22fea307c60f219941362d5904c9f7b19247de515f86a646e27e4c403233133761aa8cdc99db01fc67644b989aa12e208bc067022d11562e084548bc3169c7e445798af217826f1c0bf1bc540562889014a12708548af4bad825a424a0fdc1fb175930360688c0c838308140e04fc38c3a3f0a8cdc40f233514fe207853ea307) (ReplayFast.packedGroup 6 0x2e5c6908fe5181a08cc3398d3b059218ac1a78cbb0202189c2e5813f1a720c9c7e0413f96062b1c6ab82c902ae02d465c813f03460c8c0d48213066104fe185813f0246349c27283ef04da35546a884ad12d534ee500829d125930367a38c0c999334ec2508d3c995f280450289d3138a3f344fd4c0d870a34847f282330ce60b2431591bf069e189c2e591d9206209548d18f691d620c6c10882b303ee303406f80db005a0fac65d815b166a2b5c66486dd020205cc5008a050ab232ba8ecccbb1a5a47645638fb71c4e04045008a050ab227ea8ecc101140228144fd89c51f9a3c444e94fe586ca3f928e0c5590bad34861c28d20a35711f42364d219a4248028c0c6171d75424e5ba902d96be15545b54fd38ab62dba690cf471a420d0433982ad111e3f4c0d3817b02ee32646968ce30276068a7bec34f0b2216648d5867089c70e14271834e9a4319cc6908b3b221a2ae2690c67306ea0b14690888f055a3df41c28f5a9efb19cc54c8375058a0d447be81a70a020eac3778fa7070a0d3c11290b711da02448f94f7d8c1e04ec1c5819e9a430e2481640ab81563cc405591b31a4202ac8d982331582460443f887d1efa424c5a1518187060d3a867c59f219d382670484a31a514586042809c9803300404182668e37167c2ad871b21953b0e5b289f5064e0d84761471b8e36175a882c41f1e9d02ae0558f349ea7035c0504f3590fe21f46908b431e0f3d847904d2182b62d0a48cc5830b1e10ea055c0ab061e348448c8eaf055935662d58f62923324646908d589b830e9c34487549ab3356430a8ba921f200b401483cd11862aec14f83631b82384c08284a1028e38626acccbb1ab23704757851c9d87040469b4dc19a56128c70c84ff22c124666908919058a18541a6d1810699246648c8d5986c60d8445049199a423cd448c4d218c9a0d9c6908d5906823a540858f691b82056c7614dc19a7205dc2518dc109fe39126acd047055934861a88919068232ec6ac8f0714062d845bb8101037e0c9c69091051a713c1e65d829f1fa605dc6964d59920a244c45089170ab604041938d59238234e2307c60f02ee3c1a48cd05d0c9224648ec91eb14062d84439887116ee04040df832705ca1b5436b8fa70eaa470c7e1898f16da08e481785130b923d4a8f5c29f070645646c98b4113c60c9c702912902d634b28ecc38322b223ba504c74d0da20b8248cc38322b22a6a055c30f015621e45bc91d9055a24641b191eb070e46d465d8a09020235128f5c2ad069708e41c3834a9d77169c2958ebb0a59479e0e6802ea3b3246414f836307063842757c3811d5d46d61c391d88d97168411386cb048e077c0dc91b49fa736c44288fd2815702ac1b38674a393016c3828476a03b14b429884090762169c1e34fd39a5a36c425184ff1c453e8e55f832713753c1e307816b1b093b0e4f18cfb864e2d02645cd2d0946388a635cc8b02ee05ec635460f99f6059468445658c3e135431d451da3da485c48940ab81560dd224dc4050ac902ae32486130b4a126c11c838722b202aa24dd05d0b4a184c187838322b2481408d86190c62278c5a083270a3a2b1c5818c11061a0cc490681a909351476156915923f63812187c51d061e19cc901430f8a3a0ddc8df851d061e480c1bb8eaf0c1d37b62ad8f5c9b8f013c1f2802e8c1f0ddc75a823f0b3216442c582c906923b0c88e815b02a637b46e3860f16ee2d9448b8b711e0e281a6e3c2c91e223ec410981f68c1f183c5adc5eb0cb1183e7d1861f0c1e41741bb8dc7064a2d6c0ef8323021a064c25c83d108e247a459b4dc786ee0c7418d8119030e07dc6e3807709c937b62c882ad03b60ddc3178f8f203a0c747888fd3030e47245b28917140e0d8c0df8deca39313547d1501d8c5e2b1c581914d0a92152c0f6830b0662019c0d4802f03460f8c05a4fd38c5e0ddc18e8119030e36dc6e5c4e509863f4a28ec30f1b96407428e8365046647247a3c5cd1e8d47261bb86270d763c8474b815b0b622cec0ad8b3f02b632ec2b58609165a156c8e491f915ad47264c489fb053a0c9c0808d331a8246a68188f68a023163c278451d8c56404444782c906ee189c74b8f770b22163c2d8834f02b62cec596860d0a3a156c2a98b6e8a3b167c2eb8a990e721c5c28e83bd088210ec839c0d922e90a2e778828b0526085c8f5501d86ee372c8f34f078b3e154c878871b2039372e187837722b2372a5adcb5b23ea187c5874dcb8ce62d04339836706d2193432582c906ee372c1928ac71ed63c1c839814d066213941098f429e0f0b2482e82391e26423c59b861d0c1e47d478381df1e85423e0fa90bca0e72c0c56382c920ba192483986311e86048c3a38f8f042617f4198806703523ef4282819f0346055c22d80b4a0e70c941a88b3d1f46187c26a863b0eaa1a2424d81a7075a0a7c90b449b967a14142399219166e144c3178ebd20e60d140a9917524160eec24d8489076a1102839cf210342067c2c8823f016a117c18590609b970ddc83984fb09fe423c90a8dcaa11f0b2478891a7211e3c4c8d451a79d2a467c272508f9d32131488f4dcb89a60b241bb8f1120ba3e8c30f863b0ea63e9c8d3834502a6472482e8fa30c3e18ec3a9871d055a423c905856b166e1564706839d1b95482e32485130c5e171c75e83bb0b35)))) (q (q (ReplayFast.packedGroup 6 0x3a6465785b7202a013c07b8a83201a08ec0174e138aa2156484e8ab49bdb25541bc8b6f9eae11425afc90b06a218545af8a0511862dbc55682c30c121c840dc82fd027632bc55a85b30c3a43c438d8739094243da657c62f03ea0c7a5b7ca050c120c941108ab50b6618748714b5f92160d445af436f864a0dba5afc8c312aa2ab411483790b72156c2288f2702de1cdc517c6bf23e5242e1618615145e0be40dc88790c12242c1aa8aad0e43156c3904a2f90f218541928a2f0442242c5568a611569088684e82211d31298687890df1f8528be32c858310f20ab44858355145e386c86c901f1c26128470c4a2f8aa2156c6f689850c5e152c1bc83051c2128162a8909d1bd9178613985e094033cb43f4490d8aa2156484e890c8bc30a7c16186750c2a1824620851d0f221e3c485864d11de230c2eac423235a2384247861f09aa175448288d312220ef42a18527213a178448691e9128b11f42e784668a87182429682fd0aa203fc2a149118846110421d80d922ea4432469d1ad08460cb419782e91db642d4296843f078a455423085048bab167c2ad86370ea63e5c38e90cb077a3d8c21d88d308e616dc2ea490ba1f2230a3f3c61f1d451b2605586c912161f9c1b648b59db610fa3f4c0fb02b91c862d0851f0e421c5c3628739048e15ec2eb43c185d234ec85a852d07820ed47db862f20291f9e13980ab0cea242c161864d0c960d4436488b5053e16843218609143a293421191ad147e123c30f84d512220c944a2899114c21f9c17990b50a5a0ef42a885438a8612a23f3c7e90fce0bf44fdc1cd135744348e58ed09323156c31b87531f2e1c7486585dd077a11cc21d4945949a28748d68a3f09aa187c161829f0fd21f9c30480ff02ee060425382fd037209143608fa70e2e1c6437790cb0c6e0eac53085510ab20ddc28881cd0a5629a41e1862f1dfa00bc0ac910c922346b451f861f053e1fa43f3863b0ea61d547d38689075a05ec8f98245044e06e488691cb128a4754768490b84e602ac36488b50cea182448889ab064e0d7c38f8a610c26242a38fc5a1037e156c867851f0bc61c7a488c273015619d430a890ba1f22872364c2730cea02ac2d686c913560c9c48583510c9604045268a1d0c12108c8d68a3f091e187c26a863b0ea61d3438e87070da212a417283bd03723d8c21d8533145e11cc53085b70b3e156c2ea490b84e619d42d680ab149a19642f78fe114391b261398687988219d2228c22906aa3fb414f86e31d9e3e9c37491f302f60eaa1b7c29f04520d541d386ef0dd63e9c36f91f302de0ce2139c0ab0ce609cc228836f0d0e29c45ba8a05122a0d4c14f83911aae0ab44c883791c211a1e3438a6d14020c9c6ab888f22be2632343c36f07221aec6ab8e970c4e0ab444785b10d0e22cc4d48a6706be0c9c2ac8e0323ee386a228c45114e22dd448a8355053e0e446ab82ad0d922642228c45114da24441aa83911aae0ab444786c91319114631583910d763ddc6ab91ab0c4e0ab44478451121626241aa86c986f20dcc70844518ab211441bc895f1f9a25ac4bc91ad12a5114644782ad0586389c2b5861722620734903831b1e860ba475883551c2109ce33980ab04e6114432086c916ea281430882b90722355c74b862713223f042d88b6f06f208b48dd8ce10a1e0c9437186e11e0209c40ef831902462c5c247892d8c4a1d12364c0ab0ce609cc22886410d92280419382b906a60e446ab8627131a2dac670850f0c3a127c37046c9815619cc139845107221aec6ab8e970c4e16c4343c68713f60c9c73a46878c12156430e8687125a257c1938fcd23ea18e45af896a8d0f18742ac8379045a0a743438325064e32bc091831903be09c4364853a8d0f18742ac860923ea18e48dd81df0ea61a1c6574e7593f646ec4c4445194e229b44d48609064e11444a185b907221aec3138a2d14ce3f342ac861d23ea28f431c8b5f83be1d4c343cf0f0e523cea228c6090b9a08bc1c986270ce2299c31491f5147a077c7e691bd145909ce33991d90c822d7c5ba862b07221aec7bb8d571d2e189c57289911f8216c45b791f906f208b42878b630ad6167c2a98f6d1cea1cdc39a86871f4211441394cc99e021c7413885d703be3ffa5afcd570ce618ac1c886bb05863ddc3138357199226345708b6b06f208b48fc8b5f23460ce40a78f79167547e6161861703a644c28d1c6e10e321b8c39485551f861d641928f11162533261c8862705861aec30486731992257c4c48fcd234625aa664c67306ae0e4474b85b10c4e0b0c35d862b0c120de4116829d23da0ce40a791f9221a2cd48d18cc8a3f30e443398f79153147b63718ecf1e021ba413883a723d7077c192831a9f3708b414e8f9b066940161639004a3b319cc5388a6d235718241c886bb0586189c5168a671f9a28f48d1cf431e22077c19291f4893f182424f504188260f1a664cad715e63f3459a43ef87de3322802c23120813d1e20f91aa9d63237c4688fcd12150a1620f82852355392e11b81f1036d097e01e803904bd355e2e6838f1d2d34ee85a8d3b0a59354630f90049a7b12141e54d3b882a0f1a693c47d1a43107c21f4cb98b723c9a606c6df1fd92e5e0c983188b9701cc03682aa861f422c0a38504827f087415540ab861e02ac1c2813e87df128c2538e4a827f) (q (ReplayFast.packedGroup 6 0x18f659e891306ae18248d68911162a0ef424784d509b21d343aa86df0e0e1a247f684a90bc3057c1d445db871a3c422eac2730ce915ee1bc822d067115968d7875289af0c9c2f043ad82460672008c0110d510a862698746849309cc07b8aba83cb124430140f781ee1b241398675015607942ea83570aca092419382b90bb60a842bb857b0bae135c39c42a18d92079405582730cea03dc2ea856504920c9c15c83570bb60eb41b688790542461459743ad8d92079405582730cea03dc2ea856504920c9c15c83570bb61bac1bb86430c12044c860822f0f6218f430988790d86053c08082e10d8a1b4c36b825123fa1bb43aa91190a6a0eb43f381a711211b0e15c833b09ae1b8231ec32705720d5c1508b2e8bb70ae41938551213a1cb48d686d48493092411485db114109261ab86c30b5618242ed836d114243e443c85a1049227d437186ef0ea61c8440381b9064a200a2edc5ab0c86044c117863c8acb09cc36485d506ae18242ed8327057246ec2b245db84e61b2407b81e50baa0d5c33a85ab0c8602ac4978379045a16e448589f50c2621e4486851106da0ce43e58ff50bb524360a7910d13c5176e2dc86e30dc23b3c780871d0e321ba48c385db0fce0eac051847313aa069c31891ad024628040ce47cb84e61f2c3e481cb1356278a485c59f0ab6175c39c87190fce27548d689e29123479415891b9161d1bae1d388910dd615dc89a48d3805a0f0c8f148078c120e9c1d684d90c720ddc0d389d50bc6048c19d814f033d09262d08fa70e3a092479385dd012216dc239843f083e271a3f3c6090fcd200e1c687cb0f9218242f585f123aa3c4418e89d5023a187c26a8f2f13211a1e8f88f268bab079407b86c904e619d430480ab0baa200c1938353100e0db443c88c30d0e1c7c7618e031d2a042a403c2730cea190c36481e50baa200c2d68113045e201a448c3a70dde1bac38e86df21ca175a403c35305720c9c54d8e130d82135c37086ed0e722a0c1d685b702ca405c2eb480381ee09cc4dd45d581ee1b2413989bb064e46ec4aa41e581ee1b24139867501560a7c14e81e506ae175440188a1121a0db419382b910f20a844824803853a17541ab85ab052a190c089822f218218f419382b90d8a1ec630491cb235a46e4396810105c21b5c3aa84d90c721874587472d8c121564587810114121362362c3270c12040417086d70eaa1b5431c861d0d8a2cda36ac5510ab2427459b46c5871a423a31ec63d13c51b0e2a88559213a27f231ed1cb235a1b044ea91b90e5a271a2eac3570c1224bc19382b90acb040417086d70eaa13644b691ad12f51366304856489af182436a42a18c121b0a0f2c29f04e6230c13986c901ee0d5c14e82a305420a5433a86430c12044c2ea822f0d8a184c54d89bb1f460ae408082e10dae1d5440388030c12384c31e863909aa135c26c84a10c3a2a443478ab509221acc74c81f5211e42240f2912f1bf91cb67e689fc8dab1b4c38c82e1094618f2362c27301ee1b2450283570c1226ec7d18aad05721b0e08082e10daa1b5c7cb87552196128431e46c18b9e10a42cd4687940a18241928221156a187431c874d0da226ec2f0c2b92071175614e89548a87020c0ae43c18c3e13542a140f784e619d430a80f721f20d442d586c90bc20b0c32180ab078217542d082290d0e1cb43d886c1007a06e40e682471f4e1b14377873f16de3c9c1bb85b30d8618bc433c1f506351b0e43386c28f6314441a88325065a0cbc17482eb223242d4296803f078a3ab431785c91d32013c76d88d314021e442db8ad905221c8c230860e8f231684793909b0e6e05ec517472d8aa21564296909d10ca219c0e686c393562cda360c2c3216a14b417e83c5027632bc2b981e9071a0c62343c6c904e6178407b83c10baa08a42d086750c2a43e41a8868705861824502872d0d860bf40dc8721048e2cbc36091ad0e321f9c58346c384e61784364868701ee0f042ea86410cea16ac114872d140a0b0c09d8caf0d86472c2118911079601d48bd46c38b4218245978b370a1a1b0a396c6750b56185487c82c3064a0ba411091d50e5a472c488803f0796018c4d5472d965e298459b46c38b66187438d872d094210744c845d58cea185487c85ab0d0e0b0c30487910f1e175447743c184e619d430a80f721f20d442d586c90bc20b0c30483c10b4208a4448890b0f6226144bd91ad12da123c30f84d50a8618dc0dc86c30ea5150e85a83bd0a8526161bc85b916de426479347b1865a0cbc174836f216a14b41bc803f078a1ec44bd80791db646b40d591550a09242e11485a106a21544296803d037207341238fa70dde2dbc1bc87b1135625ea448c3c104e61b242f08687055a19d430a80f721f20d442d588910ab6242c4bd91cb235a24444b6915b079613542098e349217156c28682290b42190430483790b721c6c3968f270942107439b89910dbe41b2448c98506f22cbc8d88450878309cc36485e10d0e19d430a80f721f20d442d582c30c12224447783790b7246b448888e1077a123c30f84d50e3624141e0852d0a8615441928dc10c6d0f06139878f0f2227ea07bc2730d921784343867512161934321861512162d7c1e0835105862a6c46191cb0b4208a469d803d037207341238fa70d8a1bbc39f8ded1c26175c2d98ab50c5e) (ReplayFast.packedGroup 6 0x67c04480b492b347848da46458996132424983ea8b9b1ef40ce436f8c8a17347aa427386de108c4fa8edf04e60e4435d84ef0c4e056c343427386de108c13989f51dbe0e4435d83571aae13bc3138959029e267c3708719145e13643f383270ab2279a517c9cb125a25924fdc2ad1c4527d613989e9064e27ec57d89f514131d3426c49f584e627ec57d84d5140616ac24789e9064e182438386d1141229444fa88f506be040417284a9037240ac1de86130a652826368827313d218241a984d693f746b41b7427384e642c2343ca3314463f34527427393f60dbc21186090cf616ac30a8edf188219641b38a51146622ac26a868704e6293a503c6290cd9281626a8e6693f742c433d85ab06de185432c8c4108463b7c4fd8d57055a0e444bec88709c23dfc50282eb191625661bc896512b23f34313897c940b0b0c315831b1dea04ec17e81b31de2189c90349fb93f6280e33d90b093f70dbc2118edf1882138457d88f509aa355c4bf82ad06f20a5c1c88e2286df280c4fd8b210cb60dbc59289d7148204044fa88e3053e1d0433582ad197634d24fdc9fb1407196c1b78a03164a29042d591029407196c1b7874116422c94620896f055a221c1bc83911c5127f630a8f6e938f0d5c4cfc57b20662492337c3910cdd1cb6396834e930b0e2c0ad8f7c8bcb17943a14791946617744cf438f821a0e3a1b7c36f015619ec3048b2113ae27ec52089f511c61c7c58e8791071208e475a862b02351e46590867b13ae0c9c1b089fb148227d4471829f12de16e411383850f2215643138b1e910f0a7c14e88868e4b0da48df453b86c60d8444d438f864a3bd21b7c0ab0cf618544e38b2106ae18ac1618c4111c61684114836f071e1c941928ef5063604ec0ef81f505fa14ec58f472596420a7c2d086bb07262b3457585b709b23f343a98b1f0e3a476c84e436f91c608a4590829f058618ac1ab896f055a0de42dc839123da0dbc2bd89fd1c0a3bd44c2816b09c204ec31a8d548a7706e42d985590c3a14ec86e86bf0e49280617c800305fd1fa68c587e8938f02ac33d89c7148127f61c88f1093f7182459089d706ae0c9c8dd84d712de1b5c3aa84d907262baa4fac2c9070a0da47f449d5a04e354a4e3c38b2305264e47f8555120d26461f584c88e3f0c9c38f498f821a0c9425c49458b5a044c809492f88260f3a1c9c62907251a1e2d985590c3a1a1a48bc29d122d24b619391ba922f16e42ec4913807e00f4299471f86be1c7a486d1e71a750e4e2e683930ce1242e5638fc6916b123c6a8433f867e1baa450c2330dd50486090849501f922463188f8c90f717d416483831e42055c7c781531e4521ce3188fbc900f021404f4803887e34f422047cb8b26180a3d8c4070e211cb611983748df7171c2a446efa39646e22f2c57d0bca0cd2376c4050d211bae0ad8f208a5715441de852a8d9711f4882467f88ee19fc37d449d8c6e127486546c984520a7c7f691d323e51b16026804f0a9d1ae62cc82628d17078435c86a88c7b16cc8e045dd864e1362271c1b303ed0cee2d985590c3a14ea142c15b05090a462ac861d0c710a1616484e284e70e4431340f786f21142055c27301ee2ddc14280ab14e619045bd863d20ba281c15c835302021a2c5a091ad23962c64247833b0dc61b8478086d305c606e43628b710522264c2e491b9088a11f47a8429186f2177414846c58a1e24b22eec87710f60de411685b904e2077c4d58231059606da19dd1ad1632108c2ee8a0706a60ae45bd864310ee21ec670833b132608a448b8113215626ac86085c900520b2c5738b7107e204248ea83d51a920944697468b84e603dc0558a730c7a4174503810116ee0a142ee835305722dec3218641053e0a7448b8993022643045a091ad23962c648dc848f16e2143c31286950e8a1b3c37082e1073240ca2eed1b116810a4648b82290b42281c1a985ab0c860d6434586e316ca3e9c38e85110c26091c8f988d30372024429685330aa210542eb85dd0b6216dc239829115cd18f613980f716ee0a145bd85ab10ee21ec0558a730c2a310487c891706ae1684114829f168218f48d882c30d8a3fb43718fa7048e06e48ea89aa8d8b0b0c211887710f60ddc4d586c3004a475404d8e95042e22d231ec917053e0d5c43b887b13260de41b789ab058e3f8488685f7029e15ec3718fa71e021b2a078c0f1021117560dc8527859647521e0c42909dd0a1613980f7157d09262148f4e81ef09cc05580f714de09242ea85ab10e621c42938a030c2a310487c82c307820a141bb863d2396244436189ab23aa07348cf83ca8c7b03dc1398b3c850b0f0413980f7015629bc12485d50a4e280c1618c410c2a43e42d586430c7a0c9459e91cb235a1b14289862f0b9207d48dc828506351b168d68b1509aa24445b686c9234e3aa43628ae307aa0e3473643c184e603dc0558a6f049217542938a030586310430a85ab131e1bac19283c104e603dc0558a6f049217542d585271406310430a887110e62cf48e58423122226ac012802909de3aec1e58071090a43ca375c3790c79149e1ab8609064e0ae408082e10dae1d5426c8b15235a2cf21e0cb3d239646b44888b150a4e456c24783c08dab0e3434c46c990e221cc1c686c28d8b108c4a246c38586108c4d581ef23aa13bc14482e9172d))) (q (q (ReplayFast.packedGroup 6 0x353c68d816302f234148428c74938f0bc40a6850685e3141c1788508936705b464a497f8b82257a1e1c5a71e5e00bc1e1843a92fb185c3a1496f8b9e25124a5c513129525962f584ca927324e432848e38c12238a4a5c491201524e62f784ea924b156c87590ca921b32ec08482d1069123ee1b38ef70b16440a279c15b09e63d1247cc5590a711cc630d873091eb18541b3900e91af462c0ae48b99d661f12450c5130ad6313a37dc62f0df5226e041914e8feb3eec266449d89aa123c30487090e321274254452b86fe170c116907a893b14ac3f342d58ab6167c30d86090eca1d8c24e8f970e32147c16a8638893b156c286861b0c7e18243b287631f2e1c6424e87448fe702cc2e787f19e9e166414747a38b220992392c13b06311b468e591cf09d5197674f8ecf21cd12d62aa87488237187c26a848f0e1a1c6425a8fd90fcd0046008811b11421b422e5c63109223b1208dc65d0b96046a375c101001d18ce165908289af0e3472b411b89ae046c551849f1365172e08d8d570e4a135e0088c4111e90a167338e6b0c6a3902008c28509ae00441b682c90da2046c1af87a2850b1b4426b8011050a0db2270c09f21a6021c27843d382b63be2008c6d102360b0c00886eb02b60e0c2cc84f10bee3e3c3f98f6082a3337435e401189c2135c1b986d102361b840088a110236053c45c837b02363fb437287670f8a2a72008c11b1172046c50886d10782186c26b8351023618241bd8a87091e09cc16082bf09aa123c1bd861b02361fc43fa8a790b823c7c27a8cdd0ec61d843a5870d0dbe136425b84b51fda0ca408783d302a20042270c11b1546135c1b986150da242c41c886bb0c9a355c31386e109c218cc15684d70da20de44be897e89c3046c45c84e10236172c26a8a868dc31b842c98ede910f0c9c30d8ad88f47235c55147a19b6e39123a1c91312191a1e20884668b97172c4fd46338d0e29422f4c67b0cd9172e14f85e889af1b4426b87430c66046c26b86d10b961d0c75787a10c2a235a319c11b1545172e3d184d70da21d0c33b86331d5e172a3a1c15b2069135e32e835709ae127c47a865b0e86221c44d474389ae127c1bd88f50cb61b4433c8c1f1db223e437084e11cce135457d874315ed1b8632384910c621b8247cc9e90e862792455c03d00760bfa370c6152119197608d8a108c6713845028afe8b97124431881231e12132c319840d09d2052c2e58fb889af046c26b8aa30236284408d83791aae252a26bc8f50cba295c47d84d7110e27b226bc3550c120d6437086d309ad197632e835706c622aa32ecd57072219741568e1091eb046c55048f386fa260a46bc61b117226cc4a5832715b1221e30a87a08f470d8c47c47a18cf219523c8c6150ca91d4e1c68ecc8e870a7c862472593662a74496894a8da3046c549465d910e23d42f4c29712fd0d7e0ad902e84e718fc2f4411b8236138432e838306be1b4426a90d504e639cc1be896f0236138436884d50cba1e8486a8273208e32ec6b2810113ad09ce13986788da30d7c30d865d07061e8408d89cb064e2b8c39288d714c22594823815b15d50d7e13987a113da0c9c08d8b010cba0e0c30484d90e9a1b445ab85ab0e4a23ec1af810105ca06fc5938b4b02b6184c904465d8f42046c3d187430c36279c1bd837d091e13543c889390ea61d2c38e8e9f0e023c7c511841f0b9e29543218945115623cc32e8a41049229442398f1691e73dcc25a8a4f07a23a623a1c7a1023613841398b0113da295c15c8641064e187c26a848f0c1213643a687430cf2311a3d1c7a10236138413987a30c36279c26a88f30f221d2c74f89f51e32170c49c48f38f461e8447984230236279c26a861b09c209cc24f89f5124a170c78c87610dbe271c0a78a3302ca13c48b58499021205ac68a49f5871a19e473948f38f461e84520849f13ad1e8e3d0811b04e6182458089ed14ae123c30f832706a60ae450485e58c821b7c2f247a191e60e0c8c189f514e60df4479838305862c9437582390f461e848854a7391e60e0c08d84e104e629cc0ad8f4906ce19dc73984d515fd29ce479838323062c92479ca8313ea23cc1bd8a5491e7295408d84e113ea29cc26a82730cee39cc1c68b250846186c47949838b863c62479ce7322d6379c4c181650b8623cc3b08f1894e709cc5398ae382362bfa566c38d23b927d61398a7313e92ad62d586790ca128ce0b2816b1bb245f46aa49f584e62d5a4f3c9cb093e28ca479c3570dbe15ec4c148e38ab6432c2508636823746b408d453b871a3bd208dc63104e6182459285ab156a0b244fa867922062c9c30d81231f620e0c78881df0e4a0c948fa853b11c60e0c39282c91d5e08e434c811b11e61c7c5a2453b8a761a644f349f5956a0b24592863104e627d430d8acd1f620e0c788872522523a6c5718eaf0472046c33c89e9205604046924ae3864a238a29dc89b124a14ec3ad48e393ae238c4b78ad986be1d6a566cab5164a16ac30a8367059218c47d883831e1a3d240268fe5223a3ef44898ba8956b2c944fa8a41093e275c541c27314e719e44fe453d9e4a14f224fc37b0c3618fc19382b906a615e424f857d8dc215f22f4c5790bd21d14372857d8ec6439a2bcc57d0af129861b1875a945f05941d4470b8aaa3f0c385874893eb09cc593499f8346) (ReplayFast.packedGroup 6 0xdec78c87610dbe1d8c38c8221029e17bc7f0811b1556185455983570e0215ec4a942a18c360a8215fc2210bde3f8430a8eb71501046e5558a4f0aaa186c30285ef0bd6046a150d03f13f509de1c68a668443185455582a10be20dec13b8979071a088459a88671d3207d434c832507a23d0c08684b915e50a8630a8a4b04ee25e48da836511da0e1c52782ed166a2c9c39c90f116750a6e4b184f512ad09de5558a4f0c2a2b8c59d422196963cfa08dd0591e7e0f443b184c70e323f5a075caab044218542f782c104ee03ac26a861681d717ac30a8a4f155613cc1bd90290ec6186c38c870104ee046c2e187090eca3c0432d86050be218dc31d85510ac2158c192832901d6077c2a6831f0cea1314729411b92d6135408d8b25164109de555861b09e60dec81487630e321c0438487651e02088452786150c0a17c42f785eb02460a8459286370c7615442b08563064a0ca4810831f12fe077c02681f301d61eb4590854907ca25e42118ed11d4d03ae1bd82770e5e010414d839f1d9214ac075807f0bce0afc1c78033006e12a21c7c68d0d020efc0b584a885831d4455584f306f640a43b187190eca3c04110861b0c2a18142f885ef0bd60b04586812305421ccc31d838d064a26247d4831f045a077c138839f1d92053c87a8b34858318543a8885f10c22aac279837b20521d8c38c870d0eca3c0430d863f149e143430285f10bd6123c3f3838f09b222d43a281390ac2158c1c68325021a0b044c48fa9063e043c11681df0d5209c414d86928ea32aac279837b20521d8c38c82210c36293c30a86050bde155431b87e70542185e7f08af289e72aac30d8a4f0c2a18142f784f30c2e05542aa8f730ec61c6431b87e716bd185e555861507062d5c30b874b1d3e1cc45b546178c2a2aac1c18b570c36293c30b8733161a13543f38b25205913ce555861b0c2a17c42f584f320521d8c38c870110020e0c7f2838f0e6625ac46f875123d62982399c6050be217bc39948019556186c27990290ec61c643808a4f0c2a250c5718a6c8e0318142f88acc89e72aac30d86150c0a17c41bb837d09e6250c8ee81f51d321d2c7a183d10e023f4451e44f38bd617c41bb8f8f06fa2aac30d861505da1eb44008763071e25ac279897890031cc44c642218c2a08845b1815b10021ffc78342218c2a088455c8a4a96bf134c3a38a3c957318545278aab06f62d7c1c68ab912a52d7e555861b0cc61d8c38c86150c0a17c42f7838f151e1cce7888325054218ea110cb6f0bde2aac1bd873320f2053c30d86630ec21b7c30a822106ae2acc2bd8b57071a254a399caab0c36198c3b28729149e185454082211566155439983d507a23c2454742218c2a2aac5278ab904422d7a5b7c61514352d8e30a8a9895732b8c55c4b5f8ec61c644c689790ab61f9c4a991ad12d52d5e7b98b4b964e1d8a5a2ca17235a28e2593c7190e4e2aac52785f10bd612d48f58fc2871f2aac26a848f071d2c9630d873120a627ea590c5c91319118e2cc846305252c662f785eb09a12aae30a8b3f0c2a17bc7f08abc94d31b2c54c46658b6a199251bc5530eb1088630b838d0442219a501ca370c2a280a33dc0ab0cf50bb61c08eaf05da219a10dc40f043615d2433c5f10bd6219a533c699098a3a62532c3e109a11d2630e8fcb0e910e3e30285eb0e1a1c6425b838f0c75298e14e8f5694b323cc759857a949f185c30a85ef165a3f845554a458cb628de05590b08e37167c2ad871a944f414c3f34961a2da1d2a2dbc5b70b72258238dc5d70e361ce4250871913f528562ac855316c50b5616a8730934710341f640db81b60ad249ec327074d1f6e20c91268fb30c9c305863882ab293c5338b19146e1f643ed8a1514ca187c26a8a45221a19a40aa815914d2298c49e8a271e3e1d8c38c87e71d4a27ec2a889a32302296249eca67149e28545228a630cd229a48868159230a16ac58c8a3708fa3d8c69386cb1d52026c49e8469053a0df40cb81931ae638942598e1e963f10a45204b1d86fa438232fc61b0cbd2c6650a91ad14892c5614e83aa8fe3048c31885cf01660e343a981a30fe22c540f781e91632416c26784cb01160f6c300828f0e560c7258cc14b00f2103420b8468962b0e347878f43237a0f8411d86328fe302cc2e780dd01b61fc2587c29d044e47ca35bc02500520572006c6a70d6e003203ec07d01492c1e12a91969603050c0814aff873a392257dcc870302342a3aac0ab1edd1b5e36b875509b12bde1b090388bc308e47f542e18bc20b82450c51111412b9e1c5910e91a7169c46946c18c8e1b02571c37d23ad2b6605f8fc8954702f4676411780be045a4ebc62313ad252e323894a928b190c4a2487b8b2a21ea550c2cb23992a761b48f748cd319cc33442758c4209d2549c06f0ae92a0e6878d1703023242334ca830ca224e42f5858f0cd12a0e2c185890cd217dc2754a79884616ac49c4a7388e610fa4f8c5590aaa27c252bc5a51225295655c855b155529060598ed29467143483789fa92cb12444b2865885bf0d4c16f4a2387620f22508c5291659282632385130b923b82502c58f0881160632085c3045a16024fdc60721f927d638c857c92df190c4b749ed8b5a406a4f4c5590eb1279e199836c93cb13b427785ef1f15275e2e084f50ccd25fe2e1897e9397)) (q (ReplayFast.packedGroup 6 0x1bc479f49818aaa154c10d4857809201341494595930201342c68595070e215c4c0c5ff1301022601d85170a2a0224077802e8333066407e40938ba6024a4c4c98917cd262e4c58407080a30f24c5d05f188926265ed853717dd2616200840718552606817815302ae3c8a4bfc58519a12566859912c92a72e045ee824317b125160c38322922b08540fb48f7886e0f22260c5130a2a13041f648f58bea17fc2898517063a09f483f454991ea152405588f691eb19e428885130ad6152447a8c4e921f144428a915a8973144c28a84b891ef228447ac51311ea156c2a98b7091eb14442898f5d16c921ce288851704a2085c0eb47f58bea17fc3fa483997de2fdc5ee4549a282152405586788a9314445b085130a922db23fac31b031e0c7a385c5930a22161428a84110b7f10fc1e6456597ca2e140b08bcc8a93086c2aa8c4e869f0d3c6c8816f19290d3e0b2817b190108fe11f8d1b02f631d211fc1770b7d08f620b8f84828b3ec41c18f59024618c41648f8f002e15240a6814502ae054c2b2814900ea1b1c0d184c90c8a117c282414587063d640a2814d002e3ec4109863105923e3c091834f047a048411f85648d8f004409f45bf830232522b2c63103e6371c3fa4549802e21ec7d883831eb2084c19281df0c620b247c78f45066203ac4ac900f11ea0ba47f388731e42055c7dd81f30d8e2cd42b285491685159607586310aca16fc7bb91308b7f2dec30491f516f115960558a07132a2dec5b385bf0c3a15542b28fc28d8f3ec41c18f5904260cc47d8801701d618c416483831f1e403c1a88fe511ea25647ac832503be3d144bc86c70e1624523c7c29d1c5108f6817823d03ed1cb639683488f0f00b40f983ea802f0e0c1648f45002e20e23bdc5831409005e1c180171d5e019c7d88f5904260d9c198401787063d6419280171f62084c0fb86270592019c1988fe501d622ac1a881df1e8a1dec41e879f0d8f170c1be86c68ef71c2c3c346c7852e1b1c7cc4777852e0a7c3d3470b87063d641928fb103be1ddc825858d10f646dc385878e8eef0e0c7ac83251f62077c31882c91f1e3d143bb88730c123c840ab8fbb03e6239c8fa88e88e17144c288887b0ef21c2c3bd48d38c663b02435c5eb0bde19b2434c47d08d1218667384531d0d210e7478e89089a33aa400ccb31b42059c6b0465f8b82197a3e5c05f00c613923a1cf4f0f962902167c5c903ea0b3c4a24733a3963b448e8433fa1da056c19f8f5a8cdf056c4f245a98b52072c866466d8096013c26846179032205c01744f389e645641c184f389e629b2291c5af1ec513ce3ef84f314de29448e58523147213d451484291d6e0f042f781590cda31043378617079a16ac372c3cd0f5611f46938ce308d119be6208eb7093217bc8e585a50e860e3c23e8d27078a338c89b466d8c462694080866d10f2169410d836d093a25bc3b188f3127d19b630b83cd0f560f2c23e92108c2f356450b452389562d12279c391220213cc32d85f70cda02ac52844f382b626142fc860109e51146027916687e32c0c859435986f60d620e4c1c90c2d086e09f821b16710cf63088af68437086c8868ab6843711445bb815b14d60dec8e5886910d60564768815b14d618cc0a7845116ee086c19e898b071a08dc29181ef237a3d0c5b483f115be2c441ea84f51cdd148e1c681f31e86148a19ec22d067a0ce415c835d13fe2dd4620890e8a4746e4124909c843711445bb86e50ece148c79f821b16d115f618d8195063d148e2288b770b3208dc76f898b1622188c4c1421b8436191c55b91ad1dd22c4478f8ade843707cc31785830b16153c2a58aa10a46086a228c65b015611442c7866e88a3196c27585f701564282160c173195104fe399813f16a62a7c55a8b2305822a7a138c6d30af904fe54f827113d62c8c5a7813f14a62d4c2118c4109de23dc0a7845084e32c8c6ab8981169e0a7409f8a530b7208b467091bb0dc60c947808271236e0e4431581df0b1e471c18d47cb88160fb22dec6250b7913c632387cb09e11cce09f8b9914a51c06247862304e51a1621580b108e115c61c88a0686bf144c2888570859f153c2a583b7233108f6167823d069d04fe1af838310c21ccc47b8981052e1c043428b5306ce20045818f21027e42cc11f8d931b623b740b08c98900321845a9836713d626044008b550b861ccc47b8297044e1c04342884310820b247908f11047e08f457e862311e61d947d38f01238609c45a48a9f03be184c4699213063121863808f4890bf07d48de468590be26041afc2c906be2c8a2dec5bd0d09217e1be8b551003210c4208ae716451d463268ff50bad0b8e308810105c51cce8d98b528e5f020c017470182b62c8a333c5c306fa199a0f2c64703c91a360cf80890345092631785c70d8a07d41c680b304921b541448119181d11fe075803d00760bf2056c47f015918de0758a008c2f073430acef10a9e086c2a5457b841e47ba2b1c14f06710bb66a584a71cb103ae17680eb140515261c585e889e7404433844b9881e0faa1c7c4230652110424391748653108c21d42ed81d618542f78b431fc22b02160c5ef1fc10afe30f8fd0844307cc802411ba13a0552075c2bf01d608842f784ec81d708842f78fe10c2a056c50d82210bde03ac7f084f50c2a2a3c555861b0b82) (ReplayFast.packedGroup 6 0x5b20cccbd303322f5a0c7c4c7019e17d42c681ad03221404338818e833318d45e4418f8b2614442c285150cea044c67185be82db02a40c78415011206640b684c7035a2e2427f84a3172906660b69003172a050c2fa85930bfa14442c2851522720f343d58105027645f42088b9100462e2c266843f09623b740898af282db144428a80710d41034648780a88113063c05485110a2a2e348ad912517de02245ec8207006a012401f8be9080a07648018beb01a22f7441c816d0196066435891a1176e03b4791808112a60c2c5ed839720a1066606586ff08f503460ec8be9009200fc28b851503c603145c08081005e03b447a81d90092145428b803f17d2078c0628b81010200bc0768bb720062fac0cc80d10bea17f4289821d1de610245f38989099a12c42828af883c702240cc81d917b601145f78be9080a2f64103803509e21a3c3598bdb17de081c28887ab1312078a278d00317d604b45f641d9a0062e7c2518bea82db2f7c5f7863509e102265f781d917be4494288851720062fac31a84f11406413c439808917022f840b68bc489e320e410d41d983b21efc1748be103062e7a20acbf1015213c48018503098e144428a85ff082a0f2434881ac8d430f24348c5930b0a0374889467f88be3bea2ffcc4f22a204fa278d1250151063e054818f0d210c1e02f81ac831f028c054858d0b26144c357818f08da3bea0c7c307031d131e03a9138831f02a4357818f0cfe400c38585fd0bea131c2ff85ed09e2164c2c680a308d61a8461a8c370d6a3aac56c46a18d421b6461e46a1817e378c3508705206d1c2e2fe85f5098e17fc2f684f10b261634051846b17a62f3c36cc4ad158519fe5ea8c390d5e30fc1fb80bf031e19fa35ac0bf20cd063e3578513088a3bec0c746af8a22145420888f6860f028c054858d0b26144c357808322ca11b477d818f0bea1abc10985fd0a2602a42c685930146020c8b2846d1df6134435a851301523bec80183068d6b16342c980a308da17f42758ac28d5f02a4348c70b227112e627e918e831f063c61f844d18710c1e5df8307095a12bc5dd4307986e12cc5de4213809603d410941fba27201d4082418f889e114c61a40a983f602a45d38307097203bc5e68165031e2f9225cc0a9174e42ec5f2869101522e9c85d84b917c90c1e1838be509720c1c5f2869182ca2f32183c5850b2610ec0548ba722fa214485d8a99179a008c089809f060d15962fa85fd0096013c26644c18092401a195c1ff065512e60548ba702fa05ec60d8b851dae3e24666439785a63b5213fca5b1db907ee0fd8bcd04fe0c1e0b78b8484ff30b42c985fd09d602a45d3803b0bea161428985170a2a09fc0248081214a00bc21d80ed1772290457584d10816452a13fc0a9174e04ec0fd80a9174e2df40ce41fb8b2617f42758c2d01522e9c2fa81fb170a3334025866d1772290441141fb81522e9c428817b17c907860a191928113012404440ff8022136a054c0a9181603fc601898d03f607845c280d50b2616140c7872283f707845c280d512b107860548167179a05cc5f285f50bfe2e0a07fc4b90152302c01c80d703c21fd45fe804d042203fc47a81fb027a30a403c818f174107865f28b5d02ea2c1c60d40ff81ae07840548c0b01fe280c5fa82db04fe04c401985130a2e09f461188f509821a4c36c832b07362f9409e8a0103590786022804103c109fe0548c0b01fe08241028c0314062fd2109c5170a2a00e439741fb817e03245c7818d17c907865c78bfd0333084413f8f36815302a40bb8be4815302a406e8149035a063e2808c308153078435780ff006617f42ff85170a2a02a45fe8045042607ec60181fd031e2f94097839d18460c1c1368b8f00920e5c2b28039010206640174565872e063c2b2439783f6300c0548bfd006601140f086af042607f40c78be5025e0e74611830704da065c5c7430798520c1c1cb86910d3a164c2c282a504821ad45c28ce3171e301c5e6843b21a5063e0c785930b0a1c8e21d816b03022f348428b84831f02a40c785f50bfe03545c28167128a2f320c7c0a917fa07ec60181fd03c21abc1098045072e00cc0c58bcd031e06445dc8b8f024e3fec55146b58a22145c120824320ea2fd20fdc1fb097306045c241fb8e46145c288904f17ea02a45fe81e10d5e306c0fd82412242020c0b48bcc842730a42888517019602fc0628c03171e2e144f5904f13fe306c5fa824103f502a61cb8c2904263cdc05480cb017e300c13f8b8e872f0fcc35a40a981520c2c5dc8127130a00cc34986a917c502a61098f3704d6144428b8a070d521a7c1cb8c0304fe2e3c03e80a9170a1114226904f184e2fd425c8207185d0e5e1828c230a22080c5fa830105d20e5c60d41e18d4a281c0f046b58a22144c7e28a76860f144428985d30ad630ba0f0cbfd0d6a17d42c685110a2e28141838671186245046178201149e07840d88bf50432075c0898674949f308c2fa858d0ce20df42a44a058d4a2812520c4ab0a26145425784b31856268c6134a07861628165f18bb8930b01140218bfd06162ee23fac1df064a1fd2260c5110a260fcc2608f33185d13061f9898507f613046134a038bfe17b443982fb175d28068a08c2f0c6a30ac27f8c3093ff020489049eb8102026a4cac1ff03c126361d28be48de3))))) (q (q (q (ReplayFast.packedGroup 6 0x14c42ce91da8a570ae4295447f8c360d4412185c3007600e401e803f06fe08b429586612102260c2ef82b705721d2c3b087c70dbe3fcc23f833910a60c941d4863902c2057c34942438486005c3d686710f4a1e9c34c87690e160d9c3cb837b0eee43143d4470b8c6a090a34cc01700ca01a41b582b304bd090e00b87a7002e1e4c3d686710f4a019401d803d007e01a415986990ed206fc14f82428d33005c032806905661eb401e8f290d321ea2378c01700ca00e401e80690b5e08cc15982628d33005c3cb849f0f251a4e2a88f9d18c115be01e803f0b4e14ca28ac5b50bad0b5611c8381211d090e6f784a71a3900662da8f26802f090c36c801704861a642b786710de214543bc8019002e1dfa00cc69300ce0194034806b00320b52378c2430ce2005c34c856f0de20c9c0348067066200ec03587d50fba15d42ad81011a811bc624f86928adf19c43498039007a1f043b687b5045e16bc13185150f860a542b787b28d33090c33880170c6a0d9c1b5876f0e161de2121c0170d2600e401e803f10ea1ffc3c6822f222e16bc131886d052a090c3e38ff306ca214c3f1856f86f64312121c6930cb619d443a806700d20b4c34c40178d26090c43a8241002e1f8c24f856f0f8d005e121806700ca00fc034806b00321bc400b84a71d051bc634986b58cb619d200bc87500ce00ec035801709ca20ac26a8d648487090c36c806900ce1ad41698331037e00ec01c803d064e347c0c08c968d6b1ad436cc7fb106a16ac01c803f0de11ad635a86350f6a1b6475787b28db31a4c30d806700ca01a4035837b0032198c3b086df1fda053c75f87ba8d6b181c349861b00ce0194034806b0d6a1ed41b387cd06f60064161866308fe1d8c19287190c723f0c36c46b58e221ad43d99047002216ac120803f071e1eea35ac3670d26019c032806900d6006435a8b250fb91c4612089e70e170b0c23f83250d260dec034806700ca01ac00c86070d26186c33191c50ec61c6431c8fc30aa2427442c42438ce21a4c033806500d201ac427861b04861f0431a835106ce1f5400c82c306f611fc33183250ec21d9c36f8689145e3fb2121c671109e019c03482d3064e0cc41208065007600e401e80690202319c68f8243056a34a2378c42308811b662a8909d0fed1ad601d803f0942128c6ae46af80863e4a351c23910bd1a86339874085bb369c16e8dbe8d27355c34986a110fa27f440246a18d2601a40338d5710ee1f2434cc331064e00ec01f8d43094e3932349c0ab1aae211a2ffc0b3232a46f22b7c3730c6914be3ea86710fc514561b485fe87d302cc2e7838d051e0a242cc81f50e85006628a807907d214bc2b78019071a048c34986991e860b0c1984699803207d41f58f090fdd1a4e318831d063218040fa869187d613422b7c51500f20fa400b8013002a02cc3a98eb902b914be1f4851500f2048c1c6852f01661b2c89581a28a5f0fa4091838d0a2a01e400c803d007e15bc2d389130a5e17c458c919b1e8515be28a807907d215bc269838d0032355c8d68575213a0fac78781df105e20f44198831106a18342a987488adf18c409184cb0c8a180436a43e98a2a01e434986990032355c1f4880509ea1fbc3f58b1f0d420fb21f4c51500f21a4c34c80191aae1a448dc83e90ade1a8c35786b509ea204c2a988168d6b21c42a988648d5f00ec01f86af103e21941ea8d5f094e39e2357c039007e13d44068423088216ac40d46a390aa13d44084691871a145403c80190166107c34846998d321fb2350c57521391a6601c803f1042108c22085ab10551a4e28a8079007a00fc34987ed0b4e14bc2b985a7122600f401f90b5071a0cc443346938a2a01e41c680190d3213d4349803d007e15cc350852f0b4e1faa34cc03d007e355c40285a7122614bc43b85730be20e3474c88670d320f444c746918e8607d434846a1803200f401f87430b1215cc297469383ea46e40598691a37a0a2411782b48d1718c407582c303c919c63098a568c6b03ac16188aa8bff08bc2d68bb48a2b355c28a838d107e155c27585bf809a012c30085f70645155e02680490b32163c1494515809e3a640268049009614542ab838d0512068c8888295034e17fc40a880f02b616fc3e845ff834e13d4412882302b61f4c2dfc35706f61bc22abc04f009a012c31884d10c020e341914515809e013402485cf232a1d7a278c409144513360a982d1205d131e069840b08be30541f544c1806201045bf4415a09203ac83443fb8c8619241b843978ec61c64752430b88e6140a109c4eb153107ee01c85170a2a13020ecc5930b0a11020ccc3af07ad063e345810e81a305dc0b28ba3199a2f1a054c3fb0d25022605490030152449405485110a2a161404485930b7d022604480a90d5e034406480c7031e3014040809b02fa3072068c0a9033244e403880630a221eac06886af011200fc66781d902ca05dc5ce41d9a27e1a8c2fe898b0bea1444289821322ea13348a3811303b22c1458688290aae155438841d9a27e05dc584419983b2422c0cc41e38a22144c2ad8559109106660ec810b03320224175816503c5066604481650112034405486af17ae2f440cc817d04362f2c2e98bc70136008c0fd41e382fa2f2a0ecc4c70151063e0648b9282db31145e08c3a811302a420a8089031e) (q (ReplayFast.packedGroup 6 0x13418c4687a22206940cf80cf00f113c6026821500f10b8e7fb82e2879f13c434383ce8f1f120c240807888e316242c18049009e11c2390c5f9068d1b866cb8da10ba6368a1c2c58b0b06215a009c013002a05721a6c3d5120d0d2607582c506ce0d32160c349115a0e0c1604349858224041c6888911fe0a741c289050c360b041c6888911e61d9c34487610dbe0ddc1ab8f570fed0b064818901058222b41c2890506f60d5c478834911b2135447286e109ea232439085ab11751c868e586e5122222ea370d1cb1caa39dc738864d09f622ec7df832886930b044568385120a127c44e86e111c90b06480890305822224823815b11c90b061608367113a0c9c1a88385120a186c1be88f30ece1a241d3829d11fd0b061c289050c360b24757911d069222241be88f30ece1a24390889d06c20c9c71e83a916063b8c8ba82c11a890b1e16381d6870b0e1447887418cb602aa1c2c741111224043c788ad070a3dec47f82ad0ad61fe447e478f8e8222241bc83910f1d1fe62ac829d1c751fde116837f06711e3e13588ff055a1e3a38bc63701d601cc10c906905f518e60ba8c9485a30b440a9834885f3181c38b87190a3e18e40dc832505f1195e32a86570be240ea3fac61105721c023f8c743071a16643bb81ef23791fbe362885c8fc707d43f147ed86f63c6475990328fd716ec2da89868e1f08c48bf44db825a136c38780648fb71354123418f853e0a5c4a740a58c42188c30d87da801b0c940ef857c80130b0c17c400783fa003434e80a5000e00240c747e38b8e41841f180b3071a0a4c11d82370c6600bc08e86d48fbb0dfc81e4151845216d414f815123e51f6e0a28b0a8fab0e4484f4685841e138a231c68d0c650f9e31785c70d8a3cf41f3812303e61a143bf84d087d318bc2e386c5213a3a640fa8f4d07c60e341f480b3237a118c236822f0add1f360188035053e09123e4c3791f351f1e0d481ab00f11f0e3ac8f251e3d08f62d78647084641543d74017802e08f22cac0170b29114600b84508f83005c4694733802e1cca124c01704910f0e00b83c28c67005c31947bf802e3b42368c0170da11eee00b887a8f6b005c6e347b3802e46023d7c01713551eb600b910e8f53005c76d46c3802e1b0a3d3c0171fbd1e9600b8c0e8f3f005c6674797802e33a23c9c0171d950fe600b83f88f1b005c82d477f802e3eea395c0170e551de600b8e9c8eef005c7a0476f802e3cba3aec0170eb91db600b8ee4805f005c0174079802e01e23b4ce171c2a1134669475f86820dc2218c08d086116f62de8f2513ad1d2600b87f08e5f04ac0874723889e11dc75591228073100c01c42cf8c5e0b3a2bdc0eb0af51ad62fd825e8bc319242f040ad883e02b2231c5cf08c51a8e30386b483330fd40cc438187021a8a2dbc5b50b6d01f605c807c82430b3409042f981d60be217fc0eb05fd0bee07582fa8d930d74364472181d62ea238fc6070e410b7e15c82de8e23181c492470b8c161c7a378c5a121b91bae323911a8db3186c83846b58c364712000c12d00011a660268bfa8017049c07284b300162e92338c3671d5d19a631686c488d7160c2c4846a8c6b3f848868423235a3f547c0840b081a3bb422185050b5e45da17ec0eb05f90f5e00b86331e85029e00b87da80171a7c37980a700160f5a2d1d189013a0964042457380e201bc2b945758632406418e456f802e3a5460745558166173c7cf452f8c3618845994415806600c462f425f828e1052123c4f51649090e2d082270532091a11acd4f02e632aa07fc02700560572035c0691bba0e646e64069874a2bfa033c5af046a025c1314065825a044201fcdc5198e11346e14039826612bc07f870f0e75005e01c87ff0072019c075856f10da00e400b87ad053a00e44298017007e0194034806b10ea15d4159867b0a5d019e00b806500d20acc1218039007e019c2aa87f904be1dfc3bb83310b46086a2aac555002e019403482b3048600e401f8067053a0cc443a85a3864e19ec707425f802e019403482b300721bc412f4555802e00e43d6425f86e2097a121c7c7007300e40088840807b19442d6836c807734240c08c84807300e4338803f00d2019c032806b10aa19a44174039807e005c01c87af0cd21e7a01cc039007e21dc33488348073005c03280690566181c01c829d052e00f43bf86991e521f0c3ee83270dd500e61218671007e01a403585750a5e21c401c85551fb6216201cc03b007214c664f81811a6514be2ad8e3a848702ac01fc03f0ce2090c36c861b0e221d943b087671f4e1b7c344837d0a5e212c35a85310fba1a6431a822d0efe0d442d18fec8d6b14bc36c801700ca01a4159803f048600f4794877f110e1c2c3e1452f8db2005c0328069056600fc3388243007a2b8c35a852f1e521de4443870b0f811ad612186d915c60df430d87110ece1a243b086df0eca3e9c01f8671125a1f0434c86350d6a1de2388c8f304851b6636c803e8e170d9c31a46b586a21b22349c59f06fa170c7b68f1d1e7d14c630d82430fba1f0c23fc35b0a5500fe4368243053a00fa1b2c1671b2d00fe35a88750a620d943c6861b10da090c2e18ae3110e23cc42987c70eca03ac38e803e86cb21d4033806904be11fc3f183650f8e0cc41938e0e8a63005c0328069056500fe01e803f1226) (ReplayFast.packedGroup 6 0x27c8c4808708d915d68db81230b8a15d2517c37d1d4223ca4fac61b06f60ae44fa8ea4944705347b44a1583d20c62503c6310a752816024804f08d1280e0f9802e88c7118c18e4a0183460d040ce493f86f60df449f47dd9d661f724ffc59f21ad1a461f0802e8507152c348427b84f60a0c2cd43f59d2a25bc81843d99ab632c40b38d9e86cb0d9469a439b875e0fd41ec406980d20e6a0b9c1731a6927ee0a2836c8737383c1cd8e2893e3059c370420799c645d40d241fd840e08340fe83011bd527be319831c8493092484e48418412210235ac5f70d6927ae2dc8cc88ea3184c3a849e79ede12224d5c607146526566f48e3883cf079c18f4945810a25124c7c6210fd926366d681311a110dae1b58ce29227304c11f406b80d6244c71440fb8c860da407d498b81f23c4207dc0fb02b926260f3877e909305dc424400782ee05ec62d8c53000e318a4c2c1fd1d3621024a2c9451db924be20f916e922316640db877690af3f3c209843f125d211e4238da5040a36b2189c38d062520ce1be837b12610e7642b8e0b1c8e0e746e4441b9066106a487cb4115aa13d457845159e363c7428a4523a14a148c6714905920a05940bd8c7e920b363c0b78c9091af0a7414f8882855303844c242a785520a9c03c487d90fa243c46b817119f121f648788d71a1921864308d8f02d6345a430c16502ee340a235c41f08d610ea41ec911107a31e40c08cf8907b05bc0b58c5e885720f443e8d12811f10ac047483d82ee20f2163c59f0b420b020eec2c703b9210e0b5890488372ac455440ef81de05720eac41b03aa15aa407c80f10c2210a4acc37306e2096c17e495392a6256468d495382ee254a05fc0bf0196336242fd0850339216647a816b0dc120a642f8858902b20541604235846a374a01ec03d06e1204e4098828930f315463b80071905261689d807892b305f46a749538306374a0b9c173194103ee08980fa921f060c46b816b1b112036487880d02ca341221fc4430b563f3c21f8421079505d60af81751b3525162d7824f0b35249609381311aed244e6de839b1c1d03460688bdc922305dc0b2817b18b9204e0638812921f05dc406c80d1b2124160c0818318f9240e0b38169195509962d782649057360c6ba85d31b01206e415881a91270d841b18892920302f4003481f9ac205ac6d043a1903e3ee46de83a11c1d23fe01389a291fb328465a85d3196523de2fc80fc91eb34d46b385d31ac1236669a84a71c5522ee46c88bb1a2523c612a8f5291cb0a748c348d982ee059468048d782ee05f40b28cfe91a7400c43a48658886009c2128fee905f375c432882e874705f41d148c982e2061463c48b386ae0d8c459403b807605ec0bb8c6490eb16142c9843a858f0b1c17d42f790ea3742163c2c705ed22ee0b58d8c915b425c236479f8f3e2fba44ec077113922ae038806d09c9227603984e49113104c1da91a4874705ec0b28c7c825f04bc1d283a31a6d21f60c08c8c907b05ec637439f907a0e7a43dc097013245ba43bc0fb0682235a439c87302fa05dc6a648759b5e174c6e748739ba2060c68c48718b123fe23d1c5830f4521b6438886d0306061462f487182fa05dc0bd8c6890db32240c08d0c90cf0e2c0d148338ab615645524129825220ca432c3a5073a390a42fc17702f631ca42ec2c305f9216664981811a31215e42b8399074a376a42bce25073636e2425c607219227ea411c29f10451ae62c486b88aeb355c1c8857485b327c42ad89ee85af0b646838d0b05ae3432424c84b1091215650a8fd316b103160198037006231b2061c0c5018520ce4198cef0256342a429c55b1211031606380c48187031406580c31919213e0198035006231822bac62b0ae920e60218838907b20f471f83a31c0d0e7e6da8dc5073e373a1f6c469084e0fb2415c0c7105520fe41f8d129037206c415484b874a0e7469c412f9a560e846944129825e04a2424cd2d073634a2423c2030412369a40dc0cb10352106102820d1be120fe68485d31a3120f61d083a51c2d20e60228041197d20d6021883485bb0134108807885b30b7416c82db1b5120d60208cbc826704c40998e50906704c409781271ad520c60268078836306c44ca421d842e087417b40c5818a03040648c9a818b32140628db4905320a466280b9190902ee05d8831018a02fc62a4831991a02e466540bb8182032405d8c58905f381c1cd8e20825304d40948cf2819b01240668078905741ac8328cd49053030405d8c56904b0a7c14e888490470a744464821825633da40fc2951f720e8c822481b817a332a40bc04f081201e240ac55b0aa62422409c0bd01863152054c29f053a1daa023c047015120463b68f428ddb11346f190bf033107fe02380451b5507f60ff86ed041607f46ff46ed83fe37dc1008e0c83ff07fc10682091bf109b610686ec805b3a648dc8fd5005a478a003c26d000d002e1fb844b0015203e421844f089633921b2c365194120360b58d1a8bc316542f0480581d6144c317908c89b70da434d40a78a0e140c0a480dd014d005e0248016856b085c12882b4802303a4201801109b5074621b80d90822050c8b2918913e601e401381d12265115622a85d30f8512de09c83a9025204dc25b47ff8d1a05723fdc7fb18e205ac63f47fb82de060468147f98096))) (q (q (ReplayFast.packedGroup 6 0x190c10d843d029e13b42778f710bde17dc2c4858f044231044038a7d045a13d4545422d920a430c3fd42218c3611fc4db40ad8b6e02b41c7822112f616ac2db897712c6255c27a84d51e3e2c943b189710e32184c43c87e7093a0d442a88181065214a40a88884844308845a08755125a03ac4f1422186ae0dfc11690810cc21af41108a6311710e3e056894915360d5c1bf822d0b6e0a7484083ab08d62a5a056c38f015a461453c864b0ea902b61c78955157e02b46208379118602ac35f8cb91f9e156c556438f8b6e125c2d591851fc2443421183510c0217dc24c814f02b200341bd85a70c361f143f687650ec61d843b38f971f4e1c6436f86890d920ce411286eb0ba216fc620838f11061dac1de87e7219615443d982c08b7f24843ca84d90e6609de19282768b4f25744b484e71e3e31043b08c0d111900360a7837f0fee29dc37185e31e023c0c00687c88afb0c942be449786ae125c1bd85a7188225443e287650ec21d9c7d386df0d121b2444045a786f6139c3e287630ece1b4c34482e11239139e49587f512d1125e1bf822d053a42041d5816511723b2453f84f5151912364dc87f5151911ae0b288b8887b24fc30d8a77129d0ca61bd87c50ec61d9c369868912460b861bd861b0572182c19382e10fd908861bf890f0442199462087610dbe1b2447542758d9222da110c37f121e19943b086df19c2277a056c92d1375029e05386bb0442029c36380ad0d96286a056c22114ea250c50d8a6d04421b1c05380ad02aa0df43f2829d0d26297c52585a708fa3f843d783290c0219ec7548f8710d209d42468ce2815b11f420f87e50a26171c0568f8707ba10f45254221814e1aec1104315995605bc6cd41619ba632ac0b08d9a846b272c31c82348443029c11084970d8d088605386c7062a11f454c80a70d8e0c5423e842908d614042738f91078208848be80d9196206046ad446b814e1b1c18a847d0cea0f0428380d912250c5636385ff035206ac18a80a70cea1cf42df8a990b4e140c693915708d51cf60d485c70c5e372c28145ff8bfe1b1a33dd0ad08863aa47c3446b8a4611aa21ed10d047a45d421e43158d8e029c18a86750a05198e42a9092862b0c5433185ff8cea1422233c35714b10c562148a050b8e18bc6e5831508ce04640a680b107c6293c2ff46638782472c0c489a308d117fe3df875c8bcb0b748de40f5871a02cc79581a101ea068a2dfc97916862cb459d869316691606116837911c9158e08c920e8a9f186c3118a3a8a7318742d98559067614e40ef83d10bfd03d607f80f50fe1125e5348249871a3adc3008499092e16fc12487f08a1f0dfc4f840a7814e42c426bc65b0cf512360ef870e844345ac28340a784422c6c11080a715e62c4c51e8357147a2c342878fab105a2b2c1bd8f1b0eca1d843b386df09ae3e9c22486890d9225ac46f8a8f0e663f848ef848d0bca274a26bc577151e158c8864221814e08845b98ae916f23f345bd42b79cbe39742578d78855707342934221814e088410d8ae116d60f5427a8f1f0ec61c3415f4221814e08845168155153e29c2110c0a704422b5c59a87c30ab22cfa110c6c7014e088427a82ab07aa19d474487c30c6a156455e42ab844213d44318675189a0d5c1bd8e691cee0dcc1c685d1047a2aca110cae515ba15641bd8a270f89029e053822115e509de0f9857c84432c6c5898acb0b8228f44168647162e0dec24f87c513a61d943b08767058620147d38f010dbe1a2424b86c92372237c4b58ae31e062c1454781df0e1e1eba053c6c704422d0c43f86750c5e2b047f087af0c6a443430081f30a9a15f48aa80a684431b1c33a8221145a13d45368a710e621d8c38c86230c7e312c26b848f0fce182426a85510ab61d147488a5f056e227445582770a520aac4478e3889af0dc44d483611cd1088633a862306ae0dec11086fd0cc61d943b187610ece3e9c38c86df0d122cfc59d86c911da135c3f385510ab6284226bc37109ae1cf2110c37b06ae19d411084f51e3e39dc734876306e20dcc38c854f084628248b589c705e240c44ca454f957a1f9c2a8852914a908861108ae083e317240f8854e8443188c1bd8f1b0eca3e9c3b386890ec21b7c3648357103a23443fa89c5150208843d7444986f61c74780822d053a245c2c08449230d1cf637e89e112f20d6c39e473f831211b2216c42f085a155c01747379cce35fc2578e688d7f1cdc39f86df0d7e1a243644701857218441bd87009543123c2f247e38fc61fc254fc5590f8522e61bf88b90fed2a4e16183228fbb1334083463982fe18e22f2c6110bc9057e6a78dd302be366a39ec37f0fba1cf20f5c1eb217927c64f889d694ef260c4f8ceb30fed05ce0b98dbc88c73cac231492f89663982420c1811939080e42081fd1be6080c70648ff91ea27c447e446b88d623fc4974a6f8c8e16242c7842322c129ae6b58d69073235b2207c7f913dd092e207824b09e107f610581fc876710441d941e78bee18040f347a18f4236dc6ec83a51c45299e776913681df020c0774a5b991205bc6c442ed85da12842518d4694af43ec2f59178907f060c0be883e81b303648424a5380e22a4a528c0eb2119293e31990fe94830b2c18f45e585720d4c2f24a339392127c578477982b61de2139c60b05720dec13945c599c6) (ReplayFast.packedGroup 6 0x9ce455850a848f3adc3ab85ef007903d61f480f483930724725423d8166162c2c48313071a0fd42f2422d847e44541a741f386f61f143b287610ece3e9c36f868904e907c631281f0839b073430f81f113c62cdc49683e912f507c64d8835b04e507365a089df1666188c23f83e912ed02b605386c70faa02b405386c703e202b40e68a39145213d43ef8a470436472c39980250c663c7c3b1870d0e3222d415f84d9021a0f5419281550c5e43fa0e6c0ad014e1b1c0e681f1949a02ac53c8a1c839b02b436380a70a9e07cc2d581f10fa628ec51887af230a0094014822d03960db445381cd0f66168414f85510a2a0df42938934845b108c88691cb0fa61ebc51a880315c62c1c49a8527071a096c361836c83e308b42d584f51e3e1d8c386871903e229247e684d5116a1f9c0aa8247021a15445218f150c2621e424e8351020205dc4ce8b1d05ce1b5449b41f19e3e1d8c38c87650e3a1ca427a85ab0b6a29e48c28fe1221a18d432585f7093205640f8823d13d2055426a87e7093a15440bb852d0a9a379402681b3078508f68c28a790fc21ebc0e5836d116207342d0829f0ea107c67f085f70c02108c88691cb0e3216ac40181f114ba1f5c4f484d90f5e09dc0aa41f1a21a461458387190b3e28dc0aa81f10ab61f9a0f8cfe10bee18d43f087af03e225043de829d122e335c2268e2c845b153c2da8a1f0fa228ac51087af09aa29e48c28025005208b451281cb06da22940e687b30b420a7c2a8875121be1f9a0e5cfe10c0229e48c2864b0f5e145c2d5823d03961c3c78a854123fd08b6571859f0ab6212c2ea893283e702b45058a0d09ea3c7c3b1870d0e321f3c5078a191f9a136445a873302aa0c94086862f03e62902110c0190c7a154408d40ad814e1b1c3ea80a70d8e088411680ad01d61d5454d40ad845a0a4457780ad044208b41488ad309ea188c3218f1f04361d8c26a870d1e160f541c78b30852308b411080ad18820a4423586431e3e1d943b087671f4e1b7c344837b0d9223ac7e6843c85232b0c311835c845b0884056822d188203ac05587551f9e19442c1858b10120e342878732845b088462080ad0c8608b410d861b06f60a442e08f190ec61d8438686df05563fb40a784ed09de126414542ab91b613d415f838f06990a461bd8819119a1ccc1c7802915b60a2c79f84ef0ec2053c606422d8442310405686430b6a0a441ab837b045a08a42d0829f02a21afc83e90810bb20eac048844708e6069c687830f120908b61bd8c410c8608b446e87750c121f1439987650a4e0e3c7cb81b9039a0b1c16088150a3d08b61bd83570c86310414884f513ae1d8c3b0870d0e321b7c15585ab1fc2443421185f70bfa053c19c82250b36172411688b509b20434192853a845b31041168909102a1f0a155c8c11f9a0e3c45e429186f60a4456488c5071e168414f86bf0c7a2b12148c37b0c463c6c3b287630ec21d9c7d387190dbe1a2436488cf0fce15641c788ca84430aac1108af520ba02ac247864113c62d0415c83270c3e0cf436786950a1a3f3c5974221855628cc11082ab13ba0aac167862306f60a444eb42cf893e2b52155c221015a0aac0558a7915750aae15589cf093e086a155d1cb059e0aac27a8f1f04361d8c38682bf23720f544fb42cf9382127c216422184420b3c57a833793c60ae45a083270dae0cf2167c221059e02ac53c8a90859f02ac53c89bb0c820ae416784d50c3e123c4d580ab14f23f3c55642cf815629e455f4221815a08841678a3309ea0ca47e684d50e62091c3b086df066e0db443c82c106b20b8a19bc49f06fd0ca615589de85c7277c3ed89d885c323ac595850d037e0b8a167c0ad04422b0c311832906b90a465508760844316d4110829106da0d5c8c2848d06f61f143b287630ec21d9c7d386d30dbe1a2436482e111290a468e585b50b4e186c167918514123f8488683510c0217dc0a7815906f61fb43e287630ec21c3438c86df066e177c20787b9139a1ccc14881ef0af9103e27a88b509b20e340868325081d0b3e2da835706f61f143b187670da61a2417089af0b6a0d5c1bd87c50ec61b4c3b3868905c21d9439489e9059e26d22d3c5b5091a28248868635029e169c4e8898f1615169e1bd862309ea1fb44fc83d5071a39ba246c35706f61232110c42d0442186c1bd8f1b0eca1d843b3849f1f4e1b7c34486c9112d08861ab842d0b4e186c2da8a09221a053c1bd87ed1e36088416c87630e321f9c4de45a7885a186c2da837b1e361d8c3b386d30d120b844d6442d93862b24155c35b0e010a2e2c78599071a0aac145838d0a4e10b2287c28b0a4d125e4f188ef0e162cba235c5b511aa2a141ab837b04520a7c2d081510b561afc20ed07d0bb2024420e8a72887b239c1c7ce9923720ee4402435d8b6a231c1ae822919ba0dec84086bd1e323acc364437f859e276a194cad5137e182c1bd8327059e1b642ac8ad085570e34155842c845b1e2c155873284431edc39981cb0a4d02b6056822112ea088411680ab153627f44f181010c2233ec007422d844202b4569837f0436186c4c1847f0ece1a2457789dd06ae143c62081651eca23a2110c0ad0442461453c910d06a2053c10d80ab0c3624fc53b895b12ce3c7c3fa876112521b7c6208fed1115088611080ad129d08860568abb06ae)) (q (ReplayFast.packedGroup 6 0x9d40a9806b034e06a40c381cb014a0aaa035c275055a19241108f4b013e0e0c0358ee3047d09d6156864904423d2c04f83830492158c08583d906ca0df41504173870607c412382c9070619240f88221023209d40b981ab0352061c08182bb0bd60ab428e82970ca10aee191831d158e1db214bc5830b1216941e788d883970b24317911f1f1e41dc0e54173823207c4324822104ea32ec08c81f10c920884156851d1e96027c0b94275855a14747a5809f0706158c085836484af0a5c46d422184ae09d20f8c11906d22a7415d84db031609cc11a4119a366046413a83831e96027c0f88f0d1e9216442cc8221121a21b2110c5010e7d07c61c191b30c9a07c478985e10aae08820f8c3512366046413a8f4b013e0e0c12480ab014a07c41a282bf033e3b5441e41f1814a19341a882751e96027c3dd82491e4207c415fc1a70557063c4a441f1855a07c4148c291054320944ba4291852e0a7447441f18c9200ec76a91151402116c2824119a36619242e382570b8a0e0c7a5862f0d8a07c47a482d10232072c771910710d907c62e3862f0d8a0e0c32482570b8a144c124864b0c9a3af41488599068a158c83481f1107a41dc280911f031b063423642918b8e144c3248f210b36054c1dd428d9b3a05bc656418f91e61d9c344837d145e0eac0c7829d04360c9c44f4277907a0d0463542758b5611f46ac8d211d52338c43442578b8e16ac23e8f471dd2338c85b424982b60f020acc1cd0d7605620e6c159014e064c1c18fe522b23cd433a81cd048f08e478985cf0d3208820e6cfe5111e07341be8978847b0df44c18eff1f31088615684cd0aaa07a40f7828d0eee3d3a0c9c159014e08841c191590cea0e0c41d823d0702064a11ec9e1167e0c9c59d897906fa0a7472491a91c51088679a80a683270e0c164872d02a61eec78985cf1d5e1fc41ba842704ae3baa08cc1531e960b241c1862f0396447c18d85450232064c0f6878f08d107ce65581811a9d07c63178f4b0df640940e583dd03da054c08e8686839718bc37d902507c6280a0acc6c7148a19d4053833f15ae2bcc0ac82c5039613341c3902f1fca055c4768a99168620ec59d8f1f0eca1c7400c85510f662cb42ad8b3e83970cfc5a186fd039625e20e6cfe5055a38a20e5c37d070639da0acc33f15e62b5c0ac838713c22d0c31182c916763c7c3b287630e521c6459f860b23ba27a459a4159867e2d0c57986230dfa25e433387630e3205644f041c99e3e197c578418f86fa3d920acc5dd167d03d62e4828e814f02b435d800d815a1b1c05380f5001a072c07b8a0f01ee10a475b8fcf127207c4612847102b20ab4451818f11b105662e784291d6e472c12387330c0217dc0e4874281eb1b1c05380ad001a072c07a8a3f114e28ec1508887133607cc50640f58d8e02ac05386c7015a00340e5824901d6056407a8eb70c0217dc15541598d8e029c056800d049207cc507824903e6072c50b83c102b23adc24c91cb03e620cc3e78a191146063c8628291142503d65248a471152168414f80f50eca1c7411040f58b6a02cc3118f1906ee07341f4823d01e909260e5889304923adc13b83c08397072c51f854f147609d4150c9350d96283213aca3906fa0a7447987670d1209d4620899a84eb0d8449e41cb839627b41238249933a29240808611064e123c26a84d90e9a1c1c25483bd1ab2283a0e5c1cb0d96092450741cb815631040e58a47043626941e084f309aa0c9c0808cbb1a7e358c44e8f048397153c13a847d1ab228141de82a106fa24dc4a081cb09aa1c4449d42a19e361d8c3b387090d120a844d3899d12362b8c0e589a08543123c1b081010c2212a426984d50a0a25040d38b1484eb28644cb893109aa20cc1cb8982801b02b435d800c847b3d3c1f687f300ee036a0e6c481090603d411e8b46801b1b1c053800d015903de4fe836d0d35003600680f7167a03dc0068aef06ae0dec3fa89dd03e62a5207bc00d1d6e17bc07b8755157503de75b83570782053c214821b0c36296407b81cd04ee091a0e6ceb704360f040a783570c3629642fb860103e60aac4a740f7988225bc24f8928801b07340f9800d01ee2a6a0f9c0eb0b56107c23e8d591a4e43e41b58a6710d103de07b81cd001a07cc54b40f798820732006ceb70782310430085f7054209d4155814f001a25b407b88e0801b251c2da8357001909d61e082a102b2053c75b85f70c0210a41558c41055a12648e582750a3a02ac7e781f1079a236213acc410c46119c13a42aba39610a42e78b1f0e86013c0e48732854331048e585ab08fa356469391850dca0f141b5913684eb09d43cc82918b4a25f213ac37b12a21f1426a87650ec21d9c1508fa70dbe1a2436482c083e317f48be86b50a0d07360e681f114662bd20f8c4291d6e0f0412386010bee0d5c13b896f015616d40068969093e24820e6c275066e123c311832909aa073436585ab1ab20ef41ab837b093e1c443e2892313b21d8c45c861302d612720e6c1f1039909d675b85ef04ea00f43ab42759d6e0d5c1e0827704ea02aa13bccbb06da461443c90d3184a21b427f82ec84eb16d41e08eb70bee18040068623029e10a44b7827509aa09dc23e8d59140a0ef40e58711052109de2da827685231fb449342778fda247213ac37b09cd08d665d90850469) (ReplayFast.packedGroup 6 0x106021839f025e10143414035810600043188145008100ce0658643000214148248131006621f4325864d006a3c148ae81230326048410c819d0a4607ec4449088806b0004282904910c221f432184df09ba048c0ce804919c6020485280cd0482044c127825b0c62064c09084452012119401a898909a100ce09880cb0002141426e8083031e00cc5818f05028a3b74842821901fe068e87d9097209900ce0008505209221e40ca8197106a206c01990fb0bd617c458c87ab1f1a0c0416b909710f626c202dcd59123210ec210828280671414824812910f2434c8ba81db21f2294c0198203163221cc3d58ddf00b61c141cf847b107e0bda0c7c1310106032c32180010c960d042a180ff06da007424a818e8263000415880011e56032c28284df09ba020c09881a3160605143b680ff07ad068e12281a314ae338a098c0010a0a137c26e909102622c0c4084131a1223c4400040cb80e219d201ac8bb0c1e032c0f882090066088c0ff856b0a320f0c0d780351a0e34440e18703206d00d60b58131006a362a110c17d02ee33d201ac3f7239100ce01980351a0d07be091863108c5077679581230c62091a0edc1dd03b601bc0128edc808b01140f78e8b080239ea0e0c24b0a8a15ca022c4030441001623b91c90dfe011402180050d6235bc67881c11ae109d68c888ac84e71dfc3c988f7005d091e34681c8833718c40cd42458246000211cc083039108d60a28000845729f453d90c514fd08861fe84051d0107be1ff84071cf907a610587b083931adc3c6811f02b906fe0a283708377048c0c9819e8337048c82b8f108327048c1c685cc82b3044c0ac418f82261f02011c361004505ce32c886d0be2045e041834702b9042608581092092045a081c357112501c600086bb0722048c1c9862900e2267c08184ff0352059e2658601057501c61c886270d76048c314807100de19147828574820733041f885748003040c858800082b308cc2d687a310e2166a09cce65096235f2083c66b014d040e00086c70ce6056207acd431b32059c653403f9b36240c6a740018002064a011c35713510006363800d000200fc8d98ec70cae062c01140df80ba0c1a06dc61b064e0ae41bd865d214d02d664781811a2901ae25684b31af5010607f87f902ba04744f7403f82b20004053835100d646cc05a8fcf0cde036c06f803f1ede181402080f505c6272207ac041053e170407a8af115da186c38d40f5853e16842e0863f0c4613d478f87650ec63e5c7d3871d0da61c3438c87cd0032176423a85dd020206ec2478b2b106e0b840df85211f66157c15e82e5048a0efc115867d027242e201fc0db01be2a1431189b1007e2a5a06fcacf15aa26fc56181bf0c1a0c9c08084d921d20b9206dc89911d6231c46a86110c36135419384f51ffa072205ac0a702b200047e7866f23662d0424b8b3c8083086c4ee8aef0c3600fe26a89611d49000636380a702b246cc0008f49004606ac0d4818703160b2478682bb0b162d6a011ccbb10da41cc8ba88ab0a0900060ac86c7014e01ac8d983510c96193419f81cb0002069c0d581a909fe008c1a0834322ee06240c38103016a0aec30c818f01b6010401f890f049218bc1448e9b061a47fc2b58e09064e0b6429840db855a0a6c01f40b5a3660cfc0d581a90a02008c1a08343068a45dc0c481870206069c326864b06a20a5415d862f0c32063c150828f051242b40268e9b03d20c348ff87c707e6036c05a839922e5036e2b5890f04920a7c151881501b60c9c4d840db9c9e32943918cda816b34fc0c08ca28083036c7b58a14807f21046984023834e0cfc1a891b3004600fc020890f0c36063c823829a80831fec11a8d9502de3272011d1b3004600fe7a59148804706a40d591b300461fec12490471049008e76a81070046133405a8383034900060e580a702b201ac19f91b3033608e41c38001208e00fc671919720e645d407a881b00da2c0c2b9810302e620bc424898d008100fe05381590d8e01ac8d9833f0396066c0009047197600ec7b58119007e086c19389dc807f0e1c7b587f9023200fc06f856f15060ad4414909d121e3c5419382d8807f469c2824001814e01ac0ac91b3067e072c0cd8387099a08e42ca864d0c960a5482381570442338c869907322ea0a3c144881b048e01740368b0312323a6c0818849108e09cc0f7802f076a22ac75e87a1062e29ac00086dd073200fa139cdd50732370a110c0a702b201ac8d9833f0396066c8238cbb052a09dc1cc8119158e0b547db882904422a0c124cad309ea2bba110c29f1506243c2ac88e68337056432680a7055a0a440cd83410442338c869907322ea091c0368b03020605cc4178849198a36c46d9837d089a2574193891e84430ab465d803a83370a4415680a70442183c6718ed50706066a123cfd50876109477780711db908d61568e950fb90886110817b02ca31ea110cd8502de32120f8c1f102ee059467e41f19b0e05ac68541cb81561b1a020c985198a34246dd8041006610148e4844f073905ce6d681771a51046657d817702f6319a035c159014e01ac052c383230501ae3638159014e192408c81f1044201ac1c182c91e1a3d242c586530bd609cc11a81a9030e0aea035c6c7014e05640f88119070605cc123864904423d2c1c183510492)))) (q (q (ReplayFast.packedGroup 6 0x6140c18c7480db00145a680a0800f00041e981ab035200145a6811900da12e4050818b0312055c0a99177113644741a3808b018617c42fc866d000e1342050c11702e2060c682406d8992013c3bc811900da062c39080a0823308cc7f1402380760014011811903e600145808314823300ec00081190316226c8d6898b0a850466002803b169a008c08bcd9b02d6353a080c5f9017501b6264804f00d903ee04b9049210d00ee002803b074103c60ba81691b2103860b18d0481a702f4673407b80f638ca042cd3502ee36f2017c25d010a003c1db802e812f17bc2fd85f70bfa03c203dce2f19b238ac3768d9680db43440364071800218c408440418a8a2452003c097000e0102036c4cb00ee18041fc403589221324265862d0e9d00ce11880ca800b00cc0008005006a13fc2e54035800a00041e980711df232ec03680d306e2192c1b68edf0b26163c8e58eb9235a038426e84df208203ec03d8251032e3fc410f803481f7001400083d300e23be465d806d01a60dc43258edf085e164c8e584910c8e03ec02487c081f701b4002800107a601c477c8cbb01a60db476f8eb906e246b407084fb2396410426f84dd0c96164c2c785990b1200d40ea8669055100d601a8f0881c300142e5800081a73b7c2c48ef910da13fc0c389650ce901b600280011df23b7c2c985990b1246b4248807113e61384537873300de01b4198867501a630042d48659060206d42f58f8c81a701c40008005235a19d476f859313e6472c248842f0c8e192c3e040358922191c25f84c51f2a00d41888282801f093c12e859a800b00145a6800e819b208c10d40cb805e1dfc53240c3940a1a4423440bb8992013c3c640b587c202c4232823104e5003e00780328143062c0c3808b0995003e0078005035606a427f800100e219d40918631028a1d1c2f7860121f243ec15d80a10206062c04dc84319fe05bc63440778bd617bc265404188861dbc43d400f808200140d581a909fe140400080710cea192c32682450992013c31881450e8e04841b6860109260aec1c6807707b61f1c04d804f016a441c3b682191222469421d800e816b0c7c1f78f390f55026e00284ff0002132402783db0f8e06ac31881a90e8e180415d819109260c940f3827322e226c41938a9680ef00140d58245000218c40d484ff0e8e180415d838d0926051426480710cea192c28080770136441c563876d066208641f591a50a962464007c94913620404308800f141d026e31884ff0e8e1804264831f011a3bec1f74077800a06ac12280010c6206a427f87470c020aec1c6837709920f4403886750c9a192c192831f03be0234322807703ee3bec0d9853301561fac049852f16522cc4599871b12e60a7459840938fd63cfc310853c811b013c1ef81ed0f8d01060028187000213fc0c581ab035218c40b34007809e44bc20483b1102e3bec1e583c30ad2024a002c033000e001400084fb011a010443e8ed5021244f40cf819d099217cc3168ce3214a116426382872155023600284fb0002001c038808d1daa042489e819f033a13242f9862d01a6102c22f86750cfe116426384890c9a11041438944811b00140008007107a0234852847d037502361d68000807706fc000400780e219e465d8007000a13ec000886d046a150c00e809a800f32ec1fd800509f6000405d875f032a192c326913d0992001c22e863110ed001e000800509f602ec1a081950992013c04d836d081603fc89e875f0c9a192c0cb837707f60d4425583eb0c5a07243f484cb011a16c429f85470c0220a441c831f064a2c0c244877b1006469460882510f5200ec4098125000e105406181e90169030e1d480ab0dd2186c86340bb800a13ec000823503b9026e07f80d90a8608e423e84850c5a047c4c84093838e45a2045c601092a045a020c3a31192296a002c005006701c433c400580e20004282904909ba137c019886d107a2a0c2158041052a3da408c86750c9627ec120836904a203fc35b884f00f60ddc0ca8197025202ec31880cd003621941e38ff1043e20a4202820d0116024c3d3827d0009024e11580aa811710ac227808b02ee05ec629408b998632dc16d89b080f73da40f780008083000428280331ebe412441e886d09be137406586430c9619340208197068203841b6801300c201ec18487970b221fa203dc83d10da0d040cb80e1002601841b6824101fe065432680c3007610ac000811902520e9431880cd00f6022c432826305520f1c10788291bc2024c4c3404180021414824803310da032c41e81230c62051434680cc806b12fc25e4033800214148248071006600d443e88f104aa026c33a82ad07f6234c2d58ce3084a09ec0d040358a0a137426f80d705ba465c5839085049a0964129867521f621e42f585ef0be221ac10f81b7006a05cc3b7819510f61eac58c403589ba00ac08f8fbf00b500ce00085052092032c321803510fa192c01981f122ba3c1409186310562064c0908219033a0c0c0fd85231112180a019c0330a0a412401a83a50c1d00d606580010a0a1374041803516063c14318814522ea421410c80ff019a068a01ac0830066032c0008505209212ac01a8195032e04a440d8631028a150c07f80f9092a3e3426881c1019a21e411088731f7e0c040fe8d230081033632580fb06d9) (q (ReplayFast.packedGroup 6 0x18742d988f880e70d4c06d40718b8608f201fc4fb007d01be0918a0680db0d4c4fa406782560caa01ec5b90079016e1aa8150808f10cc1d9403f882e279a01ec3791e0500d6363803d006a02241de88750a0213f402d403d806a14442c285130bda011c0898b47208615ac0398035170e06040b78bb110a22f5a01ac03d007600f402f8063006a13a401f403d806a1444289803d00e900d62fa85fd00ce00d433687ca806b00d4027804d011217d42c6806d00de078c2508bff0fdd01be038808880cf02241de85930bfa14442c2851300de044c4bf86730ad6152404184fb09d61e7c03384a1007e310c03b8f6303b2121c773824904fe0a7c74a80d0810701cc03ac5130a2215ac3cf407381120ef443a807680df01d403984fb00dd01de289851108362a9c4c08aae80eb02241de8875008d01be03788a080e7022428885130ad601bc038c4a1188901be28885130cc5016e02d808880db159401a804f009614442898827109a216c4c0816c80cf144428982c11302214c483405b8942312201fc03f0111011e2c985fd042500fe2509142807b454c09f403b803a017c082403580c601841af403385863bd418c862f09c60bf2017cbb302ee2fca011c15f01e2038468d400f80de01cc8a2400780460582002c631063d0006003800f02920c940028001005e41dc5638b031ed20cc409181450ae21db40308219225200cc01a803d06da17c430280770c9e1e5c35c8f4309a612e42c8822f1dbe0ddc0c5900111fe086c59e87eb008900d60028007225200bc0454033800200140039129028a00bc1b8808a805f0004002800f000e0fc40a490771ed2048c01a897f0662086478a864322520354563876d00c200cc0908571028a18c419280a1007a0db42f785f10c0a01dc3278b19049e3d0c26984b90f5606dc1bb805b005e16c442c821b008a2aea01ac001000e003c0a48f6901aa2b1c3b6833100c208640199129000a05141b880a08067051406a818b010642148ba803500560f5a007c005006608b400080070066001401d890b1606048c01f814d09ba1db47b785f11e860e341bb869b12fe142421a8643028a03dc00785b10c0a46b42b891291446134c1928085008e019c14e897a80cf001c192803309a60004002803b121605142b88b03024600fc8d68f6f0c0a1a6c4bf8509086a190c07b800f0b62053426e876d0be23d0c1bb8047144644a4042838d008a0a744bb404784362cf4022c61b21b618ea01fd0a510bd00ee0028001028a0dc40388952806700043188123099601dc0028145012e00cc01e886c806b46b4033815c806700040198083024618c40a285cb006900ce0198001024618c40dd8121033a132426581fb0092338c85285fb0b5e02d201ac6b7017500ce0008ed5012e421a00ac201008d001e00380050002051400a803303163c442f880fa80671b1c00a81ab0352000431881230212001400381450c8600d4222803b01ea01d401f84dd097228144008fcf12fe028442b87c706da00f432780c503f217c40198b191f1a064429282dd11fe024a01fc001000a001c36386310246042400a8035007604840a284cf00ee066c265804f07b600fc0c887c706da023c0f380ca8077111431881230c8602c42d681130076137425c8a051f9e028403686510f8e093c12d82550be22c640fc84651f1a1eac29282f51a4601d440f80bf008a4722049c045012501d64928820808b10141fe8e84807702c408985ad088a18c409186430956133c03b84cb009e0f6c05a8f6f20462d1c3008fdd0f8e23c412d8f8d03f20854691803b008a01d406186e111ea20ac07380d28187024c6b08e7f094a3a32049c2f5017e11e201ac6c7002a06ac0d480010c62048c0848005000e15c40a280350186137425c8fcf014210fc01e85f116323c447c683d10a4a0ddc1c681df011a0b7447f8abb01262aba061c005000218c409186c7002a1324265860109263e3404683eb010f102c28140758266208201fd023007d00d6000863102461b1c0848121002a00140038571028a190c01a84dd12fe02841b6803d0be221ac58c8f111f1a0e343c3808d0ba200ba01ac1ab0ae218c4091864300ee13240cd84cb1ede0e3430085fd013a410c7c68087204602342e8800e802b000431881230d8e04240028145006a030c07f8463071a0054749823f028a1adc318854313e6421406c80f900de1e9c0fb8f8c802b00140008631021208fc3638001006a051406186b701fe18c40918005000e190c04180750a8602ec08980f9092a137426f8f8d09a20fac2a381ed002a035c04c8431001e0e82069c6af017e034c71940fb807a1952061c001000a18c4084880c807f040c01f40b1a292410c0138f6f0b56356430986e480eb41cc28440338be217bc2f59111034a2c6407e80b100661192036c06d1a8500d60038005000229e401a850913ca036411f40359daa32ec824810b00ea00d2011c02313663642011c16302f23202003c245000206fc03880c30046000407d8007214644241c3834b223a3eb40ab810081f701c40618001000a022c050889b0106062c8d6815d01fe007431889ee800f0014003808a8187030c00081bf000a254a061c0fb0001008e00081bf004501b60b58d988077350c72884a51c99008e000812300761b1c0028023000e01b4580808b83e6) (ReplayFast.packedGroup 6 0x48c36a401da00a007202ec2910071013e15c837b06a609c416f4011802201da026c0110f8d012e00882a6809300443a4403f802218ca01dc0110da100860088460803f00443d2401d80221dfa00dc0110e55004e03c8011803e004400080eb0092013c00984691016209c00e864300ba006c03080ad06ce46d487c82b3014602743b4815906c61dd200fc01d0c860124027801308d2004402e801b00960184010800101d602b400f8367236a43e403582b3013a0d8c0ac87728043004c0278049101e072c010800101d600743218049009e004c234801100ba006c0258061015a007c1b390f900d646d404e8363056605643c140218092013c00984f5000203ac00e864308d2004402e801b00c202b41b390f9236a0274159815901b201f200fc0110f95007600881cd009a0002008c0bf021600ec27f804f00260124234801d0036007c010880f0c2e00443cd80ed0ea500ee024804b01da0672009c05f00ba004c0d6803b1e55004e0318013016e00fc03184fd0215018e009803b0002460c053401390de211401d805f00ba013c025806100c60004795911109fa140407784c9002607347f280b1055e02a4005403b8d8e039406f805f00ba0184031800101d603bc00980cf0682035424490f9039a02dc01d895281ab006c02e804f009221a404e80d481df0174031815b014e46b42488eb7091103960c580df809e012c07280df09fa1404264810681bf037c07240ed8002007400d8145018a0572072c0490096067206ac03b10d9033e02f805d0092012c030806310ce004a05fc05f009e012c03184e9099102de27d810a807f141c02e80b70ca211c401f404d809a012c3158391152502c61c480b0816f017c03180b68163155c1c280b0816f21ac27240a3853a1e72040ccdd0e6a006203ec04f009201f4716401180ba0184135829d002101f666b844d1c6101ee12b896680d31ffc0cf40538b6a168414f822919ba0d5402d87350839011e104820d0bad00e6156800a8067089c07f401786f603ea008c2b3001701a471c80531aea03b40088e370296002c6cb80e90066336402480cf002e114403c8e331c5e104c2598e2b212a1bdc35681148067004471b80531aea011c01984ab096638bc20690a88067028c00580111c6e00cc20b8413081a01ea019c0531aea002c6cb80111c6e052c0768047006601e425c80b71c66113c833869d0d4e1cec06a40338016014c6ba8d9701d2011c027805d1c5e114c01986a9023e42cc70740338d3e1bcc8918de30332328471981111c55002e086818919b200cc719844f017e004471b80531aea03b409380e5001638bc027840d22c6328483191228067062c714818919b2004471b814b00a635d407680dd082e114441880791c5e37ec14484b304de3c3c3ce401180a635d402384af0022365c0c4818b19b202040a181491a6a1cec01c86a91c661a7c0198ca101e22362019c0ed00fa09ac0198000810300446cb8851010100460298d75008e0044719804703c203ba008c4af002102060c58e29031233640298d75095e134c07680471a6a00e471980dd010201e4418810b1bf60a24137879c823f014c3978d7481db03b40344111808e122a076c047198103565d58d34810334d420b84111c6e12947154053808e04f40d68053030e03541b2405381da42ea023c0471aea048c0238d75010238dc029814105e1014e0238d75030e365c02980ef82d634d2040c0471aea020409d8d34810b1064278408189a6141c0238d75030e047a02cc0a7039a23ec0004053810a011e03480470a06048469a814301de365c0238e331c7205bc65080d5025238bc206845100b2014c25584c280b303547198445089e336404090a519c61ef40c8822f03d63bec7da916e80a703a427b87130e2a1a9c37a811100b2014a094c0e907ee112c25984f70e261c5435386f50222014e0298476824303bc08fc16b1b2d04364288d3481df06244288d351c72011c7198cd9017e002c71780ef1c56214469a84a31c6e104c02383b1021a12ac89b90ae821b214469a8e3919b2011c719844f0e761ab437384f681df0ef442888d8808f13f471b8047094238aa023c0471a6a05ac6cb80f103023282023c0ef008d03c621b889a808f13f471b84a31a6a214471c84fd1c6e043426484af1b2e03a403286ad008e1b9c27784f90cb603c4579406980d236f2077c851231a365c0b78ca0810b04ec6ba4069834e02140b28d9702fa387476b800102f63284034834101de046606280a6822f089c14c89ea820f041c07e41138ab2154c52e410b80963eba084c0710eb6077c081c325001904061b3800081ff168414f80f59f4e1c7407a40f7853e036407b8001018a22da07ec0f10399036614f829d110222dc25580a70ee2036207dc35500b60a7c8e98fec81ef2a3c5458a8d01ee2a4400080a706ce46d44a38ae310f22a2207bd0b1151e19cc543400d80020034161889081eb1bc40dc875081e300041a4800c805b0fa401640e79f061f12035c2b700d604e2070cae1053a257a06dc0c5000103661c387ac806b00d452840d3806a1c5a068c0350b45032e01a86b4818b00d434540c3806a097a05dc03503c902d601a8636816300d41b74097806a1b02001c0350005024e01a9088811f00d48614089806a0c82041c0350b3501de21387e280eb))) (q (q (ReplayFast.packedGroup 6 0x21e40308643003e0ccc1ab8001014e0b0c0628631024602d40698ef103ae0c7c01286b70006027c04d401f8022000407586590b163c3450c401180c2009c00f88790022186c1608033115e00e444588f30ec600f444f843923060b142c1859d05f215440168992807b186c0088027003e00cc01c888b11e61d8c38c8327007a136446d403d828a22ba01cceaf115d00ce00880270f021df400f88790582013c44f80eb21f222fa013c01f10f20044013806106f60b043e287630e321d947cb861b11c5009e030801f0022000407590f9014a228a00fc001188200443268439003e029c06288a8803f000432684391882004400f80a7018a23a200fc01f06f61f143b187190b6a0004620864b06a200443048033064a0ba426c80450d46039c36c802709a60b042a88123203a1322019c741000231041bd87c50eca3c0400f864d0872004400681df007a029c0628884803f0dec3e287670d120004326843906a2190c00cc0a7071a00d4062812300de12541928f6700d1004630d8741003200cc008893f003e0d5401c8f190ec21b7c1ac810912ea046449440398b861fac2e0895b07ce029a00fc0330022186c3a0807700e2077c0818a608023000401980190022029c0628a4680230004321801f0066006400880a7018a2cc2008c22906aa0dec0008033003209042dd8f3f21021d8436f8fed029e00e41c6801100860ac40cf8249023a0a2c2774043834e0ea4192806f014d00461c685cf016647940d28501023a00440c6403986f63cfc3b086df1fda053c1208039071a1d4c671828c8073029c019c0a5000100b6317854b0c2a01b200cc01910f2040400c88790b420a7c2da861b005a1f1428a87650aa2156402a80330452046c03b402d8032184c2d285a1053e09041bb837b06fa01dc01c8043005a0552021c61b0ab218f439c87270e3201d419d87d907a2077c29c8f0f13321f0c4cd403986fa0dec03b83770b420a7c321801f02aa18f439c872700ea0cec1e881df1e1e029a00cc29f0b6a186c00082c300ae00e457186070ab64314021801900c60ddc19283950e7201dc38f87270e3247740dc815510ba12d40ef87248073015c00080eb0b420a7c2da861b00721f1428a87650ec21d9c2ac871d0dbe1a2478b8473002e3e9c2d08a130092055487c80770c5e0d4408b8b0f012242b201cc2410c860ddc1bd8a13014e00d406284950071015e000829f23060ddc02b836301cd015e000918306ee1f143b28fa7053e431433880eb06ce43e4192800903720d8c121894c805b008c01640558b420d4407a4039824601a401c84ff0a0206a40d5832d0992081c40b844280a3135c33a403b8c020b2c07c803a801722cc005404b8c6202ea024c5510226046a002c005065a0cbc00940438ab627fa005c3730015008e011805f1d3208dc11d82cd0f6900fe47a88fd02fe002a01cc12321de000201bc03701d619442c4879106ce27f454a8edf014d00de07586510b3a16243c8835106ce27f46208fcf006e00e40538edf15362a5c2da80f70c36010c509855b0c0e00fc86b404386f6039c01fc32500dd00e64fe8c4101ee00e201bc9fd188203dc01c86a10d8d009e46b807a802301240084023871a00fa00fc2c300f1003e2f985fb0995002e0058e67001e128c6a7400b8016003c4a9400b8d8e06ac73484fd1cc6052c0078d4f094e396c20980130142022c0008189113645dc3c8821d19be012c0e7800b04ea113c070401581d60002007c059015a008c6bf80e900b2020473180dd001e005427e84170152043a00ac0231afe399c39b8064801f003c7338059010212e4731400f801e337c00a84a11cb500560408e63013a05bc655400f804635fc07480590102398c06e814300fe005402a805700a202e405e8cab1c3a007c01b8e5b082210dc8b280132086003c0138529079100de0408e6300b2050c00f8e6b09a61aac36686970d661a9406e80231afe00dc70080431cc2102c009801b042e39041428df50362146c8ce826b00e6159a021c53700f900de02c80811cc603740a180231afe010c61082dd0422102c73083af00fa1a0429a81af03ee0a0413c808901a1005603f80231afe04b4354869f0d4a03a402c80811cc603740a18043180e09ac0428e1d003e39ac60b8df5042e004c208840b1cb6398401b83af00fa005434085351c0206bc0fb4085804635fc096869f00b2020473180dd0286010c5518e01010a39ac203820b182e30242608df51cb607446554081815e02c473480cb09da028c02c8143004635fc61090bb169a030c0158791010224bc57940b186161b1a057c85100b102b64288d9a8147016461090bb01e600d45a6405980b2051c0518dd28103103404089a280b3141c3634023824602b4011819521620162056c18702760282039c24100e5008e09d8022815304946608012814705948458d9a813b10dc852409985de44a2040c62d09c901f65d6846f09620e6a025c04b045e16bc13282610132073c009403f8b9207d474c805f05260f94057803e80f3201484e8e9900be0fa41dc919880ef029c06d893680e70a7c01c406d860a0022035c32d039e002201ac631006900ce1a8803280c716d4040406198820002027c6070c360dec1a982b9064e01cc0368fa50a56197402781370dd21d2c0de83a70fb2031c2b082a480bf) (ReplayFast.packedGroup 5 0x3ac16982f305d6007c2ed8891000e003c0a384dd020a00ac01480e3008246946198bc317f230646288115040a146c35586970389001e061808f0a0d000e001800900020b0c00382ff05f6086419780130032002c0e989531742006c8598021229a037401f400980020b0c00382fb001200dc00c895280132914013812300020b0c00382ff05f6086426480190a0e021c02640078d8e291401386310246007c018800105860064005806b000e002405a832f0b0e165c007802d04ce035c22840078d8e006452280270c62048c00f80010586026400685db0d0a0f9c0468507182606ec003401f8992032c268401380023d2479891b502b6004c00f805c802b2914019400d80620032009ca450045000e00180db0072004c52280148073196c01340238c560e2c0114037806e275401c803b809a13740134039865a000201bca4513a900ce00080c5004d00c60a28026803b03ac0498305003900b62c3859704c1000e0018b3a804f000c0e6402580062562011c0030bd1007e00186768033000c028401780060dca00ac00316a1004e0018b788017002c001c0030d8d00160028012802306ac02680058af60012001c001006e02ac00a80110006000405380c51491000e0808002802b000c325835100c2004410d85b506f6006400b8023019a009c0129081002a007c78d88dd0eca1d8c3b086f90e521c3436f8339066a053c2f383c10dde233c48484f50eb20f542de84b70ba6115c48084ba804b009c00880610046033410d80030032005c3268643044a15fc04b88cf004a108c8d6808311ba172422a8908804f0044030821b0006006400b88ea8047004410d80030032005c03088eb0022086c0018019002e01841a8864b004a008c1bd8741002a46b478d87610dbe0ce40a780fc80471e243c2851906f616d42bb80230dd21cd41d583a70bae176409a8047080a032424d868f2392188479f86db0ec61c3447591ad11ba0f542de84f50fea123c03384ba804715b474f8f1b1e7e188c484802311b90096008821b0006006400b80611181005e1bd83510b6a08a407f90810dc6005a00cc37b000619341a88011043616d400c80250452016c0318cdd00a6420401886bd0ffa2aa41d583a71f6615742af813501822e6a012c061002223ac3c487850032086c163837b00060d442bc864b0b6a005478d85150eca1d843b38551102a3c0438e86df0d1242742ec83ab074e2234064813504da1fdc22482690b0100661bd83330006192c1a880610022086c321829f019a23ac00a8f1b0ece1a2400c836c803f3be401d804a802b1884311890911ba252c01d8ef88007000c00a90f88007)) (q (ReplayFast.packedGroup 2 0x137c008800500d2002c42e801d012a08fa005c6c7148a009c0008009006a12540918031058613740088003002e001c12d823e8013000400186c7148a009c0188017000e048c161800f00120bf401281cf007608fa004c6c7148a009c091800f0002000c0188017000e00dc01740078482048c31884ab0586) (ReplayFast.packedGroup 1 0xc86c7148a009c09180010586002401a84950006132428380870021000e00186c7148a00c400b80270002002401a8495000e048c00a82c309ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25563 : (runProg 6 (evenMask 217) (s25563,get4 s25563 0) p25563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h42 h46 h64 h78 h79 h91 h96 h106 h111 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u45 := (R u46 (R u42 (R u14 Z2355 14) 42) 46)
  have u48 := (R u46 (R u42 (R u14 Z2361 14) 42) 46)
  have u38 := (R u46 (R u42 (R u14 Z2366 14) 42) 46)
  have u62 := (R u46 (R u42 (R u14 Z2367 14) 42) 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25563 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4508 u38 38) u62 62),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z980 4),(R (R Z5413 u62 62) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z6450,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2944 121),(R Z7596 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z5061 u38 38),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1162,(R (R Z5661 u38 38) u62 62),Z1162,Z1162⟩,⟨Z2061,(R Z6778 u64 64),Z2061,Z2061⟩,⟨Z3319,Z7810,Z3319,Z3319⟩⟩,⟨⟨(R u42 (R u14 Z459 14) 42),(R Z5180 u124 124),(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,⟨Z1340,(R Z5801 u48 48),Z1340,Z1340⟩,⟨Z2500,Z7062,Z2500,Z2500⟩,Z3692⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z5295 u48 48) u124 124),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u91 Z1590 91),Z5970,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u53 Z2736 53),(R Z7282 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4590 u45 45),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R Z5534 u45 45),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),(R Z6568 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3010 57),Z7654,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z280 u78 78),Z5087,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u32 Z1200 32),(R (R (R Z5691 u38 38) u48 48) u62 62),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z6828 u64 64),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,Z3390⟩,⟨⟨(R u91 Z535 91),Z5199,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1392 91),(R (R (R Z5819 u45 45) u48 48) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2585,Z7086,Z2585,Z2585⟩,Z3783⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z5334,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u32 Z1618 32),Z6118,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2757 53),(R Z7387 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4226 u48 48)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4662 u48 48) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R (R Z5559 u45 45) u48 48),Z1076,Z1076⟩,⟨(R Z1975 u110 110),Z6666,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7696 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z5135 u38 38) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1254 57),(R (R Z5707 u38 38) u62 62),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2224,(R Z6916 u64 64),Z2224,Z2224⟩,Z3530⟩,⟨⟨(R u68 Z581 68),(R Z5232 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1476,(R (R Z5836 u45 45) u124 124),Z1476,Z1476⟩,⟨Z2646,Z7126,Z2646,Z2646⟩,Z3833⟩,⟨⟨Z885,(R Z5369 u120 120),Z885,Z885⟩,⟨Z1741,Z6226,Z1741,Z1741⟩,⟨(R u53 Z2820 53),Z7435,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4290⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4703 u62 62),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1124,Z5576,Z1124,Z1124⟩,⟨Z2013,Z6734,Z2013,Z2013⟩,⟨(R Z3233 u64 64),(R Z7753 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z384,Z5164,Z384,Z384⟩,⟨Z1311,(R (R Z5748 u62 62) u120 120),Z1311,Z1311⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7008 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3593⟩,⟨⟨(R u14 Z654 14),Z5267,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z5859 u120 120),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2680,(R Z7162 u64 64),Z2680,Z2680⟩,Z3882⟩,⟨⟨(R Z938 u27 27),(R (R Z5395 u45 45) u62 62),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1802,Z6310,Z1802,Z1802⟩,⟨(R u57 Z2920 57),Z7466,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4412 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4512 u38 38),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z5417 u62 62),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z6486,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7638,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z5067,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1176,(R Z5674 u38 38),Z1176,Z1176⟩,⟨(R Z2079 u120 120),Z6783,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3339,(R (R Z7831 u64 64) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5184 u124 124),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1374 91),(R Z5807 u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2504 u110 110) u111 111),Z7070,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3710⟩,⟨⟨(R u79 Z733 79),(R Z5305 u62 62),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1594,Z6030,Z1594,Z1594⟩,⟨(R u117 Z2740 117),Z7297,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4179 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4613 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R Z5538 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1911 117),Z6606,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z3037 121),(R Z7659 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z306 u15 15),(R Z5107 u45 45),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1211,(R (R Z5695 u38 38) u124 124),Z1211,Z1211⟩,⟨(R u42 Z2160 42),Z6839,(R u42 Z2160 42),(R u42 Z2160 42)⟩,Z3427⟩,⟨⟨(R u4 Z551 4),(R Z5204 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1413 32),(R Z5823 u45 45),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2606,Z7107,Z2606,Z2606⟩,Z3789⟩,⟨⟨(R u79 Z791 79),(R Z5338 u62 62),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6142,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u117 Z2786 117),Z7401,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4676,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,(R (R Z5563 u45 45) u124 124),Z1100,Z1100⟩,⟨Z1981,(R Z6686 u64 64),Z1981,Z1981⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7704 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z5142,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5722 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2237 u111 111),Z6937,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3539⟩,⟨⟨(R u68 Z589 68),(R (R Z5250 u38 38) u45 45),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1496,(R (R Z5840 u48 48) u124 124),Z1496,Z1496⟩,⟨Z2660,Z7130,Z2660,Z2660⟩,Z3854⟩,⟨⟨Z895,(R Z5382 u45 45),Z895,Z895⟩,⟨Z1761,Z6250,Z1761,Z1761⟩,⟨(R u117 Z2845 117),(R Z7441 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4310⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4710 u120 120) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1128,Z5580,Z1128,Z1128⟩,⟨(R Z2025 u111 111),Z6738,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z3258 u111 111),(R (R Z7767 u64 64) u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5168 u45 45) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,(R Z5752 u62 62),Z1325,Z1325⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7030 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3614⟩,⟨⟨(R u14 Z658 14),(R Z5282 u124 124),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1535,(R (R Z5863 u120 120) u124 124),Z1535,Z1535⟩,⟨Z2696,Z7190,Z2696,Z2696⟩,Z4122⟩,⟨⟨(R u91 Z948 91),(R (R Z5399 u48 48) u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1813,Z6326,Z1813,Z1813⟩,⟨(R u57 Z2929 57),(R (R Z7487 u64 64) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4530,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R (R Z5525 u38 38) u48 48),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),Z6514,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7643,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨Z228,Z5072,Z228,Z228⟩,⟨Z1180,(R Z5679 u38 38),Z1180,Z1180⟩,⟨(R u121 Z2121 121),(R Z6790 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3353,(R (R Z7847 u64 64) u111 111),Z3353,Z3353⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z5188 u62 62) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1378 91),(R (R Z5811 u120 120) u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7075,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3729⟩,⟨⟨(R u79 Z739 79),(R (R Z5310 u62 62) u124 124),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z6074,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u117 Z2745 117),(R Z7306 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z4188⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4630 u45 45),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5551 u45 45),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1919,(R Z6626 u64 64),Z1919,Z1919⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7675 u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u79 Z322 79),(R Z5112 u124 124),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5699 u38 38) u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2198,(R Z6855 u64 64),Z2198,Z2198⟩,Z3491⟩,⟨⟨(R u4 Z560 4),(R Z5223 u38 38),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5828 u45 45) u120 120),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2610,(R Z7115 u111 111),Z2610,Z2610⟩,Z3806⟩,⟨⟨(R u1 Z814 1),(R (R Z5355 u38 38) u45 45),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z6162,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2806,Z7425,Z2806,Z2806⟩,Z4252⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4683 u124 124),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1113,(R (R Z5568 u48 48) u120 120),Z1113,Z1113⟩,⟨Z1992,(R Z6712 u64 64),Z1992,Z1992⟩,⟨(R Z3205 u110 110),(R Z7726 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u68 Z366 68),(R Z5146 u62 62),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R Z5727 u45 45),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2241 u111 111),(R Z6970 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3564⟩,⟨⟨(R u14 Z607 14),(R (R Z5255 u38 38) u124 124),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1500,(R (R (R Z5848 u48 48) u62 62) u120 120),Z1500,Z1500⟩,⟨Z2666,Z7138,Z2666,Z2666⟩,Z3861⟩,⟨⟨Z903,(R Z5387 u124 124),Z903,Z903⟩,⟨Z1765,Z6270,Z1765,Z1765⟩,⟨(R Z2857 u120 120),Z7451,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z4380⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4718 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,(R (R Z5584 u62 62) u124 124),Z1151,Z1151⟩,⟨(R Z2029 u111 111),(R Z6745 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3263 u111 111),(R Z7788 u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5172 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1330,(R (R Z5793 u45 45) u124 124),Z1330,Z1330⟩,⟨(R Z2346 u110 110),Z7040,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3619⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z5286 u45 45),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5867 u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2716 u124 124),Z7216,(R Z2716 u124 124),(R Z2716 u124 124)⟩,(R Z4144 u38 38)⟩,⟨⟨Z956,(R Z5404 u120 120),Z956,Z956⟩,⟨Z1817,(R Z6346 u64 64),Z1817,Z1817⟩,⟨(R u121 Z2934 121),Z7510,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4485 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4540 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R (R Z5529 u38 38) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),(R Z6532 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2999,Z7647,Z2999,Z2999⟩⟩,⟨⟨Z270,(R Z5080 u45 45),Z270,Z270⟩,⟨Z1186,(R (R (R Z5685 u38 38) u45 45) u62 62),Z1186,Z1186⟩,⟨(R u121 Z2128 121),Z6820,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3373⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z5192 u62 62),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1388 91),(R Z5815 u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2560,Z7080,Z2560,Z2560⟩,Z3757⟩,⟨⟨(R u79 Z748 79),Z5329,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1611 32),(R Z6100 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2751 117),(R Z7352 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4208 u38 38)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4642 u45 45) u62 62),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5555 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R Z6642 u111 111),Z1966,Z1966⟩,⟨(R Z3074 u64 64),(R (R Z7686 u64 64) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z5131 u38 38) u48 48),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5703 u38 38) u62 62) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,Z6892,Z2213,Z2213⟩,Z3503⟩,⟨⟨(R u4 Z566 4),(R Z5228 u48 48),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1471,(R (R (R Z5832 u45 45) u120 120) u124 124),Z1471,Z1471⟩,⟨Z2634,Z7119,Z2634,Z2634⟩,Z3828⟩,⟨⟨Z864,(R (R Z5360 u38 38) u124 124),Z864,Z864⟩,⟨(R u65 Z1700 65),Z6202,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2810 53),(R Z7431 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4280⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4694 u120 120),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1118,Z5572,Z1118,Z1118⟩,⟨Z2004,Z6725,Z2004,Z2004⟩,⟨(R Z3209 u110 110),Z7743,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u68 Z373 68),Z5159,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1300,(R Z5731 u45 45),Z1300,Z1300⟩,⟨(R u42 Z2258 42),(R Z6981 u64 64),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3585⟩,⟨⟨(R u79 Z640 79),(R Z5261 u48 48),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1505,(R Z5855 u62 62),Z1505,Z1505⟩,⟨Z2671,Z7143,Z2671,Z2671⟩,Z3868⟩,⟨⟨Z914,(R Z5391 u45 45),Z914,Z914⟩,⟨Z1789,Z6294,Z1789,Z1789⟩,⟨(R Z2883 u64 64),Z7456,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4402⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4727 u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1156,(R (R Z5656 u38 38) u48 48),Z1156,Z1156⟩,⟨(R Z2055 u48 48),Z6764,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7801,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5176 u48 48) u62 62),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1336,(R Z5797 u48 48),Z1336,Z1336⟩,⟨(R (R (R Z2424 u15 15) u45 45) u48 48),Z7053,(R (R (R Z2424 u15 15) u45 45) u48 48),(R (R (R Z2424 u15 15) u45 45) u48 48)⟩,Z3684⟩,⟨⟨(R u14 Z666 14),(R (R Z5290 u45 45) u62 62),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u32 Z1555 32),(R (R Z5871 u62 62) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u53 Z2726 53),Z7250,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z4166⟩,⟨⟨Z970,(R Z5409 u124 124),Z970,Z970⟩,⟨(R u4 Z1827 4),(R Z6400 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2938 121),Z7576,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4498 u38 38) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4509 u38 38),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),(R Z5414 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),Z6462,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2945 121),Z7633,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z206 65),Z5064,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1164,(R Z5662 u38 38),Z1164,Z1164⟩,⟨Z2065,Z6780,Z2065,Z2065⟩,⟨Z3323,(R (R Z7816 u64 64) u111 111),Z3323,Z3323⟩⟩,⟨⟨(R Z487 u78 78),(R Z5181 u62 62),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1368 91),Z5802,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z7065 u111 111),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3694⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R (R Z5296 u48 48) u62 62),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5986,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u117 Z2737 117),(R Z7292 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4592 u45 45),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,(R Z5535 u48 48),Z1018,Z1018⟩,⟨(R u117 Z1905 117),Z6570,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z3011 57),Z7655,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z281,(R Z5103 u38 38),Z281,Z281⟩,⟨(R u32 Z1202 32),(R (R Z5692 u38 38) u48 48),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z6836 u111 111),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,Z3422⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z5200 u45 45),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1393 91),(R (R (R Z5820 u45 45) u48 48) u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2599,Z7087,Z2599,Z2599⟩,Z3784⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z5335,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u32 Z1620 32),Z6122,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2760 53),(R Z7397 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4228 u48 48)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4664 u48 48) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R Z5560 u45 45),Z1088,Z1088⟩,⟨(R Z1976 u110 110),(R Z6678 u111 111),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7699,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z5137 u38 38),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5717 u45 45),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2230,Z6932,Z2230,Z2230⟩,Z3531⟩,⟨⟨(R u68 Z583 68),(R Z5233 u62 62),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1479,(R (R Z5837 u45 45) u62 62),Z1479,Z1479⟩,⟨Z2648,(R Z7127 u64 64),Z2648,Z2648⟩,Z3835⟩,⟨⟨Z887,(R Z5370 u124 124),Z887,Z887⟩,⟨Z1744,(R Z6232 u64 64),Z1744,Z1744⟩,⟨(R u53 Z2821 53),Z7437,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4704 u62 62),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1125,(R Z5577 u120 120),Z1125,Z1125⟩,⟨Z2016,Z6735,Z2016,Z2016⟩,⟨(R Z3234 u64 64),(R Z7758 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z387,(R (R Z5165 u45 45) u48 48),Z387,Z387⟩,⟨Z1313,(R Z5749 u120 120),Z1313,Z1313⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7015 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3594⟩,⟨⟨(R u14 Z655 14),(R Z5277 u45 45),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R (R Z5860 u62 62) u124 124),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2681,(R Z7164 u111 111),Z2681,Z2681⟩,Z3883⟩,⟨⟨(R Z941 u27 27),(R Z5396 u45 45),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1803,Z6314,Z1803,Z1803⟩,⟨(R u57 Z2922 57),Z7477,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4414 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4520,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z5521 u38 38),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),Z6502,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2950 57),(R Z7640 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z5069 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1177,(R (R Z5676 u38 38) u120 120),Z1177,Z1177⟩,⟨(R Z2082 u120 120),Z6784,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3341,Z7835,Z3341,Z3341⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5185 u62 62),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1375 91),(R Z5808 u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2505 u111 111),Z7071,(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3716⟩,⟨⟨(R u79 Z734 79),(R (R Z5307 u120 120) u124 124),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u79 Z1595 79),Z6034,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u117 Z2741 117),Z7300,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4180 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4614 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1033 53),(R Z5539 u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1913 117),Z6610,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7666 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u79 Z315 79),(R Z5108 u48 48),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R Z1229 u96 96),(R (R Z5696 u38 38) u62 62),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2189,(R Z6847 u64 64),Z2189,Z2189⟩,Z3428⟩,⟨⟨(R u4 Z554 4),(R Z5205 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1418 u27 27),(R (R Z5825 u45 45) u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2607,Z7108,Z2607,Z2607⟩,Z3799⟩,⟨⟨(R u79 Z793 79),Z5339,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6146,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u117 Z2787 117),Z7416,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4243 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4678 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1102,(R (R Z5564 u45 45) u62 62),Z1102,Z1102⟩,⟨Z1982,(R (R Z6705 u64 64) u111 111),Z1982,Z1982⟩,⟨Z3197,Z7707,Z3197,Z3197⟩⟩,⟨⟨(R u4 Z353 4),Z5143,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5723 u62 62),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2238 u111 111),Z6940,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3540⟩,⟨⟨(R u68 Z590 68),(R (R Z5251 u38 38) u48 48),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,(R Z5842 u48 48),Z1497,Z1497⟩,⟨Z2661,Z7132,Z2661,Z2661⟩,Z3858⟩,⟨⟨Z897,(R Z5383 u48 48),Z897,Z897⟩,⟨(R Z1762 u106 106),Z6254,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2846 117),Z7442,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z4312⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4712 u120 120) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1129,(R (R Z5581 u120 120) u124 124),Z1129,Z1129⟩,⟨Z2026,Z6739,Z2026,Z2026⟩,⟨Z3259,(R Z7768 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5169 u45 45) u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1326,(R (R Z5789 u45 45) u48 48),Z1326,Z1326⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7035 u64 64) u111 111),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3615⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z5283 u62 62),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1544,(R (R Z5864 u62 62) u120 120),Z1544,Z1544⟩,⟨(R (R Z2713 u120 120) u124 124),Z7191,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z4124⟩,⟨⟨Z950,(R (R Z5400 u48 48) u124 124),Z950,Z950⟩,⟨Z1814,Z6330,Z1814,Z1814⟩,⟨(R u121 Z2930 121),Z7501,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4470 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4534,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z5526 u38 38),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),(R Z6522 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2977 121),Z7644,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z251 u38 38),Z5074,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1181,(R (R (R Z5680 u38 38) u45 45) u48 48),Z1181,Z1181⟩,⟨(R u121 Z2123 121),Z6791,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3355,(R (R Z7852 u64 64) u111 111),Z3355,Z3355⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z5189 u120 120),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1381 91),(R (R Z5812 u62 62) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7076,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3753⟩,⟨⟨(R u79 Z742 79),(R Z5311 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u79 Z1599 79),Z6078,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u117 Z2747 117),Z7334,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z4190⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4634 u45 45) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5552 u48 48),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1951,(R Z6628 u64 64),Z1951,Z1951⟩,⟨Z3066,(R Z7677 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R u79 Z327 79),(R Z5113 u62 62),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5700 u38 38) u62 62),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2207,(R Z6873 u64 64),Z2207,Z2207⟩,Z3495⟩,⟨⟨(R u4 Z561 4),Z5224,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,(R (R Z5829 u45 45) u124 124),Z1447,Z1447⟩,⟨Z2611,Z7116,Z2611,Z2611⟩,Z3823⟩,⟨⟨(R u65 Z840 65),(R (R Z5356 u38 38) u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z6168 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2807 53),Z7427,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4258⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4686 u62 62),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1114,(R (R Z5569 u48 48) u124 124),Z1114,Z1114⟩,⟨Z1995,Z6713,Z1995,Z1995⟩,⟨Z3206,(R (R Z7731 u64 64) u111 111),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z367 68),Z5147,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,(R (R Z5728 u45 45) u120 120),Z1288,Z1288⟩,⟨Z2242,Z6972,Z2242,Z2242⟩,Z3566⟩,⟨⟨(R u79 Z637 79),(R (R Z5256 u38 38) u62 62),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1501 32),(R (R (R Z5850 u48 48) u62 62) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2667,Z7139,Z2667,Z2667⟩,Z3862⟩,⟨⟨Z908,(R Z5388 u62 62),Z908,Z908⟩,⟨Z1776,Z6274,Z1776,Z1776⟩,⟨Z2878,(R Z7452 u64 64),Z2878,Z2878⟩,Z4388⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4720 u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1153,(R Z5585 u124 124),Z1153,Z1153⟩,⟨Z2030,Z6746,Z2030,Z2030⟩,⟨Z3293,(R Z7790 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u65 Z422 65),(R Z5173 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,(R (R Z5794 u45 45) u62 62),Z1331,Z1331⟩,⟨(R Z2347 u111 111),Z7042,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3620⟩,⟨⟨(R u14 Z663 14),(R Z5287 u45 45),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5868 u62 62),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2717 u120 120) u124 124),Z7229,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z4148⟩,⟨⟨(R u91 Z958 91),(R Z5405 u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1818,(R Z6348 u64 64),Z1818,Z1818⟩,⟨(R u121 Z2935 121),Z7520,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4486 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4546 u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R (R Z5530 u38 38) u62 62),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),Z6538,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z3000 57),Z7650,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z5081 u48 48),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1190 32),(R (R Z5686 u38 38) u45 45),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2131 u106 106),Z6823,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3382⟩,⟨⟨(R u91 Z529 91),Z5194,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1389 91),(R Z5816 u62 62),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2576,(R Z7081 u64 64),Z2576,Z2576⟩,Z3776⟩,⟨⟨(R u79 Z752 79),Z5331,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1612 32),Z6102,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2752 117),(R Z7361 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4212⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4644 u45 45) u62 62),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5556 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1971 u110 110),Z6646,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z3075 u64 64),(R Z7687 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z5132 u38 38),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1244 57),(R (R Z5704 u38 38) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2215,(R Z6900 u64 64),Z2215,Z2215⟩,Z3505⟩,⟨⟨(R u68 Z574 68),Z5229,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1472,(R (R (R Z5833 u45 45) u62 62) u120 120),Z1472,Z1472⟩,⟨Z2635,Z7120,Z2635,Z2635⟩,Z3829⟩,⟨⟨Z869,(R Z5362 u38 38),Z869,Z869⟩,⟨(R u65 Z1703 65),Z6206,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2817 53),Z7432,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4282 u45 45)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4696 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1119,(R Z5573 u120 120),Z1119,Z1119⟩,⟨Z2007,Z6731,Z2007,Z2007⟩,⟨Z3211,(R Z7747 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z377 68),(R Z5161 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,(R Z5743 u120 120),Z1302,Z1302⟩,⟨(R Z2267 u48 48),Z6990,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3586⟩,⟨⟨(R u79 Z641 79),(R Z5264 u120 120),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u14 Z1506 14),Z5856,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2677,(R Z7144 u64 64),Z2677,Z2677⟩,Z3875⟩,⟨⟨Z915,(R Z5392 u45 45),Z915,Z915⟩,⟨Z1796,Z6298,Z1796,Z1796⟩,⟨(R Z2884 u64 64),(R Z7458 u111 111),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z4404⟩⟩,⟨⟨⟨Z175,(R Z4728 u124 124),Z175,Z175⟩,⟨Z1157,(R Z5657 u38 38),Z1157,Z1157⟩,⟨(R (R Z2056 u38 38) u48 48),Z6767,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7803,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5177 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1337,(R (R Z5798 u48 48) u120 120),Z1337,Z1337⟩,⟨Z2497,Z7056,Z2497,Z2497⟩,Z3689⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z5291 u45 45),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u32 Z1557 32),(R (R Z5872 u62 62) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2729 53),Z7252,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z4170⟩,⟨⟨(R u4 Z973 4),(R Z5410 u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z6402,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2940 121),(R Z7577 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4502 u38 38) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4510 u38 38),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z984 4),(R (R Z5415 u62 62) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),Z6470,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2946,Z7634,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z207 65),(R Z5065 u45 45),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1169,(R (R Z5672 u38 38) u45 45),Z1169,Z1169⟩,⟨Z2067,Z6781,Z2067,Z2067⟩,⟨Z3333,(R Z7817 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5182,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1372 91),(R Z5805 u62 62),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z7067 u64 64),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3696⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z5302,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u91 Z1592 91),Z5998,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u117 Z2738 117),Z7295,(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z4177 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4604,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5536,Z1023,Z1023⟩,⟨(R u117 Z1907 117),Z6594,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z3013 57),(R Z7657 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z302 u15 15),Z5104,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1205,(R Z5693 u38 38),Z1205,Z1205⟩,⟨(R u42 Z2151 42),Z6837,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3424⟩,⟨⟨Z546,(R Z5201 u48 48),Z546,Z546⟩,⟨Z1394,(R (R (R Z5821 u45 45) u48 48) u62 62),Z1394,Z1394⟩,⟨Z2600,(R Z7094 u64 64),Z2600,Z2600⟩,Z3786⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5336 u120 120),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u32 Z1623 32),Z6126,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2784 117),Z7399,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4230⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4668 u48 48) u62 62),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1097,(R Z5561 u45 45),Z1097,Z1097⟩,⟨Z1977,Z6682,Z1977,Z1977⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7700,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z5139,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),Z5720,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,Z6934,Z2235,Z2235⟩,Z3534⟩,⟨⟨(R u68 Z586 68),Z5234,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1481,(R Z5838 u48 48),Z1481,Z1481⟩,⟨Z2649,Z7128,Z2649,Z2649⟩,Z3837⟩,⟨⟨Z890,(R Z5371 u62 62),Z890,Z890⟩,⟨Z1750,Z6234,Z1750,Z1750⟩,⟨(R u117 Z2843 117),Z7438,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4303 u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4706,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1126,(R Z5578 u124 124),Z1126,Z1126⟩,⟨Z2022,Z6736,Z2022,Z2022⟩,⟨(R Z3235 u64 64),(R Z7760 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5166 u45 45),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1314,(R (R Z5750 u62 62) u124 124),Z1314,Z1314⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7021 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3596⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z5278 u48 48),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1531,(R Z5861 u124 124),Z1531,Z1531⟩,⟨Z2690,(R Z7166 u64 64),Z2690,Z2690⟩,Z3884⟩,⟨⟨(R Z942 u27 27),(R Z5397 u48 48),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1805,Z6318,Z1805,Z1805⟩,⟨(R u57 Z2927 57),(R Z7480 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4416 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4522 u45 45),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z5523 u38 38),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),Z6506,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7641,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z5070 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1178,(R (R Z5677 u38 38) u124 124),Z1178,Z1178⟩,⟨Z2083,Z6787,Z2083,Z2083⟩,⟨Z3351,(R Z7836 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z493,Z5186,Z493,Z493⟩,⟨(R u91 Z1376 91),(R Z5809 u62 62),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7072,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3719⟩,⟨⟨(R u79 Z736 79),(R (R Z5308 u62 62) u120 120),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z6042,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u117 Z2742 117),Z7301,(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4182 u62 62)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4616 u62 62),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z5540 u62 62),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),(R Z6618 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z3039 121),(R Z7670 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z316 79),Z5109,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5697 u38 38),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2194,(R Z6853 u111 111),Z2194,Z2194⟩,Z3430⟩,⟨⟨(R u4 Z555 4),(R Z5206 u62 62),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1422 91),(R (R Z5826 u45 45) u62 62),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2608,Z7109,Z2608,Z2608⟩,Z3801⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5352 u38 38),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6150,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u117 Z2788 117),Z7423,(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4246 u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4680 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,(R Z5565 u45 45),Z1105,Z1105⟩,⟨Z1984,(R (R Z6706 u64 64) u111 111),Z1984,Z1984⟩,⟨Z3199,(R Z7711 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z361 68),(R Z5144 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5725 u45 45) u48 48),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2239,(R Z6945 u64 64),Z2239,Z2239⟩,Z3550⟩,⟨⟨(R u68 Z592 68),(R Z5252 u38 38),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,(R (R Z5843 u48 48) u120 120),Z1498,Z1498⟩,⟨Z2663,Z7135,Z2663,Z2663⟩,Z3859⟩,⟨⟨Z899,Z5385,Z899,Z899⟩,⟨(R Z1763 u106 106),Z6262,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2847 117),(R Z7443 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4374 u38 38)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4714 u62 62) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R (R Z5582 u62 62) u120 120),Z1135,Z1135⟩,⟨(R Z2027 u111 111),Z6740,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z3260 u111 111),Z7777,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5170 u45 45) u62 62),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1327,(R Z5790 u45 45),Z1327,Z1327⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7036 u64 64),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3616⟩,⟨⟨(R u14 Z660 14),Z5284,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5865 u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2714 u120 120) u124 124),Z7193,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z4126⟩,⟨⟨(R u91 Z952 91),(R Z5402 u48 48),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1815,(R Z6338 u111 111),Z1815,Z1815⟩,⟨(R u121 Z2932 121),Z7502,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4478 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4536,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R Z5527 u38 38),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),Z6526,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2979 121),Z7645,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z257,(R Z5076 u38 38),Z257,Z257⟩,⟨Z1182,(R (R (R Z5683 u38 38) u45 45) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z6792 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3357⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z5190 u62 62) u124 124),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1384 91),(R Z5813 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7077,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3754⟩,⟨⟨(R u79 Z743 79),(R Z5312 u62 62),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1607 32),Z6082,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u117 Z2748 117),(R Z7340 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4192⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4638 u45 45) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),Z5553,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1954,Z6630,Z1954,Z1954⟩,⟨Z3072,Z7680,Z3072,Z3072⟩⟩,⟨⟨Z330,Z5114,Z330,Z330⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5701 u38 38),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2210,(R Z6883 u64 64),Z2210,Z2210⟩,Z3500⟩,⟨⟨(R u4 Z563 4),Z5226,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1469,(R (R Z5830 u45 45) u62 62),Z1469,Z1469⟩,⟨Z2613,(R Z7117 u64 64),Z2613,Z2613⟩,Z3826⟩,⟨⟨(R u65 Z845 65),(R Z5358 u38 38),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z6170,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2808 53),Z7428,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4266 u38 38)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4690,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1116,(R (R Z5570 u48 48) u62 62),Z1116,Z1116⟩,⟨Z1998,Z6716,Z1998,Z1998⟩,⟨(R Z3207 u110 110),(R Z7738 u111 111),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u68 Z371 68),(R Z5157 u45 45),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1290,(R (R Z5729 u45 45) u124 124),Z1290,Z1290⟩,⟨(R u42 Z2245 42),Z6976,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3568⟩,⟨⟨(R u79 Z638 79),(R Z5257 u38 38),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1502 32),(R (R Z5851 u48 48) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2668,Z7140,Z2668,Z2668⟩,Z3864⟩,⟨⟨Z911,Z5389,Z911,Z911⟩,⟨Z1782,(R Z6282 u111 111),Z1782,Z1782⟩,⟨(R Z2880 u64 64),Z7454,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4398⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4722 u62 62) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1154,(R Z5586 u62 62),Z1154,Z1154⟩,⟨Z2036,(R Z6747 u64 64),Z2036,Z2036⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7794 u111 111),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5174 u48 48) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1334,(R Z5795 u45 45),Z1334,Z1334⟩,⟨Z2418,Z7043,Z2418,Z2418⟩,Z3647⟩,⟨⟨(R u14 Z664 14),(R (R Z5288 u45 45) u120 120),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5869 u62 62) u120 120) u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7237 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z4156⟩,⟨⟨(R u91 Z961 91),Z5407,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1822 4),Z6370,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2936 121),(R Z7530 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4487 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4548 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R Z5531 u38 38),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,Z6546,Z1871,Z1871⟩,⟨(R u57 Z3001 57),(R Z7651 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z276 u78 78),Z5082,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1191 32),(R (R (R Z5689 u38 38) u48 48) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u42 Z2138 42),(R Z6826 u111 111),(R u42 Z2138 42),(R u42 Z2138 42)⟩,Z3385⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z5196 u38 38),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1390 91),(R (R Z5817 u45 45) u48 48),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2581,Z7083,Z2581,Z2581⟩,Z3778⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z5332 u45 45),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u32 Z1614 32),Z6106,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2753,(R Z7367 u111 111),Z2753,Z2753⟩,Z4220⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4646 u45 45),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5557 u62 62),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1972 u110 110),Z6654,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z3078 u64 64),Z7688,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z5133 u38 38),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1245 57),(R (R (R Z5705 u38 38) u62 62) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2217,Z6902,Z2217,Z2217⟩,Z3527⟩,⟨⟨(R u68 Z577 68),Z5230,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1473,(R (R Z5834 u45 45) u120 120),Z1473,Z1473⟩,⟨Z2639,Z7123,Z2639,Z2639⟩,Z3830⟩,⟨⟨Z879,Z5364,Z879,Z879⟩,⟨Z1712,Z6214,Z1712,Z1712⟩,⟨(R u53 Z2818 53),(R Z7433 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4286 u48 48)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4700 u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1122,(R Z5574 u124 124),Z1122,Z1122⟩,⟨Z2009,Z6732,Z2009,Z2009⟩,⟨Z3231,Z7749,Z3231,Z3231⟩⟩,⟨⟨(R u68 Z378 68),(R Z5162 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1305,(R Z5745 u62 62),Z1305,Z1305⟩,⟨Z2273,(R Z6991 u64 64),Z2273,Z2273⟩,Z3589⟩,⟨⟨(R Z650 u78 78),(R Z5265 u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u14 Z1508 14),(R (R Z5857 u120 120) u124 124),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2678,(R Z7149 u111 111),Z2678,Z2678⟩,Z3880⟩,⟨⟨Z916,(R (R Z5393 u45 45) u120 120),Z916,Z916⟩,⟨Z1797,Z6302,Z1797,Z1797⟩,⟨(R Z2885 u64 64),(R Z7460 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4730 u62 62),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1160,(R (R Z5659 u38 38) u120 120),Z1160,Z1160⟩,⟨Z2058,Z6769,Z2058,Z2058⟩,⟨Z3317,Z7806,Z3317,Z3317⟩⟩,⟨⟨Z436,Z5178,Z436,Z436⟩,⟨Z1338,(R (R Z5799 u48 48) u124 124),Z1338,Z1338⟩,⟨Z2498,Z7057,Z2498,Z2498⟩,Z3690⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z5293 u48 48),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R u32 Z1562 32),Z5958,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u53 Z2732 53),(R Z7254 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4173 u120 120)⟩,⟨⟨(R u4 Z976 4),Z5411,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),Z6418,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2942 121),Z7580,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4503 u38 38) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4511 u38 38),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z5416 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),Z6474,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2948 57),Z7637,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z5066 u48 48),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1175,(R (R Z5673 u38 38) u48 48),Z1175,Z1175⟩,⟨Z2071,Z6782,Z2071,Z2071⟩,⟨Z3335,(R Z7822 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R Z490 u106 106),(R Z5183 u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1373 91),Z5806,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2503 u110 110) u111 111),Z7068,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3708⟩,⟨⟨(R u79 Z732 79),(R Z5303 u120 120),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u79 Z1593 79),Z6022,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u117 Z2739 117),Z7296,(R u117 Z2739 117),(R u117 Z2739 117)⟩,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4608 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),Z5537,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1909 117),Z6602,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z3036 121),Z7658,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z303 u15 15),Z5106,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1209,(R (R Z5694 u38 38) u120 120),Z1209,Z1209⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6838 u64 64),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3425⟩,⟨⟨(R u4 Z548 4),Z5202,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1407 32),(R (R Z5822 u45 45) u48 48),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2602,Z7098,Z2602,Z2602⟩,Z3787⟩,⟨⟨Z758,(R Z5337 u124 124),Z758,Z758⟩,⟨(R (R u32 Z1628 32) u64 64),Z6138,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u117 Z2785 117),Z7400,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4670 u48 48),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,(R (R Z5562 u45 45) u120 120),Z1098,Z1098⟩,⟨Z1979,(R Z6685 u64 64),Z1979,Z1979⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7702 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z5140 u45 45),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R Z5721 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2236 u111 111),Z6935,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3536⟩,⟨⟨(R u68 Z587 68),(R Z5249 u38 38),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,(R (R Z5839 u48 48) u120 120),Z1495,Z1495⟩,⟨Z2658,Z7129,Z2658,Z2658⟩,Z3841⟩,⟨⟨Z894,Z5372,Z894,Z894⟩,⟨(R Z1760 u106 106),Z6246,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2844 117),Z7439,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4306 u62 62)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4708,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1127,(R Z5579 u62 62),Z1127,Z1127⟩,⟨(R Z2024 u111 111),Z6737,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3237,(R Z7762 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z392 1),(R Z5167 u45 45),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1319,(R Z5751 u124 124),Z1319,Z1319⟩,⟨(R Z2293 u124 124),(R Z7026 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3613⟩,⟨⟨(R u14 Z657 14),(R Z5281 u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1533,(R Z5862 u62 62),Z1533,Z1533⟩,⟨Z2692,(R Z7172 u64 64),Z2692,Z2692⟩,Z3886⟩,⟨⟨(R u91 Z945 91),(R Z5398 u48 48),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1808,Z6322,Z1808,Z1808⟩,⟨(R u57 Z2928 57),(R Z7482 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4524 u45 45),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R (R Z5524 u38 38) u45 45),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z6510,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2955 57),(R Z7642 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z225,(R Z5071 u62 62),Z225,Z225⟩,⟨Z1179,(R (R Z5678 u38 38) u62 62),Z1179,Z1179⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6788,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3352,(R (R Z7841 u64 64) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z5187 u120 120) u124 124),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1377 91),Z5810,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7073,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3725⟩,⟨⟨(R u79 Z737 79),(R Z5309 u120 120),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u91 Z1597 91),Z6070,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u117 Z2744 117),(R Z7304 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4626 u45 45),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),Z5541,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1917 117),Z6622,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7672 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u79 Z321 79),(R Z5111 u120 120),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1231 u120 120),(R (R Z5698 u38 38) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2196,Z6854,Z2196,Z2196⟩,Z3489⟩,⟨⟨(R u4 Z557 4),Z5207,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1423 91),(R Z5827 u45 45),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2609,Z7111,Z2609,Z2609⟩,Z3803⟩,⟨⟨Z811,(R Z5354 u38 38),Z811,Z811⟩,⟨(R u1 Z1663 1),(R Z6158 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2789 117),Z7424,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4250⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4682 u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1110,(R Z5567 u48 48),Z1110,Z1110⟩,⟨Z1986,(R Z6710 u64 64),Z1986,Z1986⟩,⟨Z3202,Z7721,Z3202,Z3202⟩⟩,⟨⟨(R u68 Z365 68),(R Z5145 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R Z5726 u45 45),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2240 u111 111),(R Z6958 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3563⟩,⟨⟨Z599,(R (R Z5254 u38 38) u120 120),Z599,Z599⟩,⟨Z1499,(R (R (R Z5847 u48 48) u120 120) u124 124),Z1499,Z1499⟩,⟨Z2665,(R Z7136 u64 64),Z2665,Z2665⟩,Z3860⟩,⟨⟨Z901,(R Z5386 u120 120),Z901,Z901⟩,⟨(R Z1764 u106 106),Z6266,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2848 117),Z7447,(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4376 u38 38)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4716 u62 62) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,(R Z5583 u120 120),Z1146,Z1146⟩,⟨(R Z2028 u111 111),Z6742,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z3261 u111 111),(R Z7779 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5171 u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,(R (R Z5792 u45 45) u120 120),Z1328,Z1328⟩,⟨(R (R Z2345 u110 110) u111 111),Z7038,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3617⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R (R Z5285 u45 45) u48 48),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R Z1548 u96 96),(R (R Z5866 u62 62) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2715 u120 120),Z7202,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z4134⟩,⟨⟨(R u91 Z954 91),Z5403,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1816,Z6342,Z1816,Z1816⟩,⟨(R u121 Z2933 121),Z7504,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4482 u38 38) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4538 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R (R Z5528 u38 38) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),(R Z6530 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2981 121),Z7646,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z264,Z5077,Z264,Z264⟩,⟨(R u32 Z1184 32),(R (R (R Z5684 u38 38) u45 45) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2126 121),Z6795,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3359⟩,⟨⟨Z523,(R Z5191 u124 124),Z523,Z523⟩,⟨(R u91 Z1387 91),(R (R Z5814 u62 62) u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7079 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3756⟩,⟨⟨(R u79 Z745 79),(R Z5328 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1608 32),(R Z6098 u64 64),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u117 Z2750 117),(R Z7342 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z4198⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4639 u45 45) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),Z5554,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,Z6634,Z1963,Z1963⟩,⟨(R Z3073 u64 64),(R Z7681 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z334,(R (R Z5130 u38 38) u45 45),Z334,Z334⟩,⟨Z1235,(R (R (R Z5702 u38 38) u120 120) u124 124),Z1235,Z1235⟩,⟨Z2212,Z6886,Z2212,Z2212⟩,Z3501⟩,⟨⟨(R u4 Z564 4),(R Z5227 u45 45),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1470,(R Z5831 u45 45),Z1470,Z1470⟩,⟨Z2623,Z7118,Z2623,Z2623⟩,Z3827⟩,⟨⟨Z859,(R (R Z5359 u38 38) u120 120),Z859,Z859⟩,⟨(R u65 Z1698 65),Z6174,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2809 53),Z7429,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4272⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4692,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1117,(R Z5571 u48 48),Z1117,Z1117⟩,⟨Z2002,Z6719,Z2002,Z2002⟩,⟨(R Z3208 u110 110),(R Z7740 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u68 Z372 68),(R Z5158 u48 48),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1299,(R (R Z5730 u45 45) u62 62),Z1299,Z1299⟩,⟨(R u42 Z2256 42),(R Z6979 u111 111),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3570⟩,⟨⟨(R u79 Z639 79),(R Z5260 u45 45),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R (R Z5852 u48 48) u62 62),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2670,(R Z7142 u111 111),Z2670,Z2670⟩,Z3866⟩,⟨⟨Z913,(R (R Z5390 u45 45) u48 48),Z913,Z913⟩,⟨Z1787,Z6286,Z1787,Z1787⟩,⟨(R Z2881 u64 64),Z7455,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4400⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4726 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1155,(R Z5654 u38 38),Z1155,Z1155⟩,⟨(R (R Z2052 u38 38) u48 48),Z6749,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R (R Z3313 u96 96) u124 124),(R (R Z7795 u64 64) u111 111),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5175 u48 48) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1335,(R Z5796 u48 48),Z1335,Z1335⟩,⟨(R (R (R Z2423 u15 15) u45 45) u48 48),(R Z7052 u64 64),(R (R (R Z2423 u15 15) u45 45) u48 48),(R (R (R Z2423 u15 15) u45 45) u48 48)⟩,Z3651⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R (R Z5289 u45 45) u124 124),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1553,(R (R Z5870 u120 120) u124 124),Z1553,Z1553⟩,⟨(R u53 Z2725 53),(R Z7247 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R Z4158 u45 45)⟩,⟨⟨Z966,(R Z5408 u120 120),Z966,Z966⟩,⟨(R u4 Z1825 4),Z6394,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2937 121),Z7567,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4494 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4550,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),Z5533,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),(R Z6566 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3002 57),Z7653,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z5084 u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 Z1197 32),(R (R (R Z5690 u38 38) u48 48) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u42 Z2140 42),Z6827,(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z3386⟩,⟨⟨(R u79 Z532 79),Z5197,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u91 Z1391 91),(R (R Z5818 u45 45) u48 48),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2582,Z7084,Z2582,Z2582⟩,Z3780⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z5333 u48 48),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u32 Z1617 32),Z6110,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2754 53),(R Z7369 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4222 u45 45)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4648 u45 45),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),Z5558,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1974 u110 110),(R Z6662 u111 111),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7691,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z5134 u38 38) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1253 57),(R (R Z5706 u38 38) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2223,Z6904,Z2223,Z2223⟩,Z3528⟩,⟨⟨(R u68 Z580 68),(R Z5231 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1475,(R (R (R Z5835 u45 45) u62 62) u124 124),Z1475,Z1475⟩,⟨Z2645,(R Z7125 u111 111),Z2645,Z2645⟩,Z3832⟩,⟨⟨Z882,(R Z5365 u45 45),Z882,Z882⟩,⟨(R u42 Z1720 42),(R Z6222 u111 111),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u53 Z2819 53),Z7434,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4288 u48 48)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4701 u62 62),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1123,(R Z5575 u62 62),Z1123,Z1123⟩,⟨Z2010,Z6733,Z2010,Z2010⟩,⟨(R Z3232 u64 64),(R Z7751 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z5163 u62 62),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1310,(R (R Z5747 u120 120) u124 124),Z1310,Z1310⟩,⟨Z2275,(R Z7000 u64 64),Z2275,Z2275⟩,Z3591⟩,⟨⟨(R u14 Z653 14),(R Z5266 u62 62),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u32 Z1511 32),(R (R Z5858 u62 62) u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2679,Z7156,Z2679,Z2679⟩,Z3881⟩,⟨⟨Z917,(R (R Z5394 u45 45) u124 124),Z917,Z917⟩,⟨Z1799,Z6306,Z1799,Z1799⟩,⟨(R u57 Z2918 57),Z7462,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4732 u62 62),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1161,(R (R Z5660 u38 38) u124 124),Z1161,Z1161⟩,⟨Z2060,(R Z6776 u111 111),Z2060,Z2060⟩,⟨Z3318,(R Z7807 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z440,(R Z5179 u120 120),Z440,Z440⟩,⟨Z1339,(R (R Z5800 u48 48) u62 62),Z1339,Z1339⟩,⟨Z2499,Z7058,Z2499,Z2499⟩,Z3691⟩,⟨⟨(R u14 Z669 14),(R (R Z5294 u48 48) u120 120),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1568,Z5966,Z1568,Z1568⟩,⟨(R u53 Z2735 53),(R Z7256 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4174 u120 120)⟩,⟨⟨(R u4 Z978 4),(R (R Z5412 u120 120) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z6430,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2943 121),Z7586,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4506 u38 38) u62 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25563 ok25563)
