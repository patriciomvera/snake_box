import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s21268 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 8412697181293080428596) (lf 90119) (lf 90119)) (node (lf 91277957943849737030778894) (lf 1153009475066789902) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 12765696388745191309338) (lf 1157564759124410608)) (node (node (lf 5436088337) (lf 1144052852273938510) (lf 5436088337) (lf 5436088337)) (node (lf 3825639465) (lf 1153022669743390742) (lf 3825639465) (lf 3825639465)) (lf 16712081641) (lf 3473723)) (node (node (lf 120409073901723) (lf 124807187382286) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369543875) (lf 1153030367398641702) (lf 15369543875) (lf 15369543875)) (lf 13577312605488510795824) (lf 3473779)) (node (node (lf 1351717) (lf 124808529150032) (lf 1351717) (lf 1351717)) (node (lf 12322920480632667160590) (lf 140751447752784) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16712130791) (lf 8855355976573503766558))) (node (node (node (lf 565253) (lf 8855355991966666555450) (lf 565253) (lf 565253)) (node (lf 7583703081) (lf 1153025967741452302) (lf 7583703081) (lf 7583703081)) (lf 122610177982622) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 136354072559706) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 140752387751958) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1941707) (lf 3408207)) (node (node (lf 103364428988556) (lf 1044959918455324698) (lf 103364428988556) (lf 103364428988556)) (node (lf 1630405) (lf 1153040263674527792) (lf 1630405) (lf 1630405)) (lf 9445818463007429755056) (lf 3383707)) (node (node (lf 2751782949) (lf 6493920523659648335884) (lf 2751782949) (lf 2751782949)) (lf 1728659) (lf 136905775456441) (lf 9372026940224896368670))) (node (node (node (lf 13624254603) (lf 9371972912422530613306) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 999887088138846228) (lf 1482805) (lf 1482805)) (lf 107598678076771388835266596) (lf 3293461)) (node (node (lf 10671546515) (lf 138554572243056) (lf 10671546515) (lf 10671546515)) (node (lf 34638576082975) (lf 1153018272367902752) (lf 34638576082975) (lf 34638576082975)) (lf 7315693645) (lf 3440987)) (node (node (lf 88521357615247) (lf 1044959919126413348) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302214667) (lf 140750643232836) (lf 5302214667) (lf 5302214667)) (lf 2023651) (lf 13690830855)) (node (node (lf 1400995) (lf 1153022669072302092) (lf 1400995) (lf 1400995)) (lf 1098997070428668052) (lf 1007675) (lf 9298122879135705120814))) (node (node (node (lf 81604190059559036492267526) (lf 9298185946023162839116) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16577454265) (lf 1153035863748902932) (lf 16577454265) (lf 16577454265)) (lf 9076870067985174806694) (lf 3260709)) (node (node (lf 50029859659795) (lf 9298276037806919712880) (lf 50029859659795) (lf 50029859659795)) (node (lf 4228259873) (lf 8560226086891635212320) (lf 4228259873) (lf 4228259873)) (lf 8523735143) (lf 3309929)) (node (node (lf 122608365592719) (lf 1022435875017654328) (lf 122608365592719) (lf 122608365592719)) (node (lf 100344827939107644646129676) (lf 999913479236878398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16712114405) (lf 1117018059967332359)) (node (node (lf 12684927117) (lf 5682272792713718054926) (lf 12684927117) (lf 12684927117)) (lf 8191327264458147414166) (lf 2089087) (lf 9297996781644673400884)))) (node (node (node (node (lf 548875) (lf 126455917625396) (lf 548875) (lf 548875)) (node (lf 105015240155279) (lf 1153012773601722382) (lf 105015240155279) (lf 105015240155279)) (lf 1126021967331868874) (lf 141304157634800)) (node (node (lf 1812111379) (lf 126458199326806) (lf 1812111379) (lf 1812111379)) (node (lf 11511308765289616048152) (lf 122058408378390) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 893003) (lf 3375425)) (node (node (lf 12684894363) (lf 1044959917650018318) (lf 12684894363) (lf 12684894363)) (node (lf 1679557) (lf 1153049059096592422) (lf 1679557) (lf 1679557)) (lf 141303419363537) (lf 3424633)) (node (node (lf 125906229436579) (lf 140754334384208) (lf 125906229436579) (lf 125906229436579)) (node (lf 62127843418129) (lf 140753058463836) (lf 62127843418129) (lf 62127843418129)) (lf 17114783959) (lf 117658348077086))) (node (node (node (lf 581639) (lf 117660227125306) (lf 581639) (lf 581639)) (node (lf 16107577518) (lf 1153035863346249742) (lf 16107577518) (lf 16107577518)) (lf 827491) (lf 3244301)) (node (node (lf 1243022085866012676) (lf 9298276025712291807322) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12685107381) (lf 1153009475872096282) (lf 12685107381) (lf 12685107381)) (lf 1958059) (lf 3342673)) (node (node (lf 18144022454287) (lf 1022418281220735008) (lf 18144022454287) (lf 18144022454287)) (node (lf 1712325) (lf 855787295641944120) (lf 1712325) (lf 1712325)) (lf 958515) (lf 3506559)) (node (node (lf 3288670245) (lf 7674521151578461880332) (lf 3288670245) (lf 3288670245)) (lf 14698569923) (lf 141303956185273) (lf 98967723868206))) (node (node (node (lf 11476885643) (lf 13690847308) (lf 11476885643) (lf 11476885643)) (node (lf 11363716796102272647188) (lf 1153012774004375572) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 9003074085041039229092) (lf 3277079)) (node (node (lf 1677910037) (lf 139654889193596) (lf 1677910037) (lf 1677910037)) (node (lf 12819325103) (lf 1153022670414479392) (lf 12819325103) (lf 12819325103)) (lf 16175177933) (lf 3244381)) (node (node (lf 122606352326807) (lf 1022425978204897318) (lf 122606352326807) (lf 122606352326807)) (node (lf 14698504387) (lf 1044949475376562256) (lf 14698504387) (lf 14698504387)) (lf 1859795) (lf 14630469639)) (node (node (lf 12550791339) (lf 7969876222341210996748) (lf 12550791339) (lf 12550791339)) (lf 48934106488855) (lf 2056379) (lf 126455514972206))) (node (node (node (lf 10604372106) (lf 14362001486) (lf 10604372106) (lf 10604372106)) (node (lf 12013854871) (lf 7010456384819777716246) (lf 12013854871) (lf 12013854871)) (lf 66528037642343) (lf 3359023)) (node (node (lf 10404368998033136959498) (lf 1022418279878557708) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 175926021586976) (lf 1044957170078908448) (lf 175926021586976) (lf 175926021586976)) (lf 8523735087) (lf 3506539)) (node (node (lf 8191210140627843104910) (lf 124807724630084) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 130305886822541) (lf 1153049060707205182) (lf 130305886822541) (lf 130305886822541)) (lf 16980549813) (lf 783713201815928862)) (node (node (lf 1062952877965000844) (lf 7305586271203111387150) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 1777753) (lf 1720444884832075838) (lf 8486421107193269551156)))) (node (node (node (node (lf 1597579) (lf 139650057355316) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651750) (lf 828740402936217614) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9224371956382669815962) (lf 3416479)) (node (node (lf 10403094675) (lf 139652339056726) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 999913476552523798) (lf 34638576050203) (lf 34638576050203)) (lf 909355) (lf 3195205)) (node (node (lf 10805747853) (lf 1022405086409916438) (lf 10805747853) (lf 10805747853)) (node (lf 56630687948871) (lf 103365904924720) (lf 56630687948871) (lf 56630687948871)) (lf 141303419314385) (lf 3375485)) (node (node (lf 56628003266595) (lf 17181925598) (lf 56628003266595) (lf 56628003266595)) (lf 16107839692) (lf 2023639) (lf 126454441230366))) (node (node (node (lf 9740061028098951397380) (lf 125356808634426) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 12550840499) (lf 1044957168870948878) (lf 12550840499) (lf 12550840499)) (lf 1892579) (lf 3211535)) (node (node (lf 1482901) (lf 136354743648356) (lf 1482901) (lf 1482901)) (node (lf 2072765) (lf 1153025968546758682) (lf 2072765) (lf 2072765)) (lf 2056363) (lf 3178841)) (node (node (lf 34636831121423) (lf 1022431475360464928) (lf 34636831121423) (lf 34636831121423)) (node (lf 1908945) (lf 1153025970560024632) (lf 1908945) (lf 1908945)) (lf 811091) (lf 918833285130780677)) (node (node (lf 7046832169) (lf 6493974566855176880140) (lf 7046832169) (lf 7046832169)) (lf 14161584277) (lf 9445854497302812360888) (lf 102266258800686))) (node (node (node (lf 9887797105876965343236) (lf 126457528238156) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716973625493) (lf 936852086518841364) (lf 101716973625493) (lf 101716973625493)) (lf 57731273252903) (lf 3277083)) (node (node (lf 2214797333) (lf 9372026978707803340900) (lf 2214797333) (lf 2214797333)) (node (lf 140200551866527) (lf 122058408460320) (lf 140200551866527) (lf 140200551866527)) (lf 16980484301) (lf 3375461)) (node (node (lf 105014032031895) (lf 140752723427366) (lf 105014032031895) (lf 105014032031895)) (node (lf 51132727140421) (lf 14899707996) (lf 51132727140421) (lf 51132727140421)) (lf 2007157) (lf 15435874311)) (node (node (lf 12685025451) (lf 1153035863212032012) (lf 12685025451) (lf 12685025451)) (lf 119311441748119) (lf 1711436586065756252) (lf 139649654702126))) (node (node (node (lf 1140973581) (lf 15301640270) (lf 1140973581) (lf 1140973581)) (node (lf 16577257623) (lf 846764700942467094) (lf 16577257623) (lf 16577257623)) (lf 132506789404901) (lf 3375413)) (node (node (lf 14698143899) (lf 1022435872064864268) (lf 14698143899) (lf 14698143899)) (node (lf 13624729795) (lf 999913477492047908) (lf 13624729795) (lf 13624729795)) (lf 16175194287) (lf 3441009)) (node (node (lf 1297054836638023696) (lf 140754334236734) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1062962225558880396) (lf 140750642446404) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023543) (lf 810734799580200990)) (node (node (lf 34637904994343) (lf 7010456380421731205134) (lf 34637904994343) (lf 34637904994343)) (lf 189124053770264) (lf 140203773386943) (lf 963869282075787316)))) (node (node (node (node (lf 106663500726410) (lf 9298194940028278063156) (lf 106663500726410) (lf 106663500726410)) (node (lf 1450033) (lf 103363623223310) (lf 1450033) (lf 1450033)) (lf 122610245099679) (lf 3178761)) (node (node (lf 12013723795) (lf 9298276023513268551766) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957843482) (lf 122055857766422) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 109412288176133264657432618) (lf 3342663)) (node (node (lf 846764701211852940) (lf 1022407285701640218) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 15503777987) (lf 1153025970023153712) (lf 15503777987) (lf 15503777987)) (lf 9445818464107210014896) (lf 3473789)) (node (node (lf 127005338427555) (lf 5903597691702104670220) (lf 127005338427555) (lf 127005338427555)) (lf 6107586579) (lf 13872496543863466164280) (lf 139648580960286))) (node (node (node (lf 1812062219) (lf 138550948364346) (lf 1812062219) (lf 1812062219)) (node (lf 1466531) (lf 6789077440436839301140) (lf 1466531) (lf 1466531)) (lf 57731139018789) (lf 3178773)) (node (node (lf 10256524826167014998022) (lf 136354877866086) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8523341883) (lf 140752387784730) (lf 8523341883) (lf 8523341883)) (lf 7584194661) (lf 3293529)) (node (node (lf 34636696838159) (lf 1022408385884373028) (lf 34636696838159) (lf 34636696838159)) (node (lf 5167996995) (lf 936853188714823742) (lf 5167996995) (lf 5167996995)) (lf 2023669) (lf 12482723845)) (node (node (lf 3959808043) (lf 1153011673955860492) (lf 3959808043) (lf 3959808043)) (lf 16443285653) (lf 9445854496202495295672) (lf 1035923578652573742))) (node (node (node (lf 13758472331) (lf 139651667968076) (lf 13758472331) (lf 13758472331)) (node (lf 12819308723) (lf 1153025968144105492) (lf 12819308723) (lf 12819308723)) (lf 9076870068535266394310) (lf 3211553)) (node (node (lf 5972959257) (lf 9372026979807314968678) (lf 5972959257) (lf 5972959257)) (node (lf 140200551768223) (lf 1153025968949411872) (lf 140200551768223) (lf 140200551768223)) (lf 7584211047) (lf 3408231)) (node (node (lf 122608365592731) (lf 140752723509296) (lf 122608365592731) (lf 122608365592731)) (node (lf 59929625468941) (lf 140753059151976) (lf 59929625468941) (lf 59929625468941)) (lf 8389566565) (lf 16912449541)) (node (node (lf 11879620749) (lf 1153049057351761932) (lf 11879620749) (lf 11879620749)) (lf 122609976631447) (lf 9445872513900345131196) (lf 9372080992216517935150))) (node (node (node (lf 2214731789) (lf 16912449614) (lf 2214731789) (lf 2214731789)) (node (lf 1107986675349635222) (lf 8560009908611962896406) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 16712016103) (lf 3309881)) (node (node (lf 14698111115) (lf 1022401787338113038) (lf 14698111115) (lf 14698111115)) (node (lf 55530505150531) (lf 8560118003799113007142) (lf 55530505150531) (lf 55530505150531)) (lf 1974385) (lf 3539313)) (node (node (lf 11208532131) (lf 1022435875957178438) (lf 11208532131) (lf 11208532131)) (node (lf 12322920481182758551622) (lf 140752388145222) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8523800679) (lf 102265185058846)) (node (node (lf 91276186993368266130636814) (lf 846764700405596174) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1794139) (lf 9445881521099197104318) (lf 8043744285419708792884))))) (node (node (node (node (node (lf 155655) (lf 8486484157588052852788) (lf 155655) (lf 155655)) (node (lf 97318524510351) (lf 1153011674090078222) (lf 97318524510351) (lf 97318524510351)) (lf 104576584816600607743361050) (lf 141304291885304)) (node (node (lf 5436219409) (lf 119861129461846) (lf 5436219409) (lf 5436219409)) (node (lf 3825639449) (lf 855787293360242710) (lf 3825639449) (lf 3825639449)) (lf 1117024664621465828) (lf 3506491)) (node (node (lf 8043618172539877081226) (lf 1022425976594284558) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13758931139) (lf 8560226090190170095654) (lf 13758931139) (lf 13758931139)) (lf 13577312605488242360368) (lf 3539315)) (node (node (lf 10773348921001831055364) (lf 1044959922079203408) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1712209) (lf 140752388227152) (lf 1712209) (lf 1712209)) (lf 16712130775) (lf 10603839518))) (node (node (node (lf 122887) (lf 12482887738) (lf 122887) (lf 122887)) (node (lf 7583703057) (lf 1153029266276384782) (lf 7583703057) (lf 7583703057)) (lf 1144036915530088606) (lf 3326217)) (node (node (lf 1220629) (lf 138553095848026) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 1153049058022850582) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1941675) (lf 3457359)) (node (node (lf 103364831641740) (lf 1022407286104293408) (lf 103364831641740) (lf 103364831641740)) (node (lf 1712327) (lf 140749300269104) (lf 1712327) (lf 1712327)) (lf 974965) (lf 3408255)) (node (node (lf 3288670247) (lf 7674512144379207122956) (lf 3288670247) (lf 3288670247)) (lf 14698602707) (lf 141303956283625) (lf 7527082325669036064814))) (node (node (node (lf 10403045515) (lf 9372026955618059157562) (lf 10403045515) (lf 10403045515)) (node (lf 31339638464533) (lf 8560009907512451268628) (lf 31339638464533) (lf 31339638464533)) (lf 134705812644005) (lf 3162391)) (node (node (lf 14429642899) (lf 139654083887216) (lf 14429642899) (lf 14429642899)) (node (lf 69823216705583) (lf 846777895753285664) (lf 69823216705583) (lf 69823216705583)) (lf 8389501005) (lf 3473755)) (node (node (lf 105014166282395) (lf 140752723410980) (lf 105014166282395) (lf 105014166282395)) (node (lf 13758980291) (lf 1044943977818423366) (lf 13758980291) (lf 13758980291)) (lf 2023635) (lf 638981)) (node (node (lf 1532075) (lf 140750105968652) (lf 1532075) (lf 1532075)) (lf 134154513055892) (lf 2072827) (lf 119858445107246))) (node (node (node (lf 81605370651179753903570950) (lf 8855473095452583051340) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12416508055) (lf 140747421220884) (lf 12416508055) (lf 12416508055)) (lf 1908841) (lf 3162407)) (node (node (lf 32437673615371) (lf 1022405085738827788) (lf 32437673615371) (lf 32437673615371)) (node (lf 3825606689) (lf 1153035864554209312) (lf 3825606689) (lf 3825606689)) (lf 7449927759) (lf 3359083)) (node (node (lf 7010483411371519295630) (lf 124806918537272) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 114912724082829) (lf 1153035866567475262) (lf 114912724082829) (lf 114912724082829)) (lf 2040053) (lf 1144046255204073477)) (node (node (lf 846773498378748044) (lf 5903633721598635327502) (lf 846773498378748044) (lf 846773498378748044)) (lf 9076798002144061571222) (lf 1720444884832141422) (lf 918833285265195060)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131953475846196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221903) (lf 7674638246268285353998) (lf 131403519221903) (lf 131403519221903)) (lf 1126021967331868826) (lf 3162371)) (node (node (lf 5570207763) (lf 131955757547606) (lf 5570207763) (lf 5570207763)) (node (lf 16711622837) (lf 140750106050582) (lf 16711622837) (lf 16711622837)) (lf 892971) (lf 3408193)) (node (node (lf 10403094669) (lf 1022405086275698708) (lf 10403094669) (lf 10403094669)) (node (lf 1876165) (lf 7674674293757002055728) (lf 1876165) (lf 1876165)) (lf 141303419363505) (lf 3449251)) (node (node (lf 15369412773) (lf 124809066020952) (lf 15369412773) (lf 15369412773)) (node (lf 1513271052884099088) (lf 140753059430504) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 2089207) (lf 9150548917749667250206))) (node (node (node (lf 204807) (lf 9298122885732774887482) (lf 204807) (lf 204807)) (node (lf 1466419) (lf 1153040261392826382) (lf 1466419) (lf 1466419)) (lf 843875) (lf 3260685)) (node (node (lf 1243022086067363844) (lf 9372081016405773746266) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1548475) (lf 1153018271965249562) (lf 1548475) (lf 1548475)) (lf 1859787) (lf 3424599)) (node (node (lf 34636831121435) (lf 124807187529760) (lf 34636831121435) (lf 34636831121435)) (node (lf 1777861) (lf 122058408656952) (lf 1777861) (lf 1777861)) (lf 974947) (lf 3539327)) (node (node (lf 3825541157) (lf 8559964867118130970636) (lf 3825541157) (lf 3825541157)) (lf 14698569875) (lf 141303956054201) (lf 8412526041208705155118))) (node (node (node (lf 13624369291) (lf 117661435084876) (lf 13624369291) (lf 13624369291)) (node (lf 11363716797751741415444) (lf 7674638249566820237332) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 9003056068993060733092) (lf 3326231)) (node (node (lf 2214797335) (lf 9298194966416557129828) (lf 2214797335) (lf 2214797335)) (node (lf 12819325087) (lf 855787294031331360) (lf 12819325087) (lf 12819325087)) (lf 1974509) (lf 3277149)) (node (node (lf 105014166282383) (lf 1022431475763118118) (lf 105014166282383) (lf 105014166282383)) (node (lf 14698504331) (lf 140751448539216) (lf 14698504331) (lf 14698504331)) (lf 1859763) (lf 15301640197)) (node (node (lf 11745452171) (lf 8560172032700990390284) (lf 11745452171) (lf 11745452171)) (lf 12618104419557713788998) (lf 2072701) (lf 131953073193006))) (node (node (node (lf 11678113930) (lf 1135024762163740750) (lf 11678113930) (lf 11678113930)) (node (lf 12819161239) (lf 693636812161368086) (lf 12819161239) (lf 12819161239)) (lf 66528037642341) (lf 3408175)) (node (node (lf 10671579283) (lf 1022424876948422668) (lf 10671579283) (lf 10671579283)) (node (lf 4765294659) (lf 1153049058693939232) (lf 4765294659) (lf 4765294659)) (lf 7449731119) (lf 3285391)) (node (node (lf 1318945) (lf 124809066807384) (lf 1318945) (lf 1318945)) (node (lf 1062963875027697860) (lf 1153030369411907652) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2007269) (lf 95668115193886)) (node (node (lf 1062952877562298508) (lf 675618015605342222) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 189121973370904) (lf 141304358953183) (lf 8855355988668131672116)))) (node (node (node (node (lf 1335443) (lf 8855464075059188760628) (lf 1335443) (lf 1335443)) (node (lf 8781442908838841073806) (lf 999900281875922958) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 68725718605901) (lf 3514795)) (node (node (lf 12013707411) (lf 9371972927815693402198) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 8560226081394077073430) (lf 32439015923739) (lf 32439015923739)) (lf 811083) (lf 3227973)) (node (node (lf 12684894357) (lf 1022424877619511318) (lf 12684894357) (lf 12684894357)) (node (lf 12027664488512300269574) (lf 122058408591408) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 141303419314353) (lf 3391869)) (node (node (lf 10846892702916925472774) (lf 140753059471464) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1728595) (lf 2039929) (lf 131951999451166))) (node (node (node (lf 1138699) (lf 126456320278586) (lf 1138699) (lf 1138699)) (node (lf 12148170915) (lf 140752387686414) (lf 12148170915) (lf 12148170915)) (lf 1859779) (lf 3244303)) (node (node (lf 1237015) (lf 138553766936676) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 999913476820959258) (lf 1564735) (lf 1564735)) (lf 1663147) (lf 3211609)) (node (node (lf 17044242358287) (lf 1022435873407041568) (lf 17044242358287) (lf 17044242358287)) (node (lf 1908953) (lf 999913478834225208) (lf 1908953) (lf 1908953)) (lf 811059) (lf 918833285130780679)) (node (node (lf 7046897705) (lf 7674566187574735667212) (lf 7046897705) (lf 7046897705)) (lf 16443449541) (lf 9445854497302812229816) (lf 9371783754641110941742))) (node (node (node (lf 1207006482650996740) (lf 131955086458956) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 9002857885867424759956) (lf 103364025876500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 108203214782563847118798918) (lf 3408159)) (node (node (lf 3825410069) (lf 9298276031209849946212) (lf 3825410069) (lf 3825410069)) (node (lf 12819226783) (lf 1044938478381236256) (lf 12819226783) (lf 12819226783)) (lf 2072813) (lf 3391845)) (node (node (lf 122606218076311) (lf 1022425978875985968) (lf 122606218076311) (lf 122606218076311)) (node (lf 44535388872717) (lf 17181409372) (lf 44535388872717) (lf 44535388872717)) (lf 8389599349) (lf 16107044869)) (node (node (lf 11879669901) (lf 8560262104693537964044) (lf 11879669901) (lf 11879669901)) (lf 135804653084887) (lf 1711436586065690716) (lf 9371972905825460846638))) (node (node (node (lf 2214731791) (lf 15435874382) (lf 2214731791) (lf 2214731791)) (node (lf 855785096216887446) (lf 7010483406417541988374) (lf 855785096216887446) (lf 855785096216887446)) (lf 136904835916005) (lf 3424565)) (node (node (lf 12550627475) (lf 124803965747212) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 6789194543922755797030) (lf 14161600707) (lf 14161600707)) (lf 17114718439) (lf 3457393)) (node (node (lf 1319070) (lf 124809469526084) (lf 1319070) (lf 1319070)) (node (lf 1062963875027648652) (lf 1153035867104346182) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8523817079) (lf 98966650126366)) (node (node (lf 26941189316623) (lf 693632414114856974) (lf 26941189316623) (lf 26941189316623)) (lf 1777879) (lf 9445881521099734106334) (lf 981883680853704756)))) (node (node (node (node (lf 106501) (lf 9372026952319524274228) (lf 106501) (lf 106501)) (node (lf 62125695688745) (lf 122058408312846) (lf 62125695688745) (lf 62125695688745)) (lf 140202699612319) (lf 3211529)) (node (node (lf 14161207443) (lf 125358956118106) (lf 14161207443) (lf 14161207443)) (node (lf 11585104749883086422042) (lf 1044917583902113814) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1958125) (lf 3375437)) (node (node (lf 87971266199692) (lf 1022418280818081818) (lf 87971266199692) (lf 87971266199692)) (node (lf 15503909063) (lf 1153029268558086192) (lf 15503909063) (lf 15503909063)) (lf 8892402629997261095088) (lf 3506557)) (node (node (lf 15503515811) (lf 6493893502061884063756) (lf 15503515811) (lf 15503515811)) (lf 1761491) (lf 13872496543863466033208) (lf 8855464062964560855070))) (node (node (node (lf 9597722763) (lf 139650460008506) (lf 9597722763) (lf 9597722763)) (node (lf 1466515) (lf 7674521155976508391444) (lf 1466515) (lf 1466515)) (lf 107598678076773038304280644) (lf 3195157)) (node (node (lf 84023517438318590189256710) (lf 138553901154406) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243487) (lf 1153049058291286042) (lf 4228243487) (lf 4228243487)) (lf 8389533805) (lf 3342681)) (node (node (lf 10551816850933027127310) (lf 1022418281489170468) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 6107537483) (lf 104466221858878) (lf 6107537483) (lf 6107537483)) (lf 2007267) (lf 12482723847)) (node (node (lf 3959775267) (lf 7231916387398939181068) (lf 3959775267) (lf 3959775267)) (lf 134154915823812) (lf 1024123) (lf 1144009971320078382))) (node (node (node (lf 1679501) (lf 8486529206778466173004) (lf 1679501) (lf 1679501)) (node (lf 12416606359) (lf 1153029266679037972) (lf 12416606359) (lf 12416606359)) (lf 9076870068535266394278) (lf 3244321)) (node (node (lf 5973155865) (lf 9298276032309361573990) (lf 5973155865) (lf 5973155865)) (node (lf 1144019321196232862) (lf 7674737335355692335136) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 8523751535) (lf 3424615)) (node (node (lf 105014031999119) (lf 140754334122032) (lf 105014031999119) (lf 105014031999119)) (node (lf 100344827939109294114947140) (lf 7674737351848366751806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8389566517) (lf 16912449543)) (node (node (lf 12685025421) (lf 7674512145478718750734) (lf 12685025421) (lf 12685025421)) (lf 122609976533143) (lf 1153060609606975676) (lf 8043618184630142189620))) (node (node (node (lf 3288473613) (lf 17046683726) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974287171734) (lf 1153009475603660822) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 136905372803301) (lf 3359035)) (node (node (lf 14698373275) (lf 1022405085873045518) (lf 14698373275) (lf 14698373275)) (node (lf 1459208065340948484) (lf 1153022670817132582) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 62129454063665) (lf 3359091)) (node (node (lf 11476967587) (lf 124807858061382) (lf 11476967587) (lf 11476967587)) (node (lf 100949364581849158054887438) (lf 1153049061244076102) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 8523800663) (lf 8855274911780210950174)) (node (node (lf 91277957943850287122169894) (lf 7010483402019495477262) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 51133398278171) (lf 9408965512754617893054) (lf 117659824472116))))) (node (node (node (node (node (lf 548871) (lf 9298140896832749518900) (lf 548871) (lf 548871)) (node (lf 105015240155303) (lf 846767998940528654) (lf 105015240155303) (lf 105015240155303)) (lf 12765696388194831515674) (lf 141304291885296)) (node (node (lf 1204243) (lf 9298140915524447191126) (lf 1204243) (lf 1204243)) (node (lf 8120639541) (lf 936852086653059094) (lf 8120639541) (lf 8120639541)) (lf 909421) (lf 3522875)) (node (node (lf 10805797013) (lf 1022431474152505358) (lf 10805797013) (lf 10805797013)) (node (lf 125907840311491) (lf 1044926379995136038) (lf 125907840311491) (lf 125907840311491)) (lf 13577312604388730732592) (lf 3252619)) (node (node (lf 12148056227) (lf 1130531063778312272) (lf 12148056227) (lf 12148056227)) (node (lf 62127843434573) (lf 1153049061915164752) (lf 62127843434573) (lf 62127843434573)) (lf 2040055) (lf 1080950779504345118))) (node (node (node (lf 188423) (lf 1080966172667134010) (lf 188423) (lf 188423)) (node (lf 11216124826914795094032) (lf 1153030365788028942) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 139652943790238) (lf 3178765)) (node (node (lf 1243006692703223812) (lf 139652607492186) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9224227823600260169882) (lf 7010483408616565243930) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1958115) (lf 3490127)) (node (node (lf 1302559) (lf 1022408385615937568) (lf 1302559) (lf 1302559)) (node (lf 1777863) (lf 140752387964976) (lf 1777863) (lf 1777863)) (lf 958563) (lf 3441023)) (node (node (lf 3825541159) (lf 1153002877862707212) (lf 3825541159) (lf 3825541159)) (lf 14430134467) (lf 141303956283577) (lf 810743595673223214))) (node (node (node (lf 11476787339) (lf 9298276008120105762874) (lf 11476787339) (lf 11476787339)) (node (lf 11363716797751741530148) (lf 1153009475469443092) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 128108474179749) (lf 3211543)) (node (node (lf 14429708439) (lf 138555109113976) (lf 14429708439) (lf 14429708439)) (node (lf 69823216705567) (lf 7674674284960909033504) (lf 69823216705567) (lf 69823216705567)) (lf 16175177957) (lf 3490139)) (node (node (lf 122606352326811) (lf 1022413883576811558) (lf 122606352326811) (lf 122606352326811)) (node (lf 14698520779) (lf 140750777450566) (lf 14698520779) (lf 14698520779)) (lf 2023603) (lf 638983)) (node (node (lf 1400971) (lf 1153025967607234572) (lf 1400971) (lf 1400971)) (lf 134154915709076) (lf 2089211) (lf 9298140893534214635566))) (node (node (node (lf 96217938911371) (lf 9150621000632472748108) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577405079) (lf 1153049057888632852) (lf 16577405079) (lf 16577405079)) (lf 62129454243941) (lf 3227943)) (node (node (lf 50031738740763) (lf 1022407284762116108) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926021652528) (lf 122056528855072) (lf 175926021652528) (lf 175926021652528)) (lf 7449927727) (lf 3391851)) (node (node (lf 8191075032088930599054) (lf 1044959920468590648) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912724033677) (lf 140750239793214) (lf 114912724033677) (lf 114912724033677)) (lf 16712114357) (lf 1144046255204073479)) (node (node (lf 1062952877965000868) (lf 846759202847375374) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 9076770979996205891734) (lf 14093884496544902529086) (lf 112162266251316)))) (node (node (node (node (lf 1204363) (lf 136351522422836) (lf 1204363) (lf 1204363)) (node (lf 105015105872015) (lf 1153018271159943182) (lf 105015105872015) (lf 105015105872015)) (lf 1126021967331803290) (lf 3195139)) (node (node (lf 1812127763) (lf 136353804124246) (lf 1812127763) (lf 1812127763)) (node (lf 16644513972) (lf 1153025968278323222) (lf 16644513972) (lf 16644513972)) (lf 909411) (lf 3522881)) (node (node (lf 12684845205) (lf 1022424877485293588) (lf 12684845205) (lf 12684845205)) (node (lf 15369609413) (lf 8560118009296671146032) (lf 15369609413) (lf 15369609413)) (lf 132507057856689) (lf 3187075)) (node (node (lf 125356406513826) (lf 1044959922616074328) (lf 125356406513826) (lf 125356406513826)) (lf 1513271052884082704) (lf 16577781975) (lf 119857371365406))) (node (node (node (lf 335879) (lf 119859250413626) (lf 335879) (lf 335879)) (node (lf 3959857203) (lf 122055320895502) (lf 3959857203) (lf 3959857203)) (lf 811075) (lf 3326221)) (node (node (lf 1220755) (lf 126459138850916) (lf 1220755) (lf 1220755)) (node (lf 1548469) (lf 140750106083354) (lf 1548469) (lf 1548469)) (lf 1859755) (lf 3473751)) (node (node (lf 18144022421519) (lf 1022424878290599968) (lf 18144022421519) (lf 18144022421519)) (node (lf 1908933) (lf 140750106329144) (lf 1908933) (lf 1908933)) (lf 974931) (lf 10603446277)) (node (node (lf 7046766629) (lf 1153003977374351372) (lf 7046766629) (lf 7046766629)) (lf 14564352197) (lf 136904835801273) (lf 8486313017503677579310))) (node (node (node (lf 7453250302387237781643) (lf 119860458373196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 1153018271562596372) (lf 99517816152213) (lf 99517816152213)) (lf 9003074083391570215076) (lf 3162395)) (node (node (lf 3825410071) (lf 9371981942711529554020) (lf 3825410071) (lf 3825410071)) (node (lf 17114325179) (lf 972880884343177248) (lf 17114325179) (lf 17114325179)) (lf 15906676941) (lf 3318163)) (node (node (lf 122606352326799) (lf 1022435873809694758) (lf 122606352326799) (lf 122606352326799)) (node (lf 981896882577490058) (lf 122060287737944) (lf 981896882577490058) (lf 981896882577490058)) (lf 1728691) (lf 15301640199)) (node (node (lf 12550758563) (lf 1153029266142167052) (lf 12550758563) (lf 12550758563)) (lf 12618104419007622332438) (lf 14020088513050675347548) (lf 136351119769646))) (node (node (node (lf 11678236815) (lf 14630469710) (lf 11678236815) (lf 11678236815)) (node (lf 16577454247) (lf 1153006177068728342) (lf 16577454247) (lf 16577454247)) (lf 66528037642281) (lf 3457327)) (node (node (lf 10671579275) (lf 1022425976460066828) (lf 10671579275) (lf 10671579275)) (node (lf 13356277955) (lf 1153018272636338212) (lf 13356277955) (lf 13356277955)) (lf 16175194343) (lf 3375473)) (node (node (lf 2214846489) (lf 127558584074344) (lf 2214846489) (lf 2214846489)) (node (lf 936861435992506508) (lf 8560226106682844512324) (lf 936861435992506508) (lf 936861435992506508)) (lf 16443547829) (lf 8855220868584682405918)) (node (node (lf 1062952877964951692) (lf 1153003977508569102) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 1549304248486510616) (lf 141304358756543) (lf 9150503893848021368884)))) (node (node (node (node (lf 1597587) (lf 9298185932829023305780) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651726) (lf 1153022669206519822) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 191321265094732) (lf 3547567)) (node (node (lf 14161191059) (lf 8855473100950141190230) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 1153035863883120662) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 811051) (lf 3260741)) (node (node (lf 12684894349) (lf 140754333909014) (lf 12684894349) (lf 12684894349)) (node (lf 12027736546106338197510) (lf 140750106263600) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 141303419117745) (lf 3416479)) (node (node (lf 10847144904496058220550) (lf 140754334580840) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 6107619411) (lf 66527500640313) (lf 136350046027806))) (node (node (node (lf 1006739467) (lf 131953878499386) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 1153049057485979662) (lf 12148170899) (lf 12148170899)) (lf 1859747) (lf 3260687)) (node (node (lf 47830836387863) (lf 139653278580836) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341807) (lf 1153035864151556122) (lf 4228341807) (lf 4228341807)) (lf 9224444023323630321834) (lf 3227993)) (node (node (lf 34636696870935) (lf 124805307924512) (lf 34636696870935) (lf 34636696870935)) (node (lf 1663051) (lf 1153035866164822072) (lf 1663051) (lf 1663051)) (lf 679987) (lf 1026919677798285319)) (node (node (lf 1400875) (lf 999887087601975308) (lf 1400875) (lf 1400875)) (lf 14564237461) (lf 9187586568371679461560) (lf 112161863598126))) (node (node (node (lf 1155211) (lf 136353133035596) (lf 1155211) (lf 1155211)) (node (lf 9002839869819446395028) (lf 1044938477575929876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 108203214782563847118798886) (lf 3490079)) (node (node (lf 5972893717) (lf 9372063007504822370404) (lf 5972893717) (lf 5972893717)) (node (lf 17114325167) (lf 140750106132512) (lf 17114325167) (lf 17114325167)) (lf 1941709) (lf 3424613)) (node (node (lf 105014032031887) (lf 1022431476434206768) (lf 105014032031887) (lf 105014032031887)) (node (lf 51132727140365) (lf 127558248530024) (lf 51132727140365) (lf 51132727140365)) (lf 8121131109) (lf 16107044871)) (node (node (lf 12684976293) (lf 140746884349964) (lf 12684976293) (lf 12684976293)) (lf 122610110881943) (lf 14020088513050675347548) (lf 9372026949020989390894))) (node (node (node (lf 3288473615) (lf 16107044942) (lf 3288473615) (lf 3288473615)) (node (lf 1107989974287270054) (lf 7674566193072293806102) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 136905372803303) (lf 3473717)) (node (node (lf 14698111123) (lf 1044959917515800588) (lf 14698111123) (lf 14698111123)) (node (lf 8338874188302428700867) (lf 8560081975002093977638) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16040911023) (lf 3482023)) (node (node (lf 1335331) (lf 140752723673156) (lf 1335331) (lf 1335331)) (node (lf 44535523139599) (lf 1153040265150922822) (lf 44535523139599) (lf 44535523139599)) (lf 8121147495) (lf 8855247890182446678046)) (node (node (lf 34637904994319) (lf 1153006176531857422) (lf 34637904994319) (lf 34637904994319)) (lf 16711885015) (lf 9445881521099734106302) (lf 12080234548)))) (node (node (node (node (lf 172037) (lf 9372080995515052818484) (lf 172037) (lf 172037)) (node (lf 7583703087) (lf 140750105985038) (lf 7583703087) (lf 7583703087)) (lf 140202699579551) (lf 3227913)) (node (node (lf 12013756563) (lf 126458467762266) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 140747555438614) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1941731) (lf 3457357)) (node (node (lf 103364831690900) (lf 1022424877887946778) (lf 103364831690900) (lf 103364831690900)) (node (lf 127008023044291) (lf 1153030368069730352) (lf 127008023044291) (lf 127008023044291)) (lf 9445818464107209818288) (lf 3539325)) (node (node (lf 15503581351) (lf 7674485122781442850828) (lf 15503581351) (lf 15503581351)) (lf 1794259) (lf 141303956300009) (lf 8855473070163815612446))) (node (node (node (lf 10403029131) (lf 8855464078357723643962) (lf 10403029131) (lf 10403029131)) (node (lf 12550824099) (lf 999881590580625428) (lf 12550824099) (lf 12550824099)) (lf 107598678076773038304280612) (lf 3227925)) (node (node (lf 10256777027746147745798) (lf 139653412798566) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8523341871) (lf 8560036935707285307424) (lf 8523341871) (lf 8523341871)) (lf 7584194637) (lf 3359067)) (node (node (lf 10551816850382935736334) (lf 1022425978070679588) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 5302214723) (lf 122058542907454) (lf 5302214723) (lf 5302214723)) (lf 2007251) (lf 1135009369000722439)) (node (node (lf 3959775243) (lf 1153018271025725452) (lf 3959775243) (lf 3959775243)) (lf 118761350267028) (lf 1040507) (lf 117659421818926))) (node (node (node (lf 1171471) (lf 8855464088253328293964) (lf 1171471) (lf 1171471)) (node (lf 12819308711) (lf 1153030366190682132) (lf 12819308711) (lf 12819308711)) (lf 8781695141208057757862) (lf 3277089)) (node (node (lf 1269787) (lf 9372063008604333998182) (lf 1269787) (lf 1269787)) (node (lf 4228325425) (lf 7969930276531855818784) (lf 4228325425) (lf 4228325425)) (lf 7584211023) (lf 3457383)) (node (node (lf 122606218043535) (lf 1022425979412856888) (lf 122606218043535) (lf 122606218043535)) (node (lf 100344827885064449117683724) (lf 999907981678657598) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7852564533) (lf 17046683653)) (node (node (lf 15906349233) (lf 999880490666328078) (lf 15906349233) (lf 15906349233)) (lf 135804653068439) (lf 1153060609606910140) (lf 102266661453876))) (node (node (node (lf 5435957261) (lf 1135033558256894030) (lf 5435957261) (lf 5435957261)) (node (lf 1107989973884518550) (lf 1153018271696814102) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 16175145189) (lf 3391803)) (node (node (lf 102815008776339) (lf 1022407284896333838) (lf 102815008776339) (lf 102815008776339)) (node (lf 1459221259480481796) (lf 1044938478783889446) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13577312605488510992464) (lf 3391859)) (node (node (lf 12013838499) (lf 1044959921408114758) (lf 12013838499) (lf 12013838499)) (node (lf 12322920481182758551566) (lf 1153040265822011472) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 7986798679) (lf 9371783745845017919518)) (node (node (lf 91277957943850287122169870) (lf 7674566188674247294990) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 12765696388745191374922) (lf 141304359002361) (lf 9298122882434240004148))))) (node (node (node (node (node (lf 155659) (lf 125356405981236) (lf 155659) (lf 155659)) (node (lf 97318524477583) (lf 7305658328797149446158) (lf 97318524477583) (lf 97318524477583)) (lf 122610245001371) (lf 141304291852528)) (node (node (lf 1543675923) (lf 125358687682646) (lf 1543675923) (lf 1543675923)) (node (lf 8120639513) (lf 103364160094230) (lf 8120639513) (lf 8120639513)) (lf 893027) (lf 3350935)) (node (node (lf 10805797005) (lf 1022435872199081998) (lf 10805797005) (lf 10805797005)) (node (lf 15369543875) (lf 140748629180454) (lf 15369543875) (lf 15369543875)) (lf 132507192074417) (lf 3408249)) (node (node (lf 15369281699) (lf 140752723771472) (lf 15369281699) (lf 15369281699)) (node (lf 62127843434513) (lf 17181687900) (lf 62127843434513) (lf 62127843434513)) (lf 17114783975) (lf 1116979577060179998))) (node (node (node (lf 319495) (lf 1135009369000886330) (lf 319495) (lf 319495)) (node (lf 16174686383) (lf 999913476015652878) (lf 16174686383) (lf 16174686383)) (lf 139652943757470) (lf 3195149)) (node (node (lf 10182836929063844724740) (lf 9298194960918998990938) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685107381) (lf 720660608948895770) (lf 12685107381) (lf 12685107381)) (lf 1958091) (lf 3244369)) (node (node (lf 18144022454295) (lf 1022413883174158368) (lf 18144022454295) (lf 18144022454295)) (node (lf 1908935) (lf 1153049059767681072) (lf 1908935) (lf 1908935)) (lf 958547) (lf 3473791)) (node (node (lf 7046766631) (lf 7305586270103599759372) (lf 7046766631) (lf 7046766631)) (lf 14430134419) (lf 136905641238713) (lf 8043591159733843034158))) (node (node (node (lf 13624270987) (lf 9372080998813587701818) (lf 13624270987) (lf 13624270987)) (node (lf 11363716797751741530132) (lf 1153011674492731412) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 9003074085041039229124) (lf 3227927)) (node (node (lf 117658348609682) (lf 139654620758136) (lf 117658348609682) (lf 117658348609682)) (node (lf 69823216607263) (lf 999900283083882528) (lf 69823216607263) (lf 69823216607263)) (lf 16980517101) (lf 3539291)) (node (node (lf 88521357582479) (lf 1022418281623388198) (lf 88521357582479) (lf 88521357582479)) (node (lf 13758980235) (lf 122059750867024) (lf 13758980235) (lf 13758980235)) (lf 2056403) (lf 14630469637)) (node (node (lf 11745452195) (lf 7674728317161321299980) (lf 11745452195) (lf 11745452195)) (lf 1761367) (lf 2056411) (lf 125356003328046))) (node (node (node (lf 95668115988618) (lf 9372026965513663807564) (lf 95668115988618) (lf 95668115988618)) (node (lf 12819259543) (lf 5903651740395191353366) (lf 12819259543) (lf 12819259543)) (lf 66527500755045) (lf 3309863)) (node (node (lf 50031738707987) (lf 1022408384273760268) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926021652512) (lf 140748226527264) (lf 175926021652512) (lf 175926021652512)) (lf 8523735119) (lf 3457387)) (node (node (lf 8191210140627843104918) (lf 140752723574840) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 130306155323533) (lf 140752388079678) (lf 130306155323533) (lf 130306155323533)) (lf 2072821) (lf 6862972508620426952734)) (node (node (lf 1062946280492531852) (lf 7010438366023221690382) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 9076798002144061472918) (lf 1720444884832141374) (lf 8412634130898297126964)))) (node (node (node (node (lf 1335435) (lf 138550545711156) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 7010591488410552565774) (lf 131403384938639) (lf 131403384938639)) (lf 1126020317460381850) (lf 3260675)) (node (node (lf 10134659219) (lf 138552827412566) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 7969930271034297679894) (lf 1531963) (lf 1531963)) (lf 909387) (lf 3547567)) (node (node (lf 12684845197) (lf 140754333892628) (lf 12684845197) (lf 12684845197)) (node (lf 1630279) (lf 1153022671488221232) (lf 1630279) (lf 1630279)) (lf 141303419347153) (lf 3219847)) (node (node (lf 1368103) (lf 140752723837016) (lf 1368103) (lf 1368103)) (lf 16174948557) (lf 2023655) (lf 125354929586206))) (node (node (node (lf 139269) (lf 9298140900131284402234) (lf 139269) (lf 139269)) (node (lf 1482931) (lf 140747018567694) (lf 1482931) (lf 1482931)) (lf 1876195) (lf 3162383)) (node (node (lf 12147925139) (lf 131956697071716) (lf 12147925139) (lf 12147925139)) (node (lf 16980091061) (lf 7674701303260138422298) (lf 16980091061) (lf 16980091061)) (lf 2056395) (lf 3490135)) (node (node (lf 34636831121431) (lf 1022425977802244128) (lf 34636831121431) (lf 34636831121431)) (node (lf 1777873) (lf 7674701319752812838968) (lf 1777873) (lf 1777873)) (lf 974899) (lf 10603446279)) (node (node (lf 3825606697) (lf 1153006176397639692) (lf 3825606697) (lf 3825606697)) (lf 14564352149) (lf 9445854497302812360920) (lf 9297969756748374245422))) (node (node (node (lf 1206973497100812292) (lf 125358016593996) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103916265447573) (lf 1153022669609173012) (lf 103916265447573) (lf 103916265447573)) (lf 1892455) (lf 3195163)) (node (node (lf 5972893719) (lf 9298240002412830916708) (lf 5972893719) (lf 5972893719)) (node (lf 105015911243935) (lf 103364831182880) (lf 105015911243935) (lf 105015911243935)) (lf 1941733) (lf 3514795)) (node (node (lf 122608365609119) (lf 1044959919260631078) (lf 122608365609119) (lf 122608365609119)) (node (lf 1679437) (lf 140751985410136) (lf 1679437) (lf 1679437)) (lf 9224480056518695862450) (lf 15435874309)) (node (node (lf 12550758539) (lf 8560226075896518934540) (lf 12550758539) (lf 12550758539)) (lf 122610110882003) (lf 1711436586065756268) (lf 138550143057966))) (node (node (node (lf 95668115988618) (lf 1135026961187029070) (lf 95668115988618) (lf 95668115988618)) (node (lf 16577454231) (lf 6789122477532624715798) (lf 16577454231) (lf 16577454231)) (lf 13282196226605860028456) (lf 3260721)) (node (node (lf 12550660251) (lf 1022431474018287628) (lf 12550660251) (lf 12550660251)) (node (lf 13624713411) (lf 140750106165284) (lf 13624713411) (lf 13624713411)) (lf 17114734831) (lf 3408241)) (node (node (lf 2214846481) (lf 17181925564) (lf 2214846481) (lf 2214846481)) (node (lf 1062963875027697804) (lf 1153035866970128452) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2007221) (lf 9371729702649489375262)) (node (node (lf 1433647) (lf 5903651735997144842254) (lf 1433647) (lf 1433647)) (lf 1549304248486510616) (lf 140204310257855) (lf 9298077846437966217268)))) (node (node (node (node (lf 1597603) (lf 9371972909123995729972) (lf 1597603) (lf 1597603)) (node (lf 8781505959233624260750) (lf 855787292823371790) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 140202699612375) (lf 3383707)) (node (node (lf 10403111059) (lf 9298194958719975735382) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909018) (lf 8560262110191096102934) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 614443) (lf 3342661)) (node (node (lf 12684796045) (lf 1022405086678351898) (lf 12684796045) (lf 12684796045)) (node (lf 12027736550504384708614) (lf 7674701315354766327856) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9445818464107210014928) (lf 3441021)) (node (node (lf 11745419427) (lf 5534662810227242549260) (lf 11745419427) (lf 11745419427)) (lf 5839151171) (lf 13872496543863466164312) (lf 138549069316126))) (node (node (node (lf 1812045835) (lf 136351925076026) (lf 1812045835) (lf 1812045835)) (node (lf 1532083) (lf 5903633724897170210836) (lf 1532083) (lf 1532083)) (lf 1876069) (lf 3326223)) (node (node (lf 47830836371475) (lf 131956831289446) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228341791) (lf 140747823874074) (lf 4228341791) (lf 4228341791)) (lf 1941613) (lf 3277145)) (node (node (lf 34636696870927) (lf 1044959918857977888) (lf 34636696870927) (lf 34636696870927)) (node (lf 5302231115) (lf 140752388030520) (lf 5302231115) (lf 5302231115)) (lf 111830139851395718072385586) (lf 1116991671687872519)) (node (node (lf 3154468899) (lf 1153009474932572172) (lf 3154468899) (lf 3154468899)) (lf 16443449493) (lf 9445854497302006923448) (lf 11677581358))) (node (node (node (lf 13758472331) (lf 138552156323916) (lf 13758472331) (lf 13758472331)) (node (lf 9002857884217955877012) (lf 140750106034196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 108203214782563297027211302) (lf 3178785)) (node (node (lf 3825475609) (lf 9298240003512342544486) (lf 3825475609) (lf 3825475609)) (node (lf 17114325151) (lf 7674701306558673305632) (lf 17114325151) (lf 17114325151)) (lf 1957999) (lf 3457381)) (node (node (lf 122606218076303) (lf 1044959919931719728) (lf 122606218076303) (lf 122606218076303)) (node (lf 51132458639373) (lf 17181687996) (lf 51132458639373) (lf 51132458639373)) (lf 8121131061) (lf 16643981317)) (node (node (lf 12685025445) (lf 140752387670028) (lf 12685025445) (lf 12685025445)) (lf 119311441649815) (lf 1153060609606975724) (lf 9298276001523035996206))) (node (node (node (lf 5435957263) (lf 16643981390) (lf 5435957263) (lf 5435957263)) (node (lf 1107989974287270038) (lf 720658409925640214) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 16175145191) (lf 3522869)) (node (node (lf 12550627467) (lf 1022399588314824718) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 1153018272770555942) (lf 1613893) (lf 1613893)) (lf 17114718383) (lf 3506545)) (node (node (lf 2617548835) (lf 1022431477910601798) (lf 2617548835) (lf 2617548835)) (node (lf 44535523106831) (lf 140750776664134) (lf 44535523106831) (lf 44535523106831)) (lf 8121147479) (lf 837756397344473118)) (node (node (lf 34637770711055) (lf 6493974567954688507918) (lf 34637770711055) (lf 34637770711055)) (lf 2040025) (lf 9445881521099733975230) (lf 1135006070466002996)))) (node (node (node (node (lf 303109) (lf 112162668904506) (lf 303109) (lf 303109)) (node (lf 62125695688721) (lf 999903580410855438) (lf 62125695688721) (lf 62125695688721)) (lf 139652943790294) (lf 3260681)) (node (node (lf 14161240211) (lf 131956025983066) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029098) (lf 1044957169407819798) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 2056429) (lf 3359055)) (node (node (lf 103364831690892) (lf 1022435873004388378) (lf 103364831690892) (lf 103364831690892)) (node (lf 126458200121538) (lf 1153035865627951152) (lf 126458200121538) (lf 126458200121538)) (lf 9445818464106941382832) (lf 3359103)) (node (node (lf 126455515504802) (lf 1152999579327774732) (lf 126455515504802) (lf 126455515504802)) (lf 1728707) (lf 141303956299961) (lf 9150620975343705309214))) (node (node (node (lf 11476770955) (lf 9298185936127558189114) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 6789122476433113088020) (lf 12550824083) (lf 12550824083)) (lf 107598382910851810972958756) (lf 3277077)) (node (node (lf 10256777031044749778950) (lf 136355548954736) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8523341855) (lf 7674638256163890004000) (lf 8523341855) (lf 8523341855)) (lf 8389501029) (lf 3391835)) (node (node (lf 88521357615255) (lf 1022431475628900388) (lf 88521357615255) (lf 88521357615255)) (node (lf 6107553867) (lf 140750240579646) (lf 6107553867) (lf 6107553867)) (lf 2007219) (lf 13690830853)) (node (node (lf 1433771) (lf 7231952416195958210572) (lf 1433771) (lf 1433771)) (lf 134154915823764) (lf 1007707) (lf 8855401021365870575662))) (node (node (node (lf 43433863667727) (lf 9150611993433217990732) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819308695) (lf 7969930269934786052116) (lf 12819308695) (lf 12819308695)) (lf 9076843046387410583718) (lf 3195173)) (node (node (lf 32437673615379) (lf 9372081023002843512934) (lf 32437673615379) (lf 32437673615379)) (node (lf 4228325409) (lf 999913477223612448) (lf 4228325409) (lf 4228325409)) (lf 7584210991) (lf 3506535)) (node (node (lf 122608365592727) (lf 1022431476971077688) (lf 122608365592727) (lf 122608365592727)) (node (lf 100344827939109294114947084) (lf 1153030369009254462) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980582645) (lf 17046683655)) (node (node (lf 15906250893) (lf 1153002877996924942) (lf 15906250893) (lf 15906250893)) (lf 9076798002144061571270) (lf 1139548161054703804) (lf 8855274923874838855732))) (node (node (node (lf 3288604689) (lf 1135043453861691470) (lf 3288604689) (lf 3288604689)) (node (lf 1515577) (lf 999900282412793878) (lf 1515577) (lf 1515577)) (lf 16712016101) (lf 3440955)) (node (node (lf 102815008776331) (lf 1022418280012775438) (lf 102815008776331) (lf 102815008776331)) (node (lf 1614019) (lf 140750106181670) (lf 1614019) (lf 1614019)) (lf 13577312605488510992432) (lf 3424627)) (node (node (lf 8338730055520019054755) (lf 140752723689542) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12322920481182758518798) (lf 1044949469739319376) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 17114800375) (lf 112160789856286)) (node (node (lf 91277957943850287122137102) (lf 720654011879129102) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 12765696388745191374874) (lf 141304358969585) (lf 119858847760436))))))
set_option maxRecDepth 524288 in
private def p21268 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31a62628c6898af171c62b460b8c16002a656c6a7071932ae03380451953011c25a4ca7946a04a455d43a5874a0e9c00c4ca5895a12ac0268c1699472b54650cb2d05c62c5264fc53b0a8216ba64ec04700d111d6218819d08e920be2df85c1105d22ae2df85bd11552efe21a84ad031a079a44bc5790af6225a223c561177e111a64dc5830ac60fd42d945b983860aac08381e88b6f16dc29c85b8954f0c9419582f494ef158c1ce854e93ff2a9c53b813313fd32662b183f70b5d185e2dd8616992f06e416184e90bcb16ec2f24c958ab212fc2e7c5bb0b9d2fbe2bf8c86975b2bbc52b8243165917462dd85d08d4706e45d6447588ea160464141d183a212d22f2c5cf17de179233dc6f50d45185e30b867a99271c7430a82e4985f16ec61785ce992308b41224c8f83ce12cc1b84c8d89521472645c66d0d0119a63908668991306844a74c79806231e40294c8789de17d2642c4a903cd320e276845a98ef2f3c3444c69885e158423d84468daf1bd436b461d8e0a1874018438b871631a401842558ab212fc2148255030231dc21e4c818daa1c2c38b4c7f840a067a358c6b10c871c3432146fd8e2a1bf429b461f8c3e00c2229c17108a6191a63ec6b30c771c3c31d4c7b8826216263ccc6f0c3531de36a870b0e2e173a5f3c0870175189e5f3862698e30ae46384c758aba1bfe38586ff0a6d1ad638286b498e7195c317c70d0c5d1ab635a84538e0a196a1e5c57d07961ab42294c71856a1f62637c70f0c4d187e30f80a50dd618fa636c3f117db00c45f686b698d331a430e4c6b81b20fc41c686b518d31c143534b99844e13c410a46858b862e621e2c2990d0a10121dec3bd0a7a0f12633cc57081e12d41d583a918cb0714179c1c100310bb617982ed0775318e11f823d18391a16342868f0d8d302e2e2858709e617d22b3c5c30acd1aae38586aa8dc7126427e8c0b0dc51b9626e838509321b941bc46a58d9e1a9238fc68f0d091b7637a86dc8bcb1c7c33d85bd0bca14bc14a4c61979e1c4262fc4ff043208425e9c5c1056e039462d8297092e2f4a62ec5c101ca100262dc2b717391a7e390869e97f310ac5fc4c598af213842f14c57895615242074c558622114a629c3db04f92e5e02d811e972b0d145ca4b938b922e4c1518b97047a08fc610464d8e1a1932628cbed00612e4e2e484b3039a073c5c946e58dca1c5435046798d9a19e2627c4db0bc51b9e3738498989b13bc2f94c4b873a10225e2c0fb178931262c485f2983f16ec2bd85e68e2717242a6823d047e307c20846118c221c4a623c3850a012f162e48bc4988b08dc6004ba58b922e92604c5bf0676130c60446178c2e1c442e74c43839212d2620c30d06d530fe0778c329877135461d4c3d83860aac61dc05b03d11af639086bc8bd316f42f44c3989ce17a261bc05f143d30d61cd83e298330b2c2e48c189867172411b82cb054130c61cf83a100310f9e5f7866887c30f9c2a183e0985f2ff4616c5bd0af213842f244578856115a615c2d50be930a62188435033d309e30b86e309311b1624c87110e421b8a309c6130d89173626184130b7a30942e6868d8e22185c35e871f0d19309619f84e70b7a148c29385e3179a0ff2611c7150d7d30861a58c1f8692006260ec347068600625e6cbcd0d7d306e36d8724983308dc1524c17886610d400c4c158af6178a34ec6f50d39304e27f8c118e261c543774c0f97361bb2606c39b07c9302e39086ec98131c8c30886bf0e3e185c38884130b9a149c1fe4c0789b630162de85e497e708dc2e482cb03922fca601c2cb038608dc2e48bf298031644062827697ff016c0f34bfd97de1c7a36dc70b0db52fee0dc81fa97472e8c24c4bf98622115a356c6dd0dea1ab25fbc05b03d5178e2de85e28acf159c2eb4bf5837208740fd4bf381de0a925f8c6bd17df1c84388466d8dea19b25f6c6eb0c3d2fae0bc818c97d318ec5f3c70f0cb102561d1840a81270254049854e97cb08c414f4be38b22031a5f0c22f04ed2e3e2c78b8e97bf15bc12942f185e20c84191836a97bb17240e184b4957b068c0d88abc97b706fc26a8bd9868a12d25ebcaeb09f62b8a32fc70f0cbd2f562dd83ff08020a5c35e85290c2e1c442ea43ff8b7619ec34186170c261c4436283ff0802149c24485d482770b0402f813a97a714d42014bd197a2175438886170cf61bec14a84950a6d2f46243848b0a6e0a5437f870b0cfd2f3e390867a979b18443914b91972210425e5c5671795177e2e185de9797134c158c5c30562177a5e4c42f088d2f1e2c8854e978b0e742054bc38b8e0d142074bc181620472346c5bd09ce0cfc2f1852d07f9185630a868c977f0cac2d74bbd83162eee217830d08992ee62e481c305452ede0e18bb58b9208dc14f4baf8b7a2ed233ec5bd175e185c3888ba90cfa18443918bb58bce17a429184850b9d2ea614b852917512ece3918bb18e2a19f25d7c5bd0cf61c7c14b852f0bcd2eb611682949757134c2b385d897530a6424585ce974f16f435e86bf0c2e184438887230b9a12142f14ba583860aac11b82a297471c543724ba18aa6130c2e74b9f8aae0a142cd4b9d8b7e039414c4b9b8e421c7a5ccc5670bbd2e5e207854d05452e561ce840e9727103c5c8c3a9075600625c7c43109ea067423042f185e20c7a5c6c58b0bf5) (ReplayFast.packedGroup 6 0xb642fc4d8b8936129c1b74d1989aa34626c4c58b0bed361e5e78d858d120b9a609c4bb1825360e25d8d818ab6173a1d9c58f09ea067422d427b86c60d9c25a427384f6151413942898b2a0a221d6c3ad0766153a6bfc4d506e135f6052863d0c65027604e854e9af7021c0524d7982fa06326bbc443031935d60538007009d198633081829ae7099412d854e84d309a42a74d719a6e02926b7c089014935ae01a8d6a9adb029c6a080ba9a9b35343194d6b80c618c463780509ad300ec0344d678a96150413c4d658a5614cc6b1cc051ac32ecc14a4c13982617526afc58504e935761d183e29ab715bc61883c09ab3320421d452f8a5e0a526abc08d0171355603a8073157d354e127828c9aa300e40314d4f810201dc4fb4d4d8c8e02e24c6c1bf042525e62c78460929b25e44a684511319352e0dc81fc9a9315e46168cbf0daa1c926a3c30f079935162e48237178d34d611b8d349a87029c6a0c63b0c8934fe2748c0493f704cc4fd4d3d8ce6091a69dc1ad18a134e62a985d09a6f18ac31f4d35859207241524d338ae6179a690c5851a4134c60ce827c9a5f130c2e94d2d812e031a2ecc28b0bb134ae394871b0bd2179c24285230ba9316e0dc8c5a9a5308dc2a74d218aca3482693c56f0a9d349624b829c99670b1c27485e88bb308bc65945698ad21762374c58b09ee1ba2691c239033d348614585b29a3f06fc0f44d1d837e085268dc56d0a9d34660df84b485430aa41504d1781622f7a68ac33f09d60e02689c4c310a534462bf85f69723130c5c84d0f83161122150c23105412ef62b58bbc9a1b017c27581fc9a1718843884d098c3a18ca683c4b303d1341619f805f09d60df2681c56f01620efa680c497080910065f8840099ff0c0c1dd42538462094a67ec2bf18712ee61558bb899f72ff460f4cf98c76186267bc18b099e113267ac0fb172533ce1a28ce299e31b5433f4cef856e3342676c4bf0ab217525f2c1c317c933ae0e681cf186133a60c281e499cf0d146254ba78ab62e9a672c58709e617ca671c4d500b60dba5d3cba707fa122424785d517fa178a670c2bf0bcd337e24285e299bb2e6c1fe848f0bc5336e23185ae99b3118c18784588b2f0fa42cb4cd7873a0eea66acbfd0b9d334e1168cd0996f32dc199860a99a3173c6308296999f13cc2c3832506661162666c39b0775332e0938a8c9993025c5f14cc798460ff2018c2fb0d0e00c2662c5550875111e23f84469987158c1fb85b2998318443834cbf8aaa119c2cc429f83920a7a65ecb91080132ee11682969973010c037460b899a182a65bc39d061a0eea65ac60d0c6132ce2b2825298f302f4321860e98d715ac5e44c41899a3102633c04300d1315627b8c2b8afe17ca5fbc4f70bf12f9e26185d48e1b13343864bd189a2159a5dfc5531753130c2098a7717232fc42ea4a77872a104c390c33b07f91c56500812f13d91c3e19f83fc8e1b15ac305c30d179102de0dc829c816b02d405b860b0c1d1c2e00d8c7884ab16ec12a47098b8e319a1e2c5c107891b9619b86e48e0b16ec5e84703885e2efa1e5c42b07951c062e38b908df716ec5d44447885e111a37ac08118d51bce2be8c548dd7171c53b46e98b8a30aa351c5c10d451b4e0128be68d9f13545fb42998b820a6221dc4290875060e00f818285f7008417d42fd80420bf2027c01b009d014600d805080a7006c02940bd804a02f205dc025017502fe01280be8173009405c40a7803a029a030c02300c1018e0118062832b009c0ca4193804e064a055c01d015502a600e80a8814b0074052431580520c5218bc029062d0c4e01483128bcf16f42f344558856115234ac7150da51886390862080171bac00546938dd61a52330c6eb0cc118ae375862a8cdf1bac33746358dd618d2347c7050d25199638286648c8f1c14323463d8e0a18f233bc68f0ced1abe36786ae8cab1b3c32a46e78dea1b9a370c6f50de51b5638587088ce71c2c33946978e161b52343c6870d2d1aee34386ba8d531a1c35446998d0e1a62366c6cd0dc1199e36686668c1b1c3c30646918e1e1a42327c70f0c9d182e386860a8cc71c3433145378e0614da311c7010a6d188637d853689331ba424c40318c4600c230dc6210061186630d80308c1f1864018400b8c1e002a306c60d001532c616280e5052e14d42de8299092e14bc2488c050d7f1c8c38a86bf080930e62de8c38852b170414a429d8b820a7214bc5c1052d0a6e2e0829a8bab16ec2ea45d38b76174a5d0c5bb174110062df8400880b16fc20243fd8b7e0ff2201c5bf080510f6214843c887f10a421f444188521102553c433154d2fbe2e28bee990f17146434c838862320a61ec4d518792e660df8b98989b17146264c498b8a31225d5c5c3175532be2738c14812b171c04a4be58b922f922fbc5c50bed17d62e285f48bf317142fc45f38b8a17ca2fdc5c50bf52e362e28b8c881b171c206440b8b8e102a152c5c9054910462e384108813171c204440f8b8e103a625c5c71895176e2e185da82ff10d40bf42f588660bd2230c43108c111262178448889710bc225445f8862117a22ec43108b9116e218845a88b310c422c429f8b920a7a150c5c905410a8e2e482a2889b10bc22645dd8b8617722ecc5c30bb1175e2e185d6905f16ec41748ab8b7622aa5cac5c71729)) (q (ReplayFast.packedGroup 6 0x360463086a2816b009405a44578856115a70fc0d90ccd37be0658dee832b069c0ca4dcf81a2373a305c56b0c151b9625e86e49c2712ec70f4453811a114a702c0771c09379e2b98e129ad701dc6b54db580f2379a343c0cb0d0d35962738db4891b12346b24cb78ad632da381c49d0e05356e2c48e3480c701dc0314d1b885e346a356c0cf0d5932fe2ba8cbe815f02bc6ad4d0f893a343a379c4e30de5355603b8d549a9f020c6a746d381921b4a015c023005536562c38d9499ef15b467b4e3f843a31da509c12d142538f610e8c931b0538ee1668bb49c5308d47144db9983a318c07982a2860b155c6dc42f380b610bc1a2870906e212d407a80f9060a0bca63bc2b518ee377268fc2271a3d38e638f871d0ba1389e2bf8e268ad32f3c14a42af855e15a271bc4850916358a71ac4f31b2a0f6c2304c53971e067462943b187620ee42a74e33804a033c30e4e318ac21122022c06b008a32a2107c1cb041e32a2717c15718cd1a3e265851a85f7036c2ca83f0800b0084347861d000a0bea365c62b0d9538b60948dc88093012c02484b49c5715ac7054e2984660062338c22d1bba19c412346938d260bea713c5ff1899389627b82d90be9388e1428c95198232fa710cbb917ba03dc0798c1686b70cdc1ad4c119822140270fc21d09fd387626f81fc88e711cc1d94e1b8f0610744344e198e5617a214fc237053d369625c8da49c2f0e8c20b84089c2b14fc13b4e138aa61482708c49b0bf5383e27684589c1b106c2fb4941810e25026bdc0c91af50fbe62886b707dd382e2628448813f158c34c409d813e0272704c355006a38225ddc4cd1775382603880509c0f08ec050419382ee064a313c62700a1018e01c80629ad70d546b54e05826e018a701c14902e538060ae8d689bff314432e81709bfb13e41c84687824e05c20f6c3530d0e377a0f1c1e3094607b26adc00d0026356a349c69307d50bf617582fc9bf71cdc0c644438ade110a68dc22f1a3537e60a681729bef18f40524ddf80fa377a6fac03700a1114e065812708a602ea6f9c39d081d25060648940827f04fc6964df1828a05ca137c26704de153a4a0c0a50c72190c4a04bef8bfe2fba6f7c0871b9d37b6047815b018d098613082590a9d379e63786911bcd37ae1ce840a9bd30ebc1db8d729bcf0d5c17d800900a137960a98de48dfb0d5c02844578dfa1b6422b404181a235ba01fc03f008212d26f2c3d51a59378e0fb806080c70ddc031461f803a187a6f0c01d01aa187a0aac1551971377e1a980509bbb0ad4351420b8aa6173a101c203041612d26edc1531a591ab61e480ba8ccf05c435683ea8887110c5f5461b87aa031a0cac02708a2186c33381949bb3007c06780251a75375e065808d024e114c05c4dd5811231f606a80a518fa0faa6e9c3d91ba3026c0634011863e00440354045808a080c0354dcf82e22fa40524dcd840e067c007806a9b9700846284dc9807201826e3c043182d343e2568d0e9aeb01340328228920b01cc4824d0f8eaa07aa661c4fb12610ac6269853b056132260648941810e02e249cc939191225025f6c63f01492f8e03c8a2b806e013a511c14d042d24e60d681a71271282630e86190c5218ec6ba4a0384a21d524a7c03b00d50d860138361129d263e03c803713151ac605d86b107d5262e02786278c4e05c24b3c9630b2a262a4abc957115a11ac45b495788ce11a44574671979e19c23f3c993131e16544b34761850a1f9a3aac42f086a06323a8c72317620a5a260c96505c6255a1b0c42f08621d343a884650ea90ce6113851885f3130417c833906c11cd6363871f052d19e607c80f50031190626d857318090a262b68d0e8057009401589ec84e32fb41f5402b8056009c504827104c628540138a09005228941908a230cf215ac5f58a03064e28d4320843914561cd41db82888cf300a45128321142a009c5048325064e330c515867917d61cde2678bc88cf328d45118a0308961d82320c56b0ac61d842ca8a230e6e0ee4144c24313bd00ae0588029144a0c9c51a8325145609040138a09000600ac01689df014e190433c8263051228523b0c59508721d82349c6930d6d09a65f182688f57156c2ac87aa9b8b13540f547138b3e16942a74701868a10320e7c54d0e25073625981cd039e1c026e1c3950809194631a86509a4f0e6c693452199aa178a28fc5210936147a379c42b0de527e609c89f89b832fc42014ad78baa2fc43874ac5882e17ea55fcabf15ae0b745624dbf8e321b8427e471388220d2c3894dbd8b0a34a62e48d28977715ac5dd4dbb980a124414a4db9850a32426dbc285045a1bf438385989b6b0c4465787270cf60de26d9c0e5197531de63b82e49b6317142c58daf845e153a6d6c30d18d12ef626a8bbc9b57062c26781e49b531a54377460b861a182c19983bc9b4f0e746814da588ca10ea6d1c5430b69368605885d89b3f0c341e14d9d87462f0a687c4cf1a1d366e16b80c69ad704cc6b54699813602642a746378d3218da331c4f50421183e331860e87af0f5c0634373810e029a1b6c37309420db211ec23d039a0a8a6ccc4cf0891198e32186630172064c09281ef00cd365e34c864a9b2b13cc2fd468785f61a1c3164d938b160b5c2fb4d918c6231bc0274d8f873a03c42054d8d8a72150c1df45f989ee) (q (ReplayFast.packedGroup 6 0xa142ab85989e7f16142da4f3d81e22e52774c2d71dd1178e2b985e29e772f2c3014f39843a0ba279bc6110ba53cd61cd83f507c53cce2bf85fa9e6300d40304db982ee0652598c2e11661318e26486030a310b3e26482cf0a96318c62146cf89aa070c15586cf00b60c340c38db906e13cbe2b7825684a70aa4058856f04a51c3e1ca870e9e5b028c1e14f2b8dc21a02794c0870c3d36ae0df8227055a36aa263c4c70d093c9e24585ce99630b146584ec38b7e3b0a621c5c918852a262e38a889c0b00e4702458d8af6163207ec4ad01f9218625d8860833708e40cd460f804e183a756c0d10c3d1b061138ea28acf134c2b345878b0e3ab224ac6c10d8e1bfc38f849505353c962438d809e47136427e4d6d810e35b2790c1b90529073e25e81ce9e3f03c45cb468f844e1a3a692cbb11846349274ac56b0e6d288e0a78a228673132c27883388b2f15ac386830d08c6165c1dd46b1819e1ac21aec4fd1d2a0d72692cd2508090fee1fd86fe9e3b129c1b84f1b8b8213a40dc86e6848b091433f43e987d20eea78cc32b07853c5e17b83c2855f134c1574e43855a1eba658ccb11766390a78acc05185a139c43e4f13837e13c411382109e231c7c39586830c260e54602848f08093c3e23486f28b1b139c602445d89da117218dc4770b1a13b418d84588f0b136c273878482d303b403281689e1b015c1a3836e9a2b017c68a4f0b9c6e3352784c29518c21752783c38510d93c1671a8772848b19cc12244d189a2177a77fc4db09ce21d269ecd3d0e2d336619b84fd19b20de260ac1b91dfd2f365e68c149e0708b42b98d63858613a40dc8d629e03017410b4eff89d60cdc6134d51867e354277ec4210bed3bee25481e89df30e0c1be4ef7898a2f2277ac4cb03cd36ee5cd8bcf1b7539760cb8e5c9de7139c2f14ef1899607a273ac42b1ce93bbe1618d3e9ddb11ac4564eeb89de0bca685c22d1a163602774c58b1da53b9e1608e349dcb215c43c838511813b6676c87e49dc708dc770c0fb17713b7e20b8bd89ce708e47394ed781e23b5a76ec2b90cf93b6e70b84a718913b6640583850fe93b5e20c80949da717dc76985fa9dab0e8c20b8410958b16245624ed389de1822723c2d31c8d16f62618e34891b16f42464e5585a63952768c0fb1a693b3e26d84bb19a92f6e2e384f117b5123624685370dfe1c7c3928dba891b12542464ec99d9220ec766c2bd0f6138e671c86a2988713c46214e4589e23912765c94f02c93b2615c82b50fa13b1e50e8ec580e6375a761c42b067e39d2760c41b1d653afe2e284f717b538362c582d71c1938f61428e3c9893105c6244ebd85ae162c2fa4ebb8b160b5c6434db3856e36ca75cc2ad1d6d15b620d856c9d6f089c0df8c3a9d6b0cfc07282b707893ace16b8b8c9d63130c4274d43810e03246a14eaf838638ea756c4f308b1399610e8e649d4b0ad41428d871bb91be62c484f71d4919a615a86ef0dda1be45d886690c2a3a2a755c21d1d5538fe1428e3e9d4b10747524eab89be1402150c2d105413aa62c483de9d4f13dc752c2d90bf5115e271831108ad2b4e2ca8ad28edf0adc15a876e9d4706fc68e8e5d1ad205e40f340ff88e20eca07ecc1901fe03f460b42a181de0a82750c1b11bfd3a7e5e78e989d3b12ac2a74d7f85a6317a119c2331afd3a6e714854e9d33125429982949d2f02cc0c7827c8acb16142b2828b0b69368e29e8da29d2b118c17b8bc89d27160422c4e918a7e15142da4d5189d61b9a684cd5101ae3422747c46307653a3625981e69d17087426f8e7b1a9604a41744e8986760d7a743c17904f13a1616688d698e731cc0b84627806e01e43134d439a8602e25f4cbe902e13a0e2348e818aea166273fc05d06f539f626e84fe889310ac224417f847205fa1adc38506b530061698c009cf70ad414cc1b9053139e621584e30dcd39de1d1854e9ceb138c6134cf799ee0cb41444e7384760062738c403092e0a62737c4dd1cdb0e1427e47019b5213f22b6c0f10e01124e24986fe889315f437f418b8ada062c2244e4f8d022f3c336868903f60b940c7827f04e92f961198be4988f13cc2c3845a97cb07047274bd989ee0b545c64861897a12e44304ac7813a040a46fc5750766237a544c4c917b129fe0c281ea85df0bbc1a64a13951204b450d48e1958e284c53f48d7854e2f920e7c4dd188d07360e681cf0545233e47088cf08ce235a735c46b11b539a624d84a706d5399e17b836a9ccb137c27f4e638b02116a14fc2c9053d397e2358e5e9cc3129c2084663833a198a698c58f1a61397e23488cc9cbb01a410b444d832e084a224c449065a113272dc2bf183d0b3e0e482cf0549396615f85e8998f30541ca8cc70e45395e265851c99d307046744e55833a163c1d9827508c609fc2cc4e53811e031a0bfc1c7032e05fa728c4911809384e25f8559087935fe2a6823518421042206c4df1c250eae1d48679081610341d5834b0031066e0cd817e87530ea41a4840899db0d1402d8d7e88030cec209840119d9393e0c2817e9c9b03bc725c231177139260e181e498bf13d41d9819d08c6317a723c4f1037e089c265821117d607922b4c711092215a2722c1bf099612d2721c0e50bd2179c248848f0a5a0f12720cb8f064e0eca6e2c18d1b8932f619d84131979335666a8c049c6b) (ReplayFast.packedGroup 6 0xc440c8838106820cf405a437f89d6185c3ca805f008e22841f486a509e625e4187838106fe0cdc1c18cf310a9325e374845a9917185c645880d055a02c40b9811c99170a9c41b80471142322c1a288550986185c3ca88c708b61ba471a87cc9917011c6f988a0918f0a9c41b82c51ee6231a62ecc570b8e102c20783490696109c739858b0a9d185e02388a10c2e383446346178bc2116c266c567118906260dc8d0d19162e72023cf7d08b6317442a80470aa2156c2ac880d116202c4266830d17760f0c0c48533874230c460e80a180ae0dc2023c5330f2a116c62e8855054e20dc2e583f907d2184c2c582d71da621dc20e833f111a0e5420280a10f9a1ba430484c9008e173c38b87111c960a4e1ca85c108920a4c7614047897e22c407f804681430fa4309845b0a661e5443b833f0b96162c16b8ed3083a22341ca840501ba185c62e88550b8a0a9c41b85c1037213ac36288b1192e0282382c5c10b9e1c643888e9f1eb11b1621484bf0d8a3252050c4d5085e15ac1868bbb06e2061c1a18347183a30c473980ad0d32028230bc5330f2a116c2e58e89111a10747954533854e20dc15b80e508b6317442a84d1101a08b42ad8cd1091621dc68d8eb48a63185c14d452b8a62149429585330e093176209833b07d2184c15388371ede31743ca4f6f9ede156c2ac880d19ee22c27b7c41309860a9c41b85cb0baa1c445e78f6f0a6a0e54446841d0b121be476987cd05663c827b7c41306760fa430983fc9e57162416b8ed29d130fa4309870f10ed1346156856f07d2184c153883709a22ef446288b1097e156473f88a11ede21da73fcced065233ca6b0c4410d2e1c5c64a4cfd9bba3cac7324c9788263dea631c4c308263a22230c39d1b61116e23084c3097e2154458845b177a203222dc2a7106e11842458485118e0ae47bc84bf1162130c42a845b117e172c116855b091a0a542b885790d0222e433680ff08e2318c3e64461918e0a9c41b82b9118e1184273887688c3116c45f88c70b960a9c41b85e5036a125c0dc87cd0996089c2308711118e2e6c61688b909e20fa435286030a3a0e0c5c7819d061e084c73f887688c30a9c41b81b90f9a360423045e58bca325c2948d60992f301429185e488b7231c25d82a7106e116c4068d830ab61c643888c970dc22e6c3e681bf09b612ec1538837057230b445c8c5f05a621dc67e879488b733dc25d88c708b61c445cd88b10ab20a9c41b82b9192e30b43e68e4b9c8222e222dccf708b51ca6605819e87d32f2c462871b07d222fc64a88b11b0633dc40646c78976173a1f4cf7d0d061c6c153883707d2325445886c70f9a36ac406822d0ab60a5415982b705723c4c5cc8795118e019472546c7854e20dc38d8c9511621a0c6ee82b51e4220342948bbd0b9e130c42a43e9854e20dc0dc87cd0e360fa4230c80d1b56116e64a88b087d3122c38d8d808797184c39486c70e3e3d7a0c5c461064e116a023c5c5117210bc27b82d517b206fc25a83cb042e011c0c5806902ba0a3413943cb9142065c2c585c5072a10bc2b58f811862153c739830710ee2f24271831108c60fa41e54f818dd20b5421785c5099e083c5cc8f7f97961822725c197037e0a9c41b856b085e2f6427b858b0b8a30c42a7823b1ce6133c25a8c1d0692215445084c3197a2ea4072888d083a1e52565c34318852a0e50b8acb025a2a0a61fca8b025a28725fcc3070785235e2718bf8854f3df415388b118061e5411b82ab053e3abc3e688c709d23b844508e5918121b3c42a42a785563abc4638c3f0f2a2f2c4628c950e222e6c67e887684a7392c07b80f3182e0a9c46b82310ade172412980b104ae061461882609efb2f2c4624e778b8e39da7bdc05b10a9346e7bc88c70b16171429a852d0a4e0e4c2e58f7b1a360a54790848b092e1f342e784f70dd20b5438c86091e262e6433d86dd044e132c0c7819d00ba22e422a84630a360e0c1be88769a3719fc38f86730e3a173c64a84c3116221542b58d1b061a2eec40683c30302028c1244f7b8a6a149c24884850c2e0a527bcc5350a5a149c7bbc2b90ad338dc78585690b9d3dd638885ce9ee70b0437487cc9ee3119c3794f6f867e0adc072865319a139b61ca80e508092ffe26a8bfe8ca714d420240b781ca0cfc09d865318462ec42028535016d347e26e8e6c982b132c68f4bfb8b8230520fec4df17f6008c0fe4f6d8282319a7b5c2b919a9318e2768c8318c63d560c78f549cdb11ac7364cdd8d7a33727b4c19d1e253d9e1d987c09ecb15cc6704f63992a1c445e78f6197363d7e15c852e9ebb13a415e85e897fb2ff42f4452f8bd2179c248852e9d2f3a5c1e64f5b88363a9a7acc1b91aa13c8e0408dfe9d832ff464a43e789b617a20fec1b9043a32541f381fc9a9711943794d0988ca3c8a5fdc21d09be16ec25c8429056a06e464a87190e221c7433686e10dce2f3c30a8bfb1a963aac7328e7b06eb0b9417481a700ee0dd46844e619d82106c0788e609eaf39ec630820a8a1b143425a4f5584322fea7a9c4cb044e1464198851c9887132462147bb89ba137c3dd440d8e321b8420648d388d211944694f518ac616ca7a3c57f1e8d3d3e0988a2e9e9b08740e74f4b8b0616d27a4c30319d93d1e2628446958f01245634f4582260efa69bcd371af53d0e1568bc09e83)))) (q (q (ReplayFast.packedGroup 6 0x10d4681818c82d328cc0bb81690e1602440d68909120e23fc47e81b30b2a007c1f782fb1202043447c43ef80520c8448142fb98a20fbc32e83c702e2049472988f6835b28cc0bb81690e16008c26081ad0f9a247c49089190366007c62886b705f51f360bb870b02d228cc26081ad00460434085896d0d6206cc62886b705f625aa0d6c02312be258c4b2891b127606b4085801f0c3223a46378e088e17036406b89608d63007c00d88e48983008c0bb809102520a740b881ef0cae197431783210982314400f893f00c624f2260cc2912710a760948c731c5905a6040890481b7024441b85410a9610c421a80db1ace067c106827681b7322c0bb816b086610d404880ad003200ec21785491a060634184832102d221542f6826b01b60a7443b40db8a8214ec2da84a5093a146c260870b01021f34358835511da23c447488e511ce036c00f8db88d63251435848558a82152c13a82070e051f362a0853b0b6a259c023470b92aa0b8c4af46b1885e10c4431886508d6216a0b4c5410a92152c1ef8e531bda05a45bc4177812205dc1958837022604442a48d031a1d1a9e1aa870a8c1f023435841778122235c47d832d065224dc4948923035a007c256849d12621f341da893302ee249c42a80830c1e38cc488808f182e00ec0f3460f81061a9c49a80ad071a305c1aa803b11c505de3e68433086a24c40bb807d11c600ec00c808f12220ed449982070a8215242188321125e25d41f283c9111105de4948923040e24940bb87cd076a24cc49b81ad003e10d4219890b11c600ec00c8085011e2444067860e921724c41908975061210c449a835510a11f36498890b123a238c03e8969125624a44918207124a05dc0138937035a007c30c863b0f9a35bc48b47cd840e249421a843300861f3400c8911010a183a4b4c91d1252254a48ec90b123a24ae06a8968923b24c448e8083124e076c495491d926e24a449181ad123a10cc21a803b0032021430f890a923b00a448e4929925220da4b4c32b126524a64b48929126e150429d83b5126616d42ca804692d3280c41b492d819235b248ec321125d244e315804e921b032479448d791ae0242475c5ed0849235e02e85490a760cac1df88b1015a235c49548a1897e1564617479f932622844c34091917e0fcc048897311721082048c973178e243425584ad0122023c6ed815d182e23ac0264091922602443cf891c81232f1c4868091192d1e7e5e3890d0f3e044c4b4479f978e24343cf88eb822e25a23cfc92d11d601e46eb478b8f3e1e2c188878692af10bc2188956918b023c4624207840e30a20aac20902a933e603d8a2a99870d5402940a78112029a5e3c0a3178d051e0a38172994b0824036475581621d52053c0d1014d325e0768c16928f12b424e894691ef049c09488f6992702ac0148cf8991710d42198043012200624bfc4bb097e23424bbc03b015a00624a5c94b12ed25d64ba892e9297260c228894a92eb2494228893692a3056410b494393262544228897e8873264c4ba8439128531ee0a5817298af20dc5e34c45918e23224aec5751c45254e256849d03cd251e02a81ea853b2e9414e4945928e0b8c4a984511289251e4a3845112b92f1e2a4853b07852de661482749467152429d83be92f3324c64a49599bba1f4246bc111020a329214ec541095a152c24e81e711ae089c13c82db053a03040ad8ca491af12b424e81e7044e30a2463cc7b11490286255849d014122e621a8433117123160ae861a917f152429d83ba917319e462b48b1821a02b408b8ca4914313ec4ac488d8c0a16c214ec5410a9610c421a819f04ea0a7416d4877845215042a58209040e09d242ac9371986249a41bc5490a760cac1df425d84ba084a3e6c0971b8d134627884d08f2b10bc3e647578f2a1d5a3e6c39b0ad635123cac0fd08b70e6c22d475785963114726828c8bab34f42ea46cb87ea16ba30bce73178d17ae5c18b7906ee28ca2f1c4e70bc515b6188883289a3132c1138b990a3a017477c44cd80a21b2c20a44618b2208e42a7445b8ac63512208c5850dd50fa61708b3e86ff3b542538ac48683063c78041ff83860aac71d41f983fe12440fc433d89d21792153c41317cd0a7613a815104f10a661ca8f111a4a0a743918e50846715ec602413b8afa235a023c0471142171c5e588c508b604ec11984b7097e12ec4588eeb117d08ce02388a102760a645e180f901ea305c5e588c508b615b43ca82a7046620da14cc047073a2282119c4d11d7e203477387cc8277011c450839d179623141538837016a2154261813b101a36043888bcf045a116c02388a107d21a9443b83371cc21e5477387cd1dbe0b5415b888d052a1244720860911722e64188805d070104ee09d8047114203d407c8c170ade2f2c462846108b504ee02388a1073a011c450813b0692103a09dc047114202d45e588c508b604ec2f5840f032315bc2e384ab06963a6a09dcbcb118a116c2c58047114208cc2b7839d0b8e3a7420840b5899a116c64b87cd1916037430b8795118e0fa432a887700be04f402388a110ee0a9c41b8c970f9a0fa432a86170f2a322c06e8edb111a04ec275805f0372231c0c886810cda02d41004191854e0a6441b40b5831e13ac30b879500be0a9c41b81b9118e0fa435287571a1a068c03f837f1172) (q (ReplayFast.packedGroup 6 0x38a400c81791e5d28f60968a3c94872af45214abb97ca015461849bf865e02c419483bc92270354000c0ab137e18fc000891294f313ec10c89d119f225aa342c6090c0e38443424a2b80f628aa49fc22f127d28ae51580890c5218f40544a439486152c53c4ab7899e27562b08bc88e9f1b4c6a08d7a8c6f27545b88ab7006e0bac0f6417786ee018c31b817688a311443a74aa5954a2aec0d881a315f12aee5528af3034e2c32552c1a5036606bc57a4aa195f6068c5874a69896a101c56349f1836618724f3c32308b1278e5348aa5025a27c24d3c9a7026e04ac09a89e2934f0fbc094812713cd265e4d38377132d052e0a5806c94e734dc02749cd81a6187a1a9ca7306a627541a889cc86a70d4c1aa8b7094e72dbc4e883571701292e2f9814f0be9277e4ef837714b9175e26985d6946706ac0d78aec941338946c982d7029221924a4c1b91291280e181801893f7039435e8bcf1a022e724f9c5ff1e8d27ae2b784310b1e36ba4e4c53f0a9a0eea18ac3771c0a18dc18a49bf803a28224d0c5bb1a1523de116855b11ed24866b284fb1241261e05989ff024e04b44f9424395e2090c5994167883e059a4bec97d134601ec525497d80fa020c4d0497788ca21424bacbb307cd1ee626f84dd09b21ee24b9c7cb070a1eda4b6c83503c7078c40f496b95562ad427d8aba92d315cc7a0496788c63d024b2cd871975258e1668d8892c32a8412f8b3692bf106c6c7495781e237ca4aac22d052906461a4819092a72e7c2cc81b104e125362bf8f5a92972e7c6788cba9293137c613494788e23bda4a2c8a30e42215a49fc2ad1a2d24f649d8c3101da0154090493b9e320efa49cc41f16ad24de15c8c05176632ea49ac3f5008d02d606780b48d27036434946e588560c443724933811a04cc0744931825e02fa497c535052d24ae713804692530ad4382492786760a9c2098dc0924b2f2c44746e78a521b1a295c0c506eb164479a41fb8a5606e42dd84bb09be08742e987190e221c7433686e10dce2f3c30a8e1d03f63aac7328e7b120e0dd2491c01b0042272c4df8595139111ee23d828892431bcc60d8cae888312fc64a8c81003e00842ac84408097012c1a645498a923c5c021491f97fa1b1a48ec4f709e6067a394c6e90e511c5638a8139026229ea0fec2b503f91b0626586c0920300a448046c58b761b1214cc57b053106261608188816f0b0405b491b8972347a48cc5bf1eb11f661c287d8922f156c6484461894e062a1b9c43508c1085e0648372834313dc10b41938342064a189c417062524460398e2c921b10cc56547bb89b61eea485c56f1b6105060a08cb8921315bc6bb490785823a2a360c4f10d8124160078ea284ab15bc12a42c7858e30da46fc55b1c710d6e2df8d5080a315cc46f40318b1e314a004c4bd06b500161a980050c52014400080090061240e6e9826892030204628485586a6215247fcad505be2cb247ec611176208b46c0848b052923ee16a84f71a3923e6267856b061a2eec0c0818704923cb4299c30d0a6523de2bd8f7691c7162c06283f5083a30d210bc23905ae071c0cb88e3042d177e6e8827c8abf157c2ef48f1825227aa476c39b07ea218a474c42719cd0f962c183e48b37036406b859a91cf03640b848e59ba635ca471cbd90b16057413e46f78d4a1bda46bc37106520dba45fc22f0b22349a05dc1270175036e03980da853b01cc14e48b1850a02aa43bc59107be0f94062842490cb09cc691827690c7158c1df485580f237d241bc4dd0dc219ec1c28cd88fcf0b547b447d9866e13741bc47cd97961812365cbcb0fb10b762c185630d95095e12b8ad905ba2b2212bc2e31661016626a81c500b2079a11ac01f1a7507a62b7823504ad078e1c2882282f7078c0f4817b03191ece35e8bcf17a51c2e089810d02c500c60108353006110362068d828e0728d45b481f716111ac62318c46848b08b41228ddc8cbb08b46b145fd8e3e386219ec2c303720cf22d6cbcf17360b14297458989b613fa1ebc58507662e3c0ce85ad04f2357c16983d68a970094486453b804a31e2260c42918e912b625d85d28957130c65e43c38a72150c1e1449d8976156c66943ef954a27ec539436189aa079a189c5891ab90bee01a80711b223cc2158c5910ade08bc73b424f858a08b47854207857e0adc3d941ad875e0edc2a7415b80860bdc45f406782b60824033417785d60c4a0b4cc1700860bdc2a4853b015a0f0a048c32512f9010e048832b0085036e04481291b9d02d61e483ea808702441968091065202440d68043106e02b44588947182d010e06d827f012206b40bb816b094a12ac2a5849d08620c8405a816906c2305c01d8043106e047c12789530432081c1588e210c0a089c1f782fb0052009c4a443ef901220cc63b87c886c30244056883682d3152429d83bf02d210cc21a897682d312940b48bd91d6601b20b4c091106e10bc24e84ab06de02b460b85491a06322c05a8169008e17fc2fe88b9095a152c21885ed054a1c0c1038d7506c20bec42888ad0f2222ec44e883301ca100217dc16901220c840d681770a9220dc68180ad182e00ec3588703040e24e44a5894d01020364636416981b6164c2a48d03051902d6252849d193e02d428b89571325036e0d685410a7616d40b480db0fce02d20d6c549085e) (ReplayFast.packedGroup 6 0x49466783b71aa6269c38582d905a2141439b81de934f354c4d38ebd09363212511ca23156204bc5364a238256332a50ac98509f227fe374822893c7278c52640a989f2261405488d313fe282627b822893ff0cac1e18a4b02e502a619780a90a72150c49d49e394ca13ec53040a993fe0fdc4c28a0902e6000462b828d144637cc4e580db015225cc4f1826b066615ac2308a148153274c0544a2393fe108250aca0b1312329a504c5f51dfa129c6f949ff930a38944ff811b129e0fdc000828d05ae261412b80da93ff0fdc4c28001149613cc1468a0893332e0459184fb171125ce4b9898713ea04b453649878252049c4f648f1952a152c530450581522c7a10bc9991555013e282804f05c6085a0fec1fd130e23c44ff4a0b97ae2b024f2c12f02622792503ca9f146127f60a88d2c809b0d1c02649f7983a280c17a49ef9c522f7a4f4c1850031274e3bf83850f05268e0918df10241034e01280d2923b008400d89a283fb261c53541dd82f224720e8c1dd03a1077e03d8861137627a40f18cfd03fa274a0e9c1d303be12d24f4c871070a213a4f1c5c5018e162c34c49e18942341a4eec49b1df5240661889dc819b240406649dd8ad62fe400c49db8ad636624ecc4a11d190bd600c8c3105e9274e23288ba934f0ccc19589a713b2004c6cd89d293b337ec2b5818c93a705f42c5827485bf2afc16f82e305c22cba469c11b03b60472465c8d31cd6232a4e7c029004e008c50349c7801e271a4cecdfb1af22672069c02913d103360698a37019a28fa4e5c421193a37ca4ddc4f91db1268e4d189ba937f28f44ee493d8efe26fc3c643ef927a0fba4e3c013020526fe209879690cb162c43249b38b1626aa4d8c07f1b9d26ae01d8af11ad126a655981271521269e74a8bea8d0b01fc34243ef87de269c4f7813914cd01d603a8684920303444804075810601d24c2c4f91309268e4e584fb138d267621a854e92ef25dc427499b958228340968a7c93332b040938a7c8e2b1c545108ad9025a2a324cacb59131318ac023468781021a1a069c0d301a20324537404f940226dc01a804e90ab2aac4de8855163524f64d389e3026204bc4f0400180020ab4058856f02e626240c2893c93130ab405889889327288c7534001855a02c4091800100aa0ab40588d03073e0e8455e8aba80030ab4058812309f226144c481d9055a000458a49898ade3cbc2a6893a930b2f2c1fb860887130e241c388488b87170c4fb8071136125f64be898500fa01dc4cc4985936601c44fe497d80f20204039899c85bf2c2c16f8b1692e72aa4500813314f5244e514812d1529240606b80cb14711a1e0398a288d0b35546a78a0a8c5711a477645c380f201cc4cd4505949a29f44de8a73006a2832281c505090a140a257cb0f15820b7c58c40db941a2b0452680db1555013e4db8a4514e629ea000c0010666013c000436f893e12bc1b74549992a15646ac4217949e2a044e08ac9142904fe10c8ca281ab2ad45718127152902a659a82e315c5029e0e58ca9042501ee27c89730f6901d603a89fc809f02c419683bc800308640588241137e013c03d896b0002029c27d8a61011202a431f862b14f1029e12089d914562992000c0a709f601ec4df8001022a2d2a053c07b000204545ac407b89f224fc5e58900809f00044df80b10ade041c2a4804f01aa13ec0d88a6113a2262403d80a7132503562b7854904822764532807b170a2e244ca835500a618a431e8217014e2a8a027c93f09f2294402780d509f613e4000813f020e26fc11181b10482152c54789131351013e06a81b109f613e4000893f027e26fc10c8a510162041c4d1801b147625f452f8e330c52013c01a8f6d13b5035627c893f14a213e44df8001130a020c343813f020e042405882411a0603541cf83a10c7e18ac2e18025010e1a144e982211bc11a160418a7300a600cc1aa8abd0a96068c58245c3810626aa09fc0b1027e1a1447685c30c1126163438107021202c42b78985139e2dfc342807b152635ec539863f006618ac029835716da24ec17f854b07422af40d18b028d0f04240588a548d0b15bc0588549014f22fc09f4001937e1a140008bd700fe24fc05880a709f606c453086871327152c54a468785c2097c5b140a7843225ac5eb807f0ade09045328993014e18ec32c868715e604944ca8aa311ca2e2a000c9bf0d0a2f5c03f80b10482290c54284fb036229844e880d100012a165eb82411509290e4df8685021e290a542c07f13b229940688221000126ae4d58cc315351a16342893f0b5629d627c8f7e94a32f2c56546858d0a02c4156812294872d6427d8b4a8d0b1a147a1490185161822342c9bf01620904087803d1a060ef41cf83a1157a0c8448084fb0d0a2f5c5308a7516e51a1648084fb1a060e6c0588d8d077a0c844df893f09f21a145218a5094eb00740d8807f01a2324a480cb59137e2a5c681839b016236341de8321127e090427c89010d0b097c6ed828b0d09290e52181b100fe152c5424a4394ea2b6c56e8087079231f2480ca4314aa007406a80d10c7e08845a4890116852a5e03f808315c10356055821701aa2a5a4f4c02313d12bd603a807b133102f604380bc95e703445f480aa95e33a9c0354acb8b56182251acaa3025a28d2564c03514e52a7e0968a9e957b))) (q (ReplayFast.packedGroup 6 0xe5411682b9091a1574459830b18d11e2e3bb84130f1620446228dad116a32543888eb7179e25623c5c2b90cfa03743c58b9710951e2e47b8b970fc91dde3bb87fe8f0f057c0b08ec715151dde44188f711491dc630189388a1f142428746878d0e32ea3b4c4a1094e14723b3c04306ae0d4447747618ec2217a3aac7730f2e1e3c4ae879080eb01d440f470b906a0ae4461450f8a1e12d2380c333065e146a360ca91025e2d82346c333065e147a343c67f0ce60c1231cc4e11ed517de15c82bd0ecd17ce15a8f208bdf309434685d08bd7327410145df850a1dca2edcae5153204b451642758976304425641398a7e09d209bc5db027204d409b89ec827327d409c8a6c8bb72884546813315610c5e17583168baf0ab45f540bb811a02ea05ecd7b0c72190c05e42779ce609da002c07d0009175626d891e8b8715342ef4567801e1b022a4ca1315a1150625f8548895f032c49840bb819602ea05ec0c901790d7625e835c894b13c47a942f3899e0bca127c55b049d112e2ad85d4878721ec1c2885885a30b1416843ad884a2642103c2bb040d0b464ba829684af095c25741e989aa323a0efc039126505f6380843c823715ac6cf40a9980e303c2c4409f81de03ec211409b984237ca04ccd2919d63062042c57b0cb901d641684131071013e03a805b00ea2614054804f01320b440428d69076a33941fb8333065e170a042c10b010901d60278985015201d404ccd931ca501d6168804f076a13e44c280a919ca0fdc03a8333065e247404c85ef0b8502662fc8228810b17e4765407580ea016c02783b7130a01d408b85db0152042c6f5808502fa394c199832f0e15021603a8111009d01d6027891d130a159c19789850152013c168833302fa394c1da832500ea319c4d3809880eb37ac2eb81de809f112c027807502362614054809f1b12366c4fe800d01360c940ec80670816159c0ed81e9065e0a342c58c57075a15442f58bad0fc61fcc3f88ba90fed01d6197811b009e261405483c3024a031c6c489b304be09ac0428325139e129403a833313c6282c5528eac894b046c1e18125130a02a46c480c7009e26cc1358325139e021412f80b3022a0ccc4f18aa5130a02a45c18a1d00ee27344b043c3813e046c02789850152129419989e314160cac1e185f71356366c03a80851b9d129608d804f015226146c980c70dd2258c6c4825f002a003408a89ef130a02a41928d690bd61e1c3b487771c7e1dc204fc11b130a02a42e2857f1a2230ac6cd84a5013d046e08d844b80b6013a08dc985015205f408d85ef0896013c1688ce5065e0ccc0ec89db0d0d112e4c280a918aa046c126c4f90451046e19789850152013c168811b066626cc4d3411b809e016c197817d130a02a422540998bd61e0a041c07701062832027c0a9130a17142a0804f02fa031c2c58099049a17ca027c98509f227fc168817d009e319c08d404f930a0fdc1688001051a013a34cca0715d117be6528bf700d9170e74a86868a832854197898505a215040be88b9023515064c280a905a205f419985411a5a046a2a0c9a70897274c5c142d182fa05ca027c2d1009d0eb62e286991b350d4e25d8c110d8d0b464b585c2849b12941d6868482fb02a44c28d92815302a4168810b02fa2474168417d81520b4408580a91c5e0b441fb832f015237944c2824d08360ccc667810502fa10bc343417d81520b441fb824d083604146678333076e0ed41978de5130a05f4225868682fb0b4412683af0152101c55385c50b160ebc1db854f02fa19e2126c2d1076a0cbc4c2824d086a10c421784a50a820c9419985f50f3e31fc3aa8352849b162c16883af076e02a42e2854f021a0b441d783b7076a02a44c285c5066610840ac85f5093612a463581eb049a267221ccc3f15a90d4e1a984391286216a168c98505a2261c19985ef00b60b42343ca31131228d44e98b848bdf333c4cc86870b8a02a4168803d0bde1e2c4c2810f13291e2e62b856b013a23c2343c2d1133202a4083810f065e24046f2898518160c9456a86870f1524064cc89850152056460582d1007a043c075899511e3276c0c3890091731ba465c46378ad6133c56342d193320004146863705a217c451b832f015237944c285c50842319c20388b9134625f40e8804e8f171c544e98b73170a23c4236878a85a326644c28c0b000202a46f282d0946f266400080a91bca26140ac8c0b05a30a341684a3193122baa4d3ca0b146a266c27d89a6933f01cc03c899e945731bc37e4a238f9e1f0c20987b4939725045264999866626624d3c91315c526664c2857f1931261e374894e923b0cbc1da836c815302a45ca891d084125ae03f8af4923b0b5c054832f130a24741958e69078617d248ec3b51cd23af2462c4d50382079a342c49b1e3901d6342807490cb069457e47378c9e03a2385c9990bae24f2054c3f7015218dc08e8ccf06660ed44c28e95132918de1fb8ccf0002261414681730292053c16845d7941625ac09380d5042e13ec551450594462aa453d813515b1077e49e8b810c6e2dda054ca15130a02a40ef83b70bad077e0ef89cb0152077c7298985065e0ccc4b583b50226045c505898706a61dfa0efc98507ee02a466781df118a05846a982d18dd221920efc0a907ee0cbc1da8333022e247408989850162) (q (ReplayFast.packedGroup 6 0x118c13f8f4a8a8b236c1888898898313c43474435957a2f92219c9bf148110c603680330bd510be01984c087fb09ac4c682da84df00cc13742f38a7e151213dc0330b4e23920f6c4e9126105a62e382f282b70e7c13d404389be010a050c5430b8502462098c09189e148c19d852d17220ff202ac0d11161010e15a8bf48067010c17b8033014205a2019c033065e056a019c4310066267c3b3842e8067056c197815b18ae010c21a84330666260c05680190066015447a81ed05d60242218c15b065e010c0ad8c57086a10cc4c080ad003200cc192897b05d607b402a88f2885f2674023842f0862213c2338850933f315c21a8433015a015400c499d87ee056a139cbe104e6163c0cf499582be394a4c4c5910a360f645f0450d8f320ae43bc45078a0e14324c3cc31077d09b616d826d13191e1e3c38aa092eb0fcc027496b803a008452d4967864e147a4b1c9190d011dc64cf8771136d05de58f8b1d141a2c6c0bb8aaa92c3128c6464865836621924acc47d0e19253629c853d07c525164b682b90acd009e23c8e628047009c0118a04874b07041d24943873a0efa0bdc4d502f517e620d85f9129a182249cc573050a08b415c8dbb1b0916ce2a68393062215f435586db0b6524ce2b18cda818303047034931858617f479042ed864a0bb2329c4630ca505f625c817c923f11fc1858ab682030e5408048dd8afa15dc46e42ed85da0c7a329c70d0ca50e062718341862219ec36e8381068204ea477c3110e3223bc38b48cf89ea3a4a465c563186236f23a8c6d512cd194e46588ce854b2e3c1528d3087970f2c329875090c71bec5f888628a672eec2cb81870a65247634085f2920315842d748f1979e0ad474c8bfa8a67135429948ef8dba1aac2d948b98aae36da455c56b1ded218e4978e708b673a5c09d442d830216ca1cbc42d072e1bfa42fc3110fb116ce5dd889a83f70ad40fd45458a8a16ca24ac49508090b2e309871b1a5d0a960598d4684fb067c13e40fd859603f41524837897a20da14cc22d053112562e0849490b70bdc22647f18b8e0e744f547ed8ab6268204cc0fd01311d4615c87510bd11fa664a88b48fc73254418479f91fe2cfa3c5cad116560b8c58946f58dea0e423c3c1a5035e2bda3b8c99f00e22802152c5631b7a08dc67582a48deb3afc114404d83960132366c56307751afe2c2851a8d7308bc5ef467d8976344a2d0c5a70b42153a1f4c3e91629199e28a86048ca330c467f80188c0f12fc75845dd897e15646b045d1810e3ab22d1c4d513c230ec1b881c50382280a2cec345072116662d1859d0a9d16361ce88628abf0674139451b8ade36ba13cc23904f1134e2aa8598898f0cb4194851a823b1fb423387e8808b056c022410189b62f34202409f82022e4a022c045013e134c08e449d85721dea08ec5dd0abe181a04fc4c7008b027c67a8045013e0474302849d15aa3cf45a780d9024a0e445a580810cce159c1c88b4b12da23dc6d38ed8893b223c41c88c9118221e415c8caf0e4e19ec5a78b57167e057c78f8a8b10ae0f243ec411d808a027c08e850f1b4e037424e45678786230a24ec49d0ef23b743cc449d8ace20ec4618811056e12722b3c2bf1dba20d43ee855b0ba9047630288391192230415c83e70e462ec43b887971072203c56a8cbb01ba049c08e8e531515011604f8cf5008911362b18cd6808b027c2268d8f089a027c02288391052208c41d8caf0e46184478f881f17421742022c5670b1a113404f80f11e3e047442c80a3008a369c02388110aa62e8411682851a7916362b38edd0572113404f80450c062cfc3c38ad48acf113404f80f1023a028c44788c9057221e42c687250ce601146d38047101e08b41428557048d113604f84270756003c226856700de194441d88230ef20b1c3d846518ca21e6415c8b3c8ca30adc59e444d83820b6c2788227089a30522e8c045008d11366b4844c8a2319440ef450f873a11be213840a808b0e742e380f11be6129c265856309020eec194851b044e011423784c19ae63cfa237c16304c23cfa13dc56319fd027e33e85d104f6181404f427b8ba209ec04fc09f16ad09ee13d8c4509821744301859308de220c426857b098621b427385210ab6094c3ff450999f6173a237cc450826212c04f846e84f709ec2e8446f89f22b445a680d90dea2d1c28a851116262d5417081b1183e0fc439186b90c221b3464a846e84f717240e1841f15a22d345ab84f9069e180c2c986f5168e1454284850f04f62782260c5d11156223c45188c9072a15ec35f885706761dc440788791de61c943918c23080a037408f811d047a2ee402a80ad0456272400c84c1060e22ca35fc88f119215ec451839500b621e408f80dd067e1afc779409f8846027c61947778c2610123b8cd0301622f042a683a1073e048c797803d13d119f620f8b508ba317446d087708ba31e2c2e88829107620e43ee882d0af60e545d345d1959e1dc44558b530c0a1744447880f114623242bd83950cba0f2c3e78eb7128917463bb867d112220441ca822d0ab6174438b871108922f3c45e8ddd08ea1f4233ec2b916762d4433e842302be05845438ec514311e2e3b889390c0a1e2c414883b10721f7403a857b0ab636b441884bf0a421384274883308ea1ec23c5c78b111e203c45188c90af6) (ReplayFast.packedGroup 6 0x239c5904149824a018c56089110c66191c0418a7d163202e60af8b248107032c6ab4063824a052453e80630c66191c644865b1499018e092814914fa2c940a681451556053c58c817700c62bdc05c8b21141a07dc6e4808302eb0cbc58f40b9941a07dc06783c91aae2c7432486351b92020c1918b1e80c702e40f78177029229f45928145155602340a68a0d024a018c59080cf07922c741918b1f010635346e44063964a053405c86e902ee0f1c0a28aab141a00e40a48a7d011a04941978325163e2c74031841f0c620fe439b40b9964a053c58c814d141a051455580b9164205d40cf844f065e0cac192831482eb02e4590814914fa2c940a28aab011a05345068025024a05d40bc8aed003e0c9458e8039065e0cac58f8b1b00c60bac65a4315963a2c7c58d82eb062902e659281451556052453e808d024a033c32786490171193e0bb83c7029229f41e48b1d064e2c9c0678b25028a2aac046814f029a28340928323163e020c6ec8aed02f21ca405c81df8c8a193c20f83f903bd05de5928145155604940a48a7d02ee183c5904177964a05140a68125065e0cac1928176834f04340d3478780822932367c6cf14191bf60858aaa8d9f0574592425b84b62aaa333cbe3137905260b981491649196e0898b148bd707dc57b826304ad168604b81708a1729340438081095f025c6e743d99ae23822134c11707d102d659189bd01b2025c03c81710cb236d458d80b5131e2aaa05ac0b50a1629f205ac0d9012e26f403c81710cb61ad405a826882b305640878b1482b32c944de8b2101b2025c591807902e2196463786570c86054c717815914fa283458c80350dfa12bc58d826f879209a61908b1c84b7055c592421782b22c920d3ca4d1282025e04b816b133604946338216812f2c9409285eb1642199c1e383db163a09bc555850b149a00740d3802907a2025c13841a780f201cc4de8e011419025e092866707b2025c4ad81a7161e1e1c0d98a33164e110c13441a78cce0f64092895b11ca098c12d856f15ee069c59385a10519142e0b5810d0a1509be2f58b210cce0f6c58e802907b20f1c09283d112b604a40958a0d1632097c3678915149a09bc1dc8b1b004209c403c891d80d200ec4de49159baa2c82367c26b0f0d0156628863f00aa31b2333c125018e025e04b8aab02522834006812500d117ae0928b251bca186c555800d025201a450643d192b6036406b80cb01a22c845878a7d149a394c132825b076e0f442a7450b9946097c1f4404b83860aac5d280fb01de38ec2128ba5055608f45ab81c3055638ec07b80fb09962f2c28586030bd6232c00b804a88031dfc3c6878f08021e5a11ec6670d9e0aac11e80ef19ea2d5c75784248ccf0aac7578bcb187a016c333890f86120db2367c1c30556016c3678dc4916713dc2fa462786aa189a373c32919da0e422d6c6c70e321c4438e866d179e185448342878b360a1c17343cf879e013a292cbcf01ca0adc49789fa86b706e449485250a520d6c48e4597979622ca290c0010fe910662ac86c687f724d4186c30d19990f2e20e84190236011c1cd89350ac63334190887685373a3c45e411b97961b9c2d6811b0ae60a6c43c87f5045a3dda14dc11b0ae616b41cd86e70b26106420e85e30e4a1c8c5d886110c06165c14d84a50b26180c2f187230c222ec439286d509ce15cc1e3812507f6228c40780c5067e0f2c15c8b9f0c1e0b4c54643fb851e1b1c290870b1016122c4aa429b8b821f3c3d487c31b0208b42f7848b090e0fec14d45978bc61c8c30887250daa15cc32e880f174232543f28597100d231e25e8e6e823716b43738419083a046c43d46758302245a268c56b061a1c341998ccc82372324408822d114a0cfc1cd8593024a180c06284d10146250408d87170e2219cc5e78a9d0be61f4446388f9116a257472088bc82370a9c64a8859023622d2268c285045a19c412387d10cea19cc169867b0e2e082c363848509a2230a2d6c593083a0f1c09280c5117e180c48a82410b591b9e2c9841d078e04942a985571796203c06288bf0c06195648a85ad925a02c4487453b8aa615cc76742c1858a16b447e87110e462eba100c22f082104f65d886110dce17ca05bc33f09d6017c62d81b9058203940c480b70d021a0c1e2807f0cda19541cc8201027a068c065853a937f160c2b1839b0a9d14662768c831eaa1462371c42908d61b8a4d9c39513f526ae0728edc934f2e5407a8f4918c9268e729811893430ae432044998856139424c498981ca2f52019c0331311141e0198506919700cc46545a18066168237ac0330de91afe01986be8b3300cc2cc41d38066074a28dc0330a351c4e019871283a300cc0e84637806618da4cfc03314d1029e01980a6920700cc48148e58066239245fc033117d26760198c42931b00cc6b941ad806606b2158c0330561260e0198de8882300cc20846178066185a4c0c033158d25ee0198bda809300cc024493180663afa485c033195523d60198a8891e700cc722420f8066083a1d8c033076100fe019803e840700cc101409d80660272130c03304c109a6019826891b700cc69448b18066346244cc03312151d9e0198dbc8dd700cc6a2468f80661baa049c033012517ae0198bdc896b00cc25a454f8066153a2e1c05d06f9116e019845a8b4f))))) (q (q (q (ReplayFast.packedGroup 6 0xf7e16d820715b10f4629c8e14875f070453f43a589be06e4371409d856e0b9a049c093013a04621c3c173023d0dd61d985a90abd09ce15f849c83f30b6c13941b78b22146a0cacd0d1a2a017c1c381b7032a07e2195c06d14510c560c08beb0d62384a17cc0e5045a1cd46e142cb8ab6130c66a42c3860e006213acc1d116109be4a08a5c84d336fc105426189de12d212dc4b91a1109566998046849315cc2b442359e7a23a207ec0ef01f9085e209898883c308b40f641df882e0e8c2e383f50ac60dd4217832d089907166c683bd06420f7a0d7c2850aa615dc47e868b0e0e0a1c17282e71e8201fc75041ad88ce32fc13f8254834f155c2aa80011029060e26a84b5038a0e920bec6691d5505e6232817c82ef017c7a686f702eb137419b838506f9059653b84130595058e34087270a5d054e19f815282b3037476e415381ca149415b87110df61b1c34185270eed05261f0894d06423332080c55d087502e615b8cba816b06bc0d984fe81170e7444c4057882e013a025cbcb01721e3c0258cf70ee5012e0258779016a1e6402b876b05861e5c116808b0679015e05a879900ae1e5c025877902021dfc26181490f1e156428688a10b9e1e4438b847507661b5402384630ae63d042b484d30ee608ac13f80b104a905263cb81010efe130c02b80b50f320524023815308ea1e420a9c5790856012c3bc8f790fda36ac3b941498efe130c02587790aa615cc07f86390f21040602b80b912b21e3a05cc0b50f2e012c3bc8f630f3102d602b8797016a040405c80b50f1e156425f804b0ef213bc3b582b502921dcc44c839d0f1a1c143c141498852012c3bc8ddd0d021e0c48c878d134e23d2080c79700ae02d43c784bf00961de43bf81010ed60ad478285590b8a226445f839d0f122ea43c641018f2e015c05a80b985aa2fbc02387e7044e06fc5cc87551ad20ab477840b580961de42b589f3008e154c67b87730bbe02d44ac8ba10efd02d638b87110ce61b545e783051bba06043b58e0b01fe118c74087908117156c02587790916130c25f82950efe1e3c33f867311f1015e3cb804b0ef21e4c00087730976360c38c87110cf61b845cd8bcf1bba1dac04580b9016a015c7af879880af171427b86e917b222c43048421068e0d0c2b1839b0c2d013602b804c816b1e4c3cb84bb00961de400087731b061c6433d86e10e222e6c5e7808b01721e346ee80b50efe24f40a481010a1905263bf8d830e3a18543888bcf0e2e19cc38c869d00961de411680b509761cbc3968f09052e12440de81bb01ce052417282e904ea0a041418f228293088c1108149048e0924141861918de197c3068cf905f2060a0a4cdcf139a0b9a080c76b0f2e1e4c6c187190cf61a745d481011c362f62080c33b09ba0e141be82fb18c502e60258779172a37ac3bf87831ebe1f647378799061e118c20b85870f120c443c8408b8f2600043b9804b0ef21e5c6c18711179e37743b587190dc21b5c11680b5097603742988cd1036a1244159850d18be17142c586e917b213dc3c88609130a158c4cf84d5099e1e3c200885b1b49012e5e582ab00961e4c05c8bb68097094c3b98bcb0f2e2e9407d823d127a1dfc0e182ab0f1a037402584cb1de216e4085855b14a62b3c588807f1b9e022c49340db8676040205cc797016a0acc05c82cd0f3102e6767853b0af6011c22d8788816b156c0008772812f07640914063812e2b040318172812f02d459080b91556025c5928de514fa272c05c8aab016a2c840b5895b021a0fa465183b7075e098205dccc904ce06b205cc0b9016a2c8403183d1012e02ec06d8a0d00722c8c1da8b1b162a05c408b8659145626f206dc0db163e018c1e880971646189c48e40db816a0cbc59040bb949a022425740b58176036c05a8aab02a60fa205ac149149a042c05a41538172097c6eb8a7c829302e40a480bb07d102e603c80b91379052604b80db04be052206dcca1017702ec05a8a4d017626f403c809701b605266f78a7c81b702ec4de807900c6025c6e780891556387c1e38d2c8177045c05d816b021e036a05dc0631ad102e603180731ad22832031c0631582058c05c8159155502e605c8a0d02922c7c0318ac1017626f403c817518de058c590815314fa032c0128125011a0c8c58e86ad0c922c940b083e906622c9c11a8164829302ec0ba8c6f02c62c840a98a7d00c62b04092814915562154137860e817702ec0bb8b1e817702ec0b18b2102a629f41e48323163905de05c8a0d02a629f4592816100c62b04134850a817702ec32586bb02c62c840318ac102a629f406583ea8293058c0a440bb82a629f40318ac1024a1b4c05d86fd149905d632280631582054c53e80b9141a0494041825a82cb05dc576416382ea054c53e8163149a021c0318ac1010204946e7416380c62b04040815314fa032c05c8a0d164a055c0b083b50b421964637826910a9054e36780b981722aac10b80b91556058c53e81531649058e05c8aab00c62b040d383e88293018c0ac8ac08173018c5608149017229f406e805d02ca058c09282d703be020a0b1c063017229f456083c700e6114a05cc0b90293052406e805d00c62c642f5816282ef0784333414980c62b0448881250c66191c0418a7d0c5e195c31e807302920acc12b878700c62b04092895b1306) (q (ReplayFast.packedGroup 6 0xde02a803680f3001452b800312822a2a02ac05500062a2c0028a57010e03246fc8a1d02e604940a28aad1afa372203bc12f005a2cfa039c05500062a2c002854b14ad01561978b4b01022b541978b4b00ee00e60b9814d143900de0018a8b000a295c21c8940806b00143a78a56800b00d4039803500fe00dc0018a8b011a00145a58039000a2d2c0018a8b0d5a0c8c5a24037800a2d2c01b8039865e2d3a01bc64500062a2c06780371682192c35d8691011a00145a5833106462d645a283c901560bf423383ec806f00141948b4a800b2d4c01a8037143a01e45568003151600146b58038800b001401b8a1d06ee022201bc00500062a2c03c8aad011a0e0c01a8b5316ae053408883b513862d041b680371bbe1894326805501d20fe45d5893c80ab00d40018a8b026a31ec59f4005969e000c54580cf00f22ab40128b5300aa270c00d835500fa37d4314862d0d6a1874354838d07d60fc41e4846d000a2d12016cca5041a00b4031407f824a05ca03cc105006901ce0828aac80d7041c5564055822200d656a805500062a2c065803b02e2195c32180350216020c5564055806a2b540018a8b024e015201acad5138601e45ab811f00d6012c0ab803480d72d5c0018e2f0871019e1908b40806b000c5458ad50196287421c8035131501560858aac807702045a5896f00fe01e40398b151386287401d894f06c60d9c101400380062d5a01cc111138500b60d18afe805701dc0354005864e2d62001ce0300ce2d141928ad5000600146ed8aad011e097c59f81ab169e03640b886570c5e00ac50e80391bc60822015c15d1ad2268a002c067168a000c56a81ab165a035c095802b02ba0c841918d691ca62d045a589c300aa00b4002402b82562b5400181ab005601544ca879e8257019c044c3251689019e56a81a51bca2ab40988b2d01120494094812b0c36287459f800d00ce0b8c0314089834a3794556828114ae022456a81ab1b9d04c60d28de5155a0a0452b808915aa06ac0984281800625bc4ca8b3f130623fa0d2c00315aa2d3c06c81a51ca626546ed815d167e2ab450e829d03ee2bfc13188fe834b2b5401480030356295c02a8ddb155a0224098cdcf011f04ac12f8b3e80ab295c5a78ad5003a2cb406c8055165a069457f826b0f3d000e098808f07aa2b540d58b2d14ae2d3c56a80d9078e000a098c3d5169e2b541e381ab0502031412f8b3f1c3e04c46b48a1c8503048c047c3d5169e0f6c5a283dd078e2b540d5896f0502023c18b89c3018a23941dc8b4116a60bac1ab8692862f0f7456a81ab078e0f545a78281011e097c0858b3f155a04ac70f428192de008400d8b4113860ec40858aad1c3e04ac1338b3e835701e403989c31c022872047cb2d07aa2d3c1ed8b4500522b5406c83c7050209c4047896f034a06cc0d58aff16b22bbc22189028503057c3cf406b86462d2a01dc03b00d60cc419c83908413098c57f41c587360712055c6ad1b2e0f2418b4003803a0fac63e86b30d6e000c31d8c51050202aa102c56311ca326a0dec39b03270fcc1f14033851600ca030c4db09ba220202ecbcb044e01740c98853040a202c03081bd19ee156445740618326089c102880b055a2f2c1c8860500c10816113819310a62fcc43a805d0cfa2f2c2ad8d810e222e6c0de88c30e1630e20dec6f90bf2222c5d4889e83270864113805d0cfa064c42484dd040a1c6437081bd0a0108166c181db80021f920dec67d109239f4231838909ba2fcc40f873f0e8204940df8d7f10a225dc2348289099e011c76c85850ac238c46c081810e2e1c743398615122e138c13f89450b6a1be402741938432089c5f9805d0cfa2f2c09281930e861d140de87190e221c7437086bd0c2a076c1c4820909c608144a244e385ca0ba406b80b51bfd082626d8567040b1be42fc886914ee21b20edc5030a02118c26c83b310e506f66c18520832708640e786ef0c221b1c64a8d830002100448f880680bb2f2c11383910432215c4608ee510f2073c376869f00ba230442b86050df2223c3ec830f06222e3c45d405d84322f2c11388c1039e1bb434f812503de2d2c0ed84e300ba05d2030cbf3179604945a5822703de25b42b389451dca3bfc33e85e5167e06f4102820915fe287417d8077138601840ec863315de19940c944e393a20bec51444af8b1e127611d854e859b0b346758bb488eb33341908c0c8897160c44643e1810227c4656435d82ea0bec1ae43a19e8233045d042cf80b63c4c5f5839881df03bc1674399844e06fc77a41c9844e06fc1698ef517d63c4a079c99d121a072469a84f105920d1c0798e5d0031002e0058bec847f0e8411f854e80130fa45ec83e11052172c37485c5069e105c411882d00ea0e6c1cc8047126a17fc41a80090ab610ba004cbe70e321a7400482f70d990e6641484c30aa62f9c56b87170a5a1b541cc8b9f117e1f721ccc55309862b5c1cc8535105231f445f87dd050a112a229cbbf10590f860b283e1105910be00087dc8803154c02343e187c20fa65e5883887c30e7444c882307c23b7c41443e1866e0f8426185bb09ee011c3ee857705aa2e8438c87170daa3d0423183b310660d062718e79036a0d021f0c4c309ee077c2bf882910460f843ee855b0b9e1c6433d86e90bfe20d441b856d0fb10f861ce85c50d7d) (ReplayFast.packedGroup 6 0x10e61568410886f38f437487b0860f16d408c85ae83bf077c7bf427799ae0c1c33c40c38556104200ac21b1e75003600a800d018609da21ac7e5050a011a208cf3b00050126024812087f7137436b86e1087a13f473e81810706086405742a9818a2a720bcc7b902f1073615481cc87db003c009843481b32f2c06c408f9796023a030cbcb00c10fae5e5844a834f2f2c0d343e797963c521f1cbcb0a890f765e585f887b72f2c32943d9979631c21eacbcb1dc901d65e5807487932f2c51143c5979631121dccbcb1dd10ed65e58f6687232f2c721438d97963b4a1c4cbcb10c101465e5805086ef2f2c44b4369979620ba1b3cbcb0c010d965e587c486c72f2c3d7435797961f02192cbcb104d0c8e5e5886a86332f2c3fb4317979621fa18acbcb10890c2e5e588c085ff2f2c45142fd97961d6a17acbcb0eb10bce5e5882a85d72f2c3f042e397961cf2167cbcb11510b365e58884858b2f2c45342af9796203a14ecbcb11750a665e588c885172f2c3eb42839796215a140cbcb10f109f65e587ce84f32f2c43e42699796211a132cbcb110109865e5886e84bb2f2c40e425997961ff2128cbcb100908fe5e5881884632f2c3f7421f979620520fccbcb107d06ae5e587b7104621e42d68874830b08e41d541198b5611342cf868f05fe08e411d81ab01f2026a065c349069606aa02ac2db09e206fc12e403d8436046415680cb084e05cc5e5860309e200f416d805516cd00f65e586030079032e5e582ad0232086c065860302e600f2065cbcb055a04640c2821b0c06032c35c8e53094a07e2065cbcb043e046410d8603030a132c1208251094a0b6c02a823114b225c41328a8d02e6242c0658d42846308bc2b782db00aa067c13e89710142263210fcbcb0232086c30184cb0b1e11dc4f38516823305cc0c2858b11323a142e284ef055a087c265856f01620e744c08118843f13bc2e284cb007e30c210dc28b127d085e11c8e86841f08b42dd87250e461bfc3088f24841b139c7608e5882af16142408c9881e7055c4a840ef81de03ca104c19704f1081e07b8bb881d7258c2f940c181d602b4060420389ee02f2014c029004a0f320eec135103d02ee07881d880ab015405d41d9882208ec11c809a83971c5465c8504835739cc20841a5845a0b1414b41a3838e12d20ccc0c508e9060e1ce8943021a31720b8c2b712c9057615c8ecc815702ac561415582da0a0c173406581da0136032804c82a30ab4001409581ba02520a5c2ab0005050616280e5053104fe2bb8395092639b209ccb2b0bda2ca209ac0090f6104ce67b879a825f03944d987110416122c0974131856e26cc1ca8eb50e223c9a097c489078904b625d8268825712a40ee8dcd03cd049e26f84dd0f49045e2c0845e804f26a454886c1025a0554513401988f213d446780270632066400c4113821a0112088c727180d041e726823c81d30afc1f340d98c12302a057cce300b6276204bc5630e2616142cc85b4807b025c074823101b22584151851f0ed2132c72b89dd19d20cb401e80af064e0bd2074c68d012f02c411880971e5d036608380e901b20cbc02241079c9a05ca074c58b046215bc2e482cd0a9d03662e488be8197180c38a402f803a007c017896b148e032c222870d003a007c0178a4712d6032c222801b134a076406c83290a3d032e065801d003e00bc523896b0e962fac52480e9065a03641908a6508ba114452e40e997a211043ac40d98e7e0074017896b0ea60ca453083850e85032e06c873f019615bc00e802f14c60abc3ac84130e8e00044a1868d0ea50366017801d003626944b5836514c20da406580010ea614744b3874309e2253c4ef40cb803a007c0178a47003607644d2402f805e045c001402f8036007c4dc80030226075c00d80cb00c626dc001801b021a26bc00d802f05c2375c4e2825f1359032e00d80630196270406c82e3136d036608980028197018c08b8111027d03261cd86ea817b072c053820f042902ee103876f0ef902ae5698acc814b1714130408f8c02000a046c70d06623102044c57b072a337438885d3090a122466340878436087c62840838afe2402040c33912120e6203fc4c30676085a03ec437062901e62e0894880ef3ae416740738ad60fea038c05b0b4500b62b5802c80d7151c0c1406782a202ea02ac2bf0bed00ee2e4823e807315f447740378b8222e201ac5430b6500b6185847d1ded00ae29c8138800b0fd42e289bf0bfe2fbc12c82f2800700b4001803b15a9000e5ab8039006e2d3c0018a8b000a0f245a2802b005900160168003151600d40028a1d00e204cc03589c2800b3db401a81251ad200140904035800600d4545402d805a000c5458005017a295a016c037169e000c545800514ae021c064802507922d14052863f005a372c033402d80062a2c0028a57005a2b5403f8940805b000c545800514ae021c6e7816b00062a2c0928439024e04bc5568b3f005a32e201bcb57065e2d2c0018a8b000a295c04380c9006e01540398141020e28744e183d916a501ce02a8037000601e40928cb9087101560018a8b000a295c556805500e62b5202acaad006e01e40018a8b026604d450e814b167d00de0f7800514ae000c545805515aa00dc5568073824e250201bc1ef00e600dc02a8ad500062a2c0ab807700f1))) (q (ReplayFast.packedGroup 6 0x2a13dc8f3001509ce713800a84df36b40054255990e002a129cb9900150906626800a845311c4005422789f21f32112c5ff0015083e289800a840f13c4005420589de002a101c4ed001507de265800a83eb132400541f1898a002a0efc48100150736113800a8397145400541c789f2120a0dbc38f001501b603682c6835b154c2ad880c83470e74618834d0345069e2ad820e80ff0adc03f403b838e00ea0cfc56b061903de16a80f6830f119c15741598b8a080a0a8c553034d00362c8800c825703ec0e640e387fe218a050c0250ba100ee0078e5c8017002c01d80a110861f340a540a1801607fc41a400b80160284405400b825608b4185855b0016038c0728cee814302c415680030bb23dfa01dc0e300160c2c15f803b1812179c29681508077038c01d800b061632c440f808d107a0834412403b80761c8c308830b0016302464a82ab04a608f4001885d040e3dfa01dc23701c604941858cb318b20afc6708e5b04aa15c422d85630ece00ec3df889507ae02820a8c4131a56184c39041338af20b2a071c0e3009604cc09bc41d11c60ee2099c1370266011c185812b1186202c6c085730e222e6c7798874826f038c1cd824102660d9c02583c7018a19540db413381c604cc1fa8563199904ce07187cd065a0b72071c04b0616002c07188530826222c1ca87210c261c6c185800b082604ac2e940e38016222c1ca812b0616023445784290ab2038c2e28875067e07fc41a858b02661c6438b871112321af43e5840509ee0a4c45b819d08c222c2099c12b0b9e0c2a071c88b020e0c2c04688af0ab2230c095830b0e16142206fc0fb0a1d002e005889f1dae037c0ef8eda81bf038c77182b101bd038e158830b0eea038c3d0813308b61e54023879b097e1e146f3413386161dec139845c81c70c2c1588775082e2f640ff8ce70eda1dec23a878081bf0c2c461880b058220d2047cddd056e0a141828041013a0b940d4863f02de19bc112400b913e222c005808312be0c2c05d808f055a202c46188f71069002e09b8ee30266210c185839d0b8e002c468897f192a1c5c36a80df103608bc3f886bf016223640d6804681bf0c2c64a8711179e1e8415b8ee719761f5406e81d91c82011c4ae88d880171e8415b87650ec60c2c2dd808d10ce130c67b881b0ab608b47738d8111fa33443ea87170e221a2c38380dd01be038c3398bcf03b2390414a804711ba06ec1428287072e002c1234133861609cc0a8877b11ee1dd43f8879d114204ca0a8c30b1cb61c8c3088c9502b205445ca808d01ba3b7441e415986160e742e384c31742173c023855b0d7e07640ac87de82a30c2c3088c951042217447b8cf70fd602344094137809607fc41a82b702560e7444c880b045a0c2c2ad8ee719a21f2c06e86e903b23dfa095c30b097e19f4457808d8c1602b45dd8187183a023204fc4790765005600a815081070aac04f40298afe22cc5f780290452018a014c02917de04dc4458029026e15fc459821d0f7900be11b868e8053302c0148bef116e04dc027857f126600a4102813718162fbc45b804f053a348420688088053081409b857f0bea135c24d88b317de302c014830b0502013c188802f16be020c23186f30db61bc409584ff0972111c2cb412b893607c40fa8b01144a253c095408396f6020c043c4650b2d00be09b8bef061615fc2fa849b1166302c008831f064e005c180819f0b2e119438140298afe00a41938c98805311541028bef005221d400084a2805304dc2bf81f706662fbc2fa84550926072c77e81250ac616bc2be8205094e126c2e2859306221bcc5ba86df0db61abc378827b072615341e68029019e09bc5ba802f07622dac1f886b706622dcc1b583510cfa214c0438e7c84f7158c19683ba839715fc2b185af0bea129c4598d110b8a106c2c68df3009609ec08281ca892715fc7a8433388aa04dc5f7804f10ea0c441998b7a88ab15fc2318c9883ef081409b857f0bea135c4598bef18162d9422a849306222ddc008831f145e005c0fb819f160d11562be8b89064e2ddc1888875009e12ec24f845503e23484609855b0fe9128e20687f4893f3cdc36c449388c621d40278465010621c2102c137040a013c2bf88b30bea126c253827d18161f243db84930de61b6434a83110dbe1a943ec87b509ae12ec36d86f109fa0e0c24f808d0f8d127e2ac8e671b49124e231846501061f1a102c57f11662fbc3e541379a22107402582051a2210742bf88b3039601b409b810511d90816688841d0b8a0812242c3e905720a6222bc18f08ad0f6664a8d83102d09a61ec87b1057a09a222ccf7f00c50dd62c784588497130c4788f748227041408941838ac6060a0cbc4f90f9a2e0a07bc6e9033a356c1ba4041845a0a1465d82e70082091a050cd3505920a7c08680f70142065c4c341b19e820a1423182e705ca38ac0b781b10302187c125447f8e3a1cac5d7447d8572117223bc0dd03b111d615a85bc88cf1f9420987fe88a323b40224207853e08dc2288207030e232a180c47f060227521d7c0b10ade0e7449d43a780922262035c3a7183a01aa024c05b075e02c40248c3088bf158c3b3445d91fa1c8c2978c61175d114626782291c91112e50489dc888b2b9c7a78b648887128c250849f0766141c33144418ae61c5c3928cdf0415) (q (ReplayFast.packedGroup 6 0x12c01982b70afe26642b1830708c61a3c115839d113208e411d81d9089a037407c82f7052e0b0c328868107121b5c15781010b2d00ce0ff83e8801300140ff808717b200cc0048079103d00ce04386e917b2108407b803305aa13dc0ff857f0b8a012c15b82ff01ca00340378dfd072e18dc557408780960a0417f8087043a09f2043c1ff07d2062413e40338842171444c8033079e23ac69040798b8a13dc37482d50019001600e8273000a1082038c00f046101be15782ff05020e24038806f0d0236ca038c087053901be37088c7055e165c141855d07f5019e1ca812e804f30c444c40239e7629d400ec58b003a17141ce856b0a9e008c4af80270ad60e7462e823901f2101c33c8aa70585009e00e85c5073a15ac0c2854e804717141ce801d0ad6153c20b8184803b081400e8023004e019c03785c5080e01c40fb83b880e307440e9812280df007401183bd073a009c0338407154e19e40fb81c10149019e1028df30942234c1dc838f0779009e00e841b02e500764af81731bd603d44af8023003a009c1f980c6804f0714063401d840a022c2fd82730482257c02583ab1bd6008c033810f00d20a34219801d0bb6312c25984a10752033447082170336079c0de831f0396083c069897d0d3206cc0378071004e0d540508997071501c600e8ce70ec20f84121811c80df25f40698adf0d4e26d2034c2d51971019e02581231ad21522011c06912be012c037810d00460eac20b8ddb00f1008e102806900de04344af810b073a171403883c718922b1420b8e17056612cc04d825f00ce09ac1338bd91d520fc41d88cb906ce0c9c0e58023124602ac4be813910ca035c1388b4c81370e742e28313076e0dca038c39d00d201bc086895f1ca601c4204804b00f301e4717829280f30e74034806f021a257c729807105121022038c95f0096101c633854880df257c0568069040a17146f98deb013612841a584171ca601bc2f6807080df012c1f7806f08622412038ce53009632744b9406992be05ca028cf3b16cd001e2668415000e37dc36440458556006411281c302e601141f8810b08a201140b980fb003208942d5805108461e2a028c3f50031011600c83f700a200642d28173044a032402240518b9200641078da31d22025a00cc1c3055638ec06140139eca012a007c05b00a2158c0798013001e0bdc1b68331044e0412007c013001e086411e82e909720064231854105d6097415c858901521bc429186970875006602883f7002603cc2b182270b5d004e007824d00e2003c02889990b8a075c2b184f711620d1c00980ad02fe09d2009c17f130d003e0348051011a016c26a8079037e079c0c6800f0026006203cc06901e601c402882e9011a016c26a80590bae01e4230837080f3060417b85dd06c601e42318321022d01e625c843f1b52399202cc56300b607a41b088c500b20c0c2588c65186212ba034c0f300a2158c02d806903d20d844628059060612c46328c31093901a60798071047a0144174808d00b613540c085d703aa040c034868506e20db419a8383023e089c03c82d5042101e603c83910f5605e43d64079897210a475586ef0dda184403c841905d5047e2b18105865e16ba034c2f700e2075404685d703020ba425c805b09aa177411f821f09b210fc34b86f109fa39941c183911b163c34108821305a601a2081c32d06620db2079c58500a101c602880710127089c0014071811a016c0bd80711332056c2bf85c5047a158c02d84d50896024c09089431302050c0a28f328127016c225808d09aa02b40828c6503d62fac1268993070d01c64cc815b0afe171411e8563011a016c26a8123023e024c0388c6503d637145f58d79001e1a3c1d881030d0a09340798ea685d302344034051811a201c028815194ea000a028c4b9101a11ac0468151047a016c26a8a7505d2331421e82f703020dc41b68ced03d20cd41c1836904320cc428186ef0dda18445cd85cf05d60c641d283910dd20144779825c85d312e423586d10d2e2e6c37887170b9e0bac73283910dd2268412e419d9e06067413e421f847e119410f4293950627944fc8a70851317b4001424995c628a454a8ab50a22244205ac4db1c6e0ba4172850101ae02d47914191873a369c6f58df30a1e0f4c0c8406b84520a2201dc1350f6224c440f400d916200ec2108347068630740358e730e260032024c2ad0091051e16f814707a10676116855b05720922053c9a7052500c60ce8443171e0ecc018831d041e14fc05386168197171c065827a877711dc49b402f8b0a00ba161c987186202b416183ba836313e422c400b8362002a225c4f9089511d6715800a8887110c005405580aa002a01ec03d001506ae27c81aa82af055c00540ef81de002a238c4c100150296052800a81b313e406c40818102002a002c00500150fae27c83ea805b00b400544559dea002a03bc07700150e661cc800a83930724005444789f21b9a20ec51900150ffe455800a87bb13e41ee43f19de2002a1edc4f907b50f5e707800a87ab13e437a43cd89f216721dcc4c700150e5e27c83d4871f1c04005436b88f6002a1b3c92b00150d464a3800a869b1f9c005431b8636002a19cc33900150cce789800a861b391c005430b92f6002a07fc0ff00150c0675d800a858f3ae4005429391ea) (ReplayFast.packedGroup 6 0x1bb43ee881117623d8204acf3d00ba1eea045c6f9009e13dc2e281a11d7a39cc618809714e901a6002858b0076000c16b839700d2106c1b4828107d22494045827d03721b9414e84f3106e1a040008ddd055d022e17f8925072a000c01b8dfd072e162c27b808b0d86101400082af045a02542a885630ad6011c2cb85770852188a04ace41124a0a7417686e506220a445ad408b897a0d0441b829c80d30b5c5c68bd909ae0a046ca8337097a0fa4492827d053a17040dc842b0622126473a8ba30d4a1bb436c837b039e07cc09d403b826e001201bc33706760982001c283006e000c42c4037811601a400e85bb000a213402381370aa6212c1ca85770076082c69c84870c0e006467b881f08ce10d411680370a6e118c33b867508e900ee0458069008e001409b884b0aee007442683950aa621242dd87190e2e1c4436e86d50d7a1c3c04a8607109e10a47b8862110a208ac72a83c906b600ea04ac069003a21340028849067e04dc42582050e221af46e180dd179e1c642c582d70ad6026440f80950f6a03fc0df838110a1025615a86a319ee1f92045c069010f0894180800480d30014424895f00d2022c3638711179e07fc40f8001010e37743da408b83fe207c2ad8001010f1e8c23387330e6207ea034c0690ab6076a034c6f910960b6427b83dd097616ec3638719109a0cfc1a08e4110a1000e034808b010e0aac5d280450005022e6018068810f01a42f0807b844e052a034c81f057201a203cc5610746171c1b983f504ee0762034c81f0506178422e806908721f92034c283103e117410d87e480af37f41cb8b62807b116c00c403b8032207a019c14d029e0852018c5c509ee22c200bc01707d900ae1a284d50e1100a60d685ce80470964188823e803f081c0e683fd04a5002e15b8cd2801308bc0044005800a171445f822f0002002605882ad007a3cba002c0230096002c15b85c1000a011c00482ff055e0a0417e82f501ca36cc11682850aae0cfc343867f0d062f3c36a86130d1204fc202852d02e20b944a5828702de06a4138400980160014023802300960adc0d6802911fa0a1434586a105ca0864004802b01ca334c3438489097e130c0c0801f05f200c43da80b7109100c60578bbb07061f1c6828870805721b43e18e350496091425f842d109900260258005008e002c15b8023035a00a447e868b050a0b9c0b6816f05ca1c1c00482050b8a00ac07287470e921ba416a8bd908420f1c1cd8031113a15d44a9402b800a011c025800b056e008c0d6802911fa1a2c14282e5043200243438181073235a447d4029856e1ffc3fa80e50262038c29287fb030e1c4464a84d1100d0026011800b000a012c53a8047051e00242ab8e3f0dd206ac13e81530f85002600482ae8047002c00285c5003a008c045802902d600ac1a28ce719e6269c26a84b507aa17c4146825680570014011800b0116012c0148047003a25d415b8dfd00562df45b18033166a0a142ca82d5055e049c096403382d6012c12f891300d20352015c01d005638fc374807a80530074011804b056e011c73f8dfd02e62b8c0158397050a23f4345809c801b016c26a88d680170014005801d03fe00ec0f7821d049a06c2005c029000a003402382050b8a012c00c8823105a00cc16a87b100be002c45f84211052059440f81f512160ab450d400b8096208c3d8805f09d60acc416873b0aa608142e287dd050a07dc48580571062023403a881f1a72130c25587170e3a2b5c07086730daa1854296800b0b360b9a02bc1f70fba0a141598823105a0cfc0258c9512ba25e43628719106608640da86d700fa2ffc22a81e500ea043c08a81fd04be2842019c0190b16011c10285c504aa0e34210839b117e1f7401981ef0062077441984d112ba20c2019c047003217142c5838d084222fc3ee82851046012c10287b10576017c0fb890b051a283a014c00500320fa2006c1ff07d2011c53a81ff085e12ec10587170daa154c0ff82851d0620cc60582b3086d00263ff81530fe9001601480330012001425d81ff0096015c6c187190e3a19b433d86e10c2a003415d821d1c6a10347558f3902da208c39c8195105900360ff85c500f21ec409a84f70dd20b545ec800d103d01e602b8d830e222f3c2e2804b1b6601e43e184f70dd20b545ec800d1e0e213203cc0571b061c445e7804b056e255424b84911b661c6433d855b06a601be10c87c310da170c47d405783fe171402580570f5213dc37482d517b200343ff81dd00fe1f9202bc4bb0fba05f400789ba805300cc004800503fe00a43ee802b0976012c15b817d0f520b545ec8edf1262015c6fe8183167100ae1c18cf3137500a600280091b061c445e787190dc2156c0ff84bb009600a4015838319e601e40f1402b83fe3aac280803b092201ba014c08708c6156c0ff84bb0096086410e84fb00760adc66980dd013600a41e68df28053012c0ff821d00760adc25d855b19a6037410c8d830e3a1854014802b009e015c04a402b80960adc2bf83070a7a00ac2f685b7065609fc09482e680570374205402980520dfc59c8119009e0b7c79f8da3022a1584015840f0bae276204dc6e905aa2f6449888fb0232015c6fe81471e7d021e206855b03fe12ec025803b00f30adc23b8cd280df0adc4aa403380020012004c009000a)))) (q (q (ReplayFast.packedGroup 6 0x2ec439386e10b12122c019c2af12aa0fa2011c029001a012c01282bf00460874018872b0c2a0b9413f85630b0a00cc2d8403181d2012a011c00d004a0004014802300960afc26d803706ee00c4088403787660ed43d8857b196224dc23b83648063003401280010052008c02584db00620ddc4198cb1126e11dc1624031801a012c01280010052008c1bb84db00620bcc658893708ee0b32018c3e9001a012c01280010052008c1bb8031006b32c417f4033930a3cfa018c6e109b600c4679838304b60eec65b81f8806319ec001803110be0c92018c4db0775008e02582bf09b60bac12c823302c61c8c395866d0cf62ec430a890706c60ecc18c80230fb201c2014c001001a012c01282bf0bc2030c0a8802908c600c432084690e4e1c8c395866d1762185401982eb047e241c1d9839080670afc320872b0c2a1c8c5d887250ce611b423583e90aae0c144aa80410376198431f4031857e203418a822d19620b440f682cf02c60e7406e828b0cf62f0c1d98003062e0f8c3ec4029857e011c32087270e4a1b8436a8969001e000c4638318804b0004006800505320094006804b00522294018808d001e0f643888bcf1b6620ea018c3c5006100a625d804b0b8e0e740198003001607646f9850f00520d2c1a486170e3215ac370804710f6246c45a400b81ba204441d855b001500ce2238cf2806312ec2e987110f6620ea012c025097607fc11e82ab0032070c7718003114a104c19d85d30e221af411b82a301ba100c1c9845e804b0034025823d000607fc155829f0d9605dc132402189b638dc24682e709fa154413f846307d50036018828100660004018812500860bd417e82af05320a742bc8035045a0ae46dd865d0d121bb413e80b5001a24940108920801b0fcc012800c8043123c24b822d057217f414a400d8062008419a8957006e0034001402194ea2fcc16980430062008479e848500ad00860218031009a0e5c6fe8021083e065a026ca750066010c01883db011a071c026841f171501360008591051a066429f8c00804b158c2c181988043010c1138033006201841cd8003072e12f401082dd08c613f406286ed07ca2e6c34f830f06f209e462c82648043010c1138031072e37f45be839b1dae0f1c09280c510ee2a54190805d004a033c05f8b6f03621924010822304423142019ce41006200cc13e4043808600cc01886e904f9010e0198137009e00c40ff806914ea056c13e8065011500ce0198137006600040188757006a07bc13484df0532010c2f44033800200c4019804d006a0a6415a837707ce010e3918bb11bba010c18c404d806207fc02783e9006207fc034858b05ae000400782b50372087426f8ddd1c9e0c244e44033806600d40008031009a0c64191808504c901360198035056a000401882991872010e15a81b90e4e1c8c3708bb11e9a255404c40358062300c1f440338b1e000401881ff09e6062c0c783e903720ad4021866b176225541574031812a1b1c38c86e1009a137425d80310066025c03e85d480671b1c3888b9b180631645e78b9b1ebe20ca018c0950d8e1c5c38c86e1009a137401880330976229402c8353039e13fc1c18003020e016c26a808d06da0dbc78683030136397c739809d10822354466835b0ac616144df87d30a9e224c1698034813b119445e409b812a1b1c02684dd09761c6437084ff06a6073c001805b07060db46c5846306420dd202cc04d012a00cc01888a50d8e1c6425d821d00b2104c001808d0fa222d41fd84650535025e0df8d7e80b3087402c8003020e00cc01888a5009a025436387110d7a1c3c113889110760fcc1e5814901660aa202cc0330062229402680950d8e0cfc38c867b0d3a137425d8125070a016204ac04d012a00c4000855b012e02660078002812f173440840958ab601340188033024a22940008401012a03f43ed40958ab2156c00088010a52148c2a884dd09760cf415c85e51b76301c24b869b0dda003c2678727000619ec1c2835c8127156c00087f280fb300c0ae406f85720a5a026c04d006201ba03dcc030f6101be04982ab1045013600087f51b0608b43888bcf0be61edc01881bf05a6360c38c86e10ab612ec43d84db0572317c6178872806300cc2dd81ff000200c443687f51046156c6c1822d0e2e1c445e785f30f6e0b6437c8869072a1124439809f01b100c600081ff006612ec26e804d00f61c64388806f0dc22f3c00187ff105a08b42f987c309ee0b6437c8031037e220c19a8c5f0702227203dcd830ffd01be1c2833709ba1c6433d86e1039e3d34037404d800201346c184ad0832104c1748002809b1c6403d800300b6013203dc6e10cf61a7419f84dd097604941c28f4d082601661af82fb06f9013609b81ff09760134414835b00f61ef2026c0010e32003c2ad87110d7a1b7419f84bb1b860374046804d00b20b5c02380d90c563c3c1fd88ac80b3023437086dd0dae000404a87c71a961f2403e824d00b1025625d8eab0706243a026c031009a0d0c045407b80620d0c1a3808a80670004019806383fe01ea019cf3d12be00cc00183851dae078c1e189bb11ee21a2019c95f044e3cf4031821d0432089c0788deb1be637f425984a7012a2d8c1708ec900662b8a04ac0f107f205840af814f0491018e25d8063012a0d4c280855b0dde) (q (ReplayFast.packedGroup 6 0x6c00e804b05b60aec65c80dd07f223b479d8047088a2964510877107be2714068805f000e0d647ab88228023001400d80210096109c15d8011004604ac16d82ad1679008e002804b084e007400d802305b601b4411886911ee1fd2011c00501bd0046002802100960aec213844f0036224443d805f0622004406f82da80232d740088a1e8043001400e801b024a020c76483af00421d7c3ae883b112220440d780bb008d008604180f109ca10ac2bc8c050e4e2e546f98003066a130c1658f1b0fb9007600e83e90032006c00e802f07d10076002801b04fa0a6400e80470402008a00ec00503720a3c14c82bd0ae634fc3918bb1075e00ca00dc0050002006c79d8047001a3b2400e829907d209f42b984e91dde06e439387250e4619b436a8bb103ee00cc1568cf701621ae42cb827f1a92134c14e84630b1e107200ec005001a3b2400d80470aa6104400e87d110760ab4408822d1bba38d446f867f097e0f1433988f911690076002801b0822011c0068ec90ae6154c156801d19aa13a43d8819d0f51007626184bf00060234418819d100d006e00e801b0002164c010800e804707841574021879614aa00ec01b0002164c007807b003a20b400283e91076164c7ae8c090e46000c30880730fc5007600d80010b261d5c007401b8002164c007801b00fa00840068829105a0fa400e8c1e804300140008593001e006c1478ec90042008c19e821b098612fc001845d04de201a011c7bd0f86022460f83c90e4609bc3088c950f8d0086492827d0af61974011401b800a003441d82991122229410d88110ab608b443d8ba9000609bc02d88b5039210a425f80eb0fa1003e023800f001a012c00d802105fe24941f481410047086c15740218036012c0108883105a396c47b87230ffe184464a8cf7113500864d588291cb60076044872300ea184413787e2803700140258299114a224441d82b700fe26cc001871104de1fa2007c0050096011c2b1839b126a116c10d800f10760a644528811045a36cc2ad86810cfe1c7c36b86730e3a0a9c001819f077e333445a80a305ee12fc21d85a7048d003e025845b002e003c01482fe802f1ffc65887dc801f012c22d8017001e09bc1608074801f012c22d800f196220c41068822802f012c22d800f196217bc411400f88fa20b2002c001000a021c0234005800a00ec000801d002e154c2c5800f0036226411783930042008c01a886d041600dc01c87c31c822272011c01b0076005c2a98ba90045008600d82a1000200ec1e38017003a0084011c0310005006e01d80170aa6008c0128ba90006023400080170aa6164c01d8023004a2ea400185770032016c3ee88310036257464a88330e2e1d442c3402580020074006882c8047005c00081250076007401387470e921ffc0d782b50f86008c44d895d069a2272011c001003a21b4102803b078e003c2c5801703e215ac01181bf004a22740528003066a2e841c08718804f00ec00b85531752000c04680270002005c2a9812500762ea4001800f100e1d2c3a681af056a01dc3e3402780760e5400780170aa616ec2bb8429097e32543f687190e2e1fd436e86ab0dfe0d6c7b8822b0f520a944044017850200f405882ad002e009c00081f7040a1714076803f024100f6000801d05fe00ec19f859300320fa41ca81250aee0abc2ab8285045a1254073800f007a09f43388c7713623a9201ec03b0002007417f83950b7e15dc1a6833308ae0a7201dc03b0082000400e892511061fec44c83930062000c209803c808300ec020800d1051010601d80410aae0a14002800f10d2010c3de803b0082000400e85c503ee073413d834d02b22224012857512ba000c17788870742118c1ff4043800200744418245056a1c141258181097e000c5dd8886808300ec4924031800207d410285c5006100f66978bf10e4100de00082050b8a092c00181f5009100d600082050b8a12dc261800300630ab41d34025834200040fa82f100ca27dc61880c0804708a41a8832107ad0086229882880370c840db836c801f0b5c002400d800200646018237177201140ab400180c60004007801b001a012c01282bf0baa11fc294855b035a1c7c3ee847700dd003e000801b001a012c01282bf004217542ad800e8043009400d800d00960afc2ea8025001a012c00d800301220afc26d85270a4614a42ac855b035a301440087db0e4604f43d384731006024c00d802509b6003402582bf180a1c8c5d8806f0976179424b872b0c2a1c9c370867b012217841c281cf02ea248409480210ff1006e0008025001a00c41578023006a006c006804b0e4e1c8c33d8bb10172037401b812905fe36740018175050100de006804b00461cac30a801b004a178411382bf05ce24e413f8c9b008d008e01183e8806b008c012800d009600a665883e8804700f400dc001001a012c01282bf0052006c1558237053e3b8411e8bb900060374011817704c2136c2f487231846161419d84050726158c46d402386ae036c1b2401b804a136c006804b057e17a439586150e462ec401480010bc2008c23180370446088411380430082108c0aa804d0006016c4eb801b00a631bc01a82e30c31013626d82bf0bd21c9c37088c70501010e15783e908ee0692020c2eb1962094201bc46309b6012c15f85e90e46) (ReplayFast.packedGroup 5 0x104479d8001000e081c4c88011000607d467388a5003220ec0728591157226044e3810f01010046002804b001a3cec1a78011078a2e1a008c005001a0a642618bc51bd60ac4005400d803200140238011001a00540258f650e5618543918bb10e4a19cc00e8f3b075a004a00ac005008e001c5f983e9090a046c1698050801b011c003800d17e6005400184c31742379c38884e717362f3c00d400d800a011c22086d50822007479d80070002012c0068339055a118c4b48016803b0044023800700023b5c0258f650e46184400e8ba10616000a00ec04700223b5c0258f650e5618543918bb10e4a19cc2e380071da2004e023800107d222fc1578557011d0046002804700020044009804b057e3d943918c23176200741ce80df08de0fa406e80b900120aba00ec005124a0bfc2118051003a0cfc140401d8096001c73682c907d1004e0028011008e001c5f9848505a634cc0288727083e001c16989250002081c4ab8e4105020cd4259838105390046023801100062e843888bcf1736001c0098bf30bc6006e7af88228023001411a8011002b011c2b984410daa011c2a9800700020b1c02d8533039100460028019008e154c2b98f3b0002001c103804b08460afc220899100a21b540e681bf04f60b1c2998c9d00aa2ffc00f826d04120632003c01b002a020c0028001003600740038011002a008410180f11d92009441d8023005622d40018559049621ea012c4e9040603c4012802b0006130c01382cb19aa1f742ac806b1061009e2bd831b1051009619e84c30056000a010c005117a020c419833d098612fc00188ad1dae2ef444488f7101100560088007003a006c00a80211dc620ca010c005117a0cf426184bf000632dc4564015800a004402582bb003a006c0108ee31076008c0028015000a22d425f8ee71021008e0028001040601ac0b488110b7a000a010c04b05760004274802104063b8c011883100d605a43ee8003059615cc2bd804700f220a2011cc950e222e6c61c88228043080c19e84c3014e000a008c005003a004476487b1004200543d44021800a11743e840119dc6006a003c01b000e004477187b080230014003801d0fa2008402582bf11421f1c2bc84e10002093c0084021800a001c3e88579003a0004601807b1d923de44508c2d0f8e069c008c7a9055a0dac20840078036004476b801b1dc6001400d801d0022012c15d84e50b8e0b6c0038d9d000637cc0c884a1094e008c485805f0041008e002887b02661fd2010c1d9000a3cec5104007800a0b6c00e804b0576037465c802100be001c50b4021800a21ec76e8822800f00140868109021e))) (q (ReplayFast.packedGroup 3 0x140038047001a00245f9883b00060e6c08d8591018a064a001c0050012001c023800d00020b4c14c85bb040e2244008800309862e8438c801312ae390443d8335068222f2009c005008e0034448801100060a645df88a480230024003800105a6002e0468076801300140068299008e001c00080111122002406f88a5177e03bc0014009800a0034008889100960a64023800110760adc03388a5073a11bc0098003098600240054013800a08d2008c0050022109402580071da20014023800d0532000400382070026000c5d0871d0c2a1c445e787170ce6154c41d82b1011e2042009c001014d0046002804b001a) (q (ReplayFast.packedGroup 2 0x164c0008005001e032c0034005800e0b4c0008207000a151c1cf81f7039a002c05e81a2800b001400080070006002405d82d30ac6077c1fb8f3f001a0044089816704c60cca008c0030002077c1fb8563000e0f041948470801b001c000800303be0fdc2b28563005a3d1418640098b0a158c1fa81988007) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21268 : (runProg 6 (evenMask 217) (s21268,get4 s21268 0) p21268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h47 h48 h64 h78 h86 h91 h96 h100 h103 h106 h110 h112
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21268 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5391,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1155,(R Z6945 u64 64),Z1155,Z1155⟩,(R Z2319 u47 47),(R Z3311 u112 112)⟩,⟨⟨(R u4 Z352 4),(R Z5752 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1405 32),(R Z7247 u64 64),(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R u100 Z2709 100),Z3594⟩,⟨⟨Z641,(R Z6062 u30 30),Z641,Z641⟩,⟨(R u100 Z1741 100),(R Z7617 u64 64),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R Z2883 u64 64),Z3839⟩,⟨⟨Z864,(R Z6658 u110 110),Z864,Z864⟩,⟨(R Z2003 u47 47),(R (R Z7839 u64 64) u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 Z3027 121),Z4998⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5528,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1200 32),(R Z7008 u64 64),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R (R Z2449 u103 103) u112 112),Z3357⟩,⟨⟨Z436,(R (R Z5820 u48 48) u112 112),Z436,Z436⟩,⟨Z1496,(R (R Z7291 u47 47) u64 64),Z1496,Z1496⟩,(R u117 Z2740 117),Z3682⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z6286,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u100 (R u68 Z1848 68) 100),(R Z7681 u64 64),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,Z2911,Z3881⟩,⟨⟨(R u4 Z973 4),Z6736,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u121 (R u106 Z2119 106) 121),Z3087,Z5053⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5576,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1288,(R Z7079 u47 47),Z1288,Z1288⟩,Z2585,Z3418⟩,⟨⟨(R u91 Z531 91),(R (R Z5848 u48 48) u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1567,(R Z7433 u64 64),Z1567,Z1567⟩,(R u53 Z2759 53),Z3737⟩,⟨⟨Z733,Z6394,Z733,Z733⟩,⟨(R u53 Z1887 53),(R (R Z7747 u30 30) u64 64),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u121 Z2936 121),(R (R Z4487 u48 48) u112 112)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z6838 u64 64),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,(R u106 Z2186 106),(R u57 (R u53 Z3123 53) 57),Z5283⟩⟩,⟨⟨⟨Z302,Z5696,Z302,Z302⟩,⟨(R u91 Z1374 91),(R Z7162 u64 64),(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2665,Z3493⟩,⟨⟨Z612,Z5869,Z612,Z612⟩,⟨(R u32 Z1614 32),Z7477,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u53 Z2817 53),Z3799⟩,⟨⟨Z751,Z6514,Z751,Z751⟩,⟨Z1949,(R Z7784 u47 47),Z1949,Z1949⟩,(R u121 Z2974 121),Z4683⟩,⟨⟨(R u86 Z1119 86),Z6901,(R u86 Z1119 86),(R u86 Z1119 86)⟩,Z2237,Z3211,Z5338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5398 u48 48) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1163,(R Z6970 u64 64),Z1163,Z1163⟩,(R Z2342 u110 110),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u1 Z392 1),(R (R Z5797 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1418 u27 27),(R (R Z7254 u30 30) u47 47),(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R u53 Z2724 53),Z3614⟩,⟨⟨(R u78 Z681 78),Z6094,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R Z7632 u64 64),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,Z2893,Z3860⟩,⟨⟨Z899,(R Z6672 u64 64),Z899,Z899⟩,⟨Z2046,(R (R Z7851 u64 64) u110 110),Z2046,Z2046⟩,(R u121 Z3037 121),(R (R Z5022 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5552 u48 48) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u96 96),(R Z7026 u64 64),(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3375⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z5835,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u78 Z1532 78),(R Z7306 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u117 Z2745 117),Z3696⟩,⟨⟨Z707,Z6306,Z707,Z707⟩,⟨(R u100 (R u68 Z1857 68) 100),(R Z7688 u30 30),(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,(R u57 Z2918 57),Z3885⟩,⟨⟨(R u4 Z982 4),Z6758,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u121 Z2126 121),Z3096,(R (R Z5201 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R Z5656 u48 48) u103 103) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1313 u30 30),(R Z7106 u64 64),(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2608,Z3427⟩,⟨⟨(R u4 Z548 4),(R (R Z5852 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1590 91),(R Z7443 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u117 Z2782 117),Z3745⟩,⟨⟨Z738,Z6422,Z738,Z738⟩,⟨(R u117 Z1914 117),(R Z7757 u30 30),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2942 121),(R (R Z4623 u48 48) u112 112)⟩,⟨⟨(R u117 Z1064 117),Z6858,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2198,(R u121 (R u117 Z3149 117) 121),(R (R Z5293 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z329 u67 67) u72 72) u103 103),(R (R (R Z5718 u48 48) u103 103) u112 112),(R (R (R Z329 u67 67) u72 72) u103 103),(R (R (R Z329 u67 67) u72 72) u103 103)⟩,⟨(R u91 Z1381 91),Z7179,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2671,Z3536⟩,⟨⟨(R Z621 u14 14),Z5986,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z7486 u47 47),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u53 Z2821 53),Z3808⟩,⟨⟨Z755,(R Z6538 u30 30),Z755,Z755⟩,⟨Z1969,(R Z7796 u64 64),Z1969,Z1969⟩,(R u121 Z2979 121),(R Z4926 u103 103)⟩,⟨⟨(R u86 Z1126 86),Z6910,(R u86 Z1126 86),(R u86 Z1126 86)⟩,Z2242,(R (R Z3235 u47 47) u64 64),Z5358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5402 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1177,(R Z6988 u110 110),Z1177,Z1177⟩,Z2347,Z3331⟩,⟨⟨(R u65 Z418 65),(R (R Z5801 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R Z7280 u47 47),Z1461,Z1461⟩,(R u53 Z2729 53),Z3633⟩,⟨⟨(R u78 Z689 78),Z6174,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1782,(R (R Z7648 u30 30) u110 110),Z1782,Z1782⟩,Z2902,Z3873⟩,⟨⟨Z930,(R (R Z6708 u47 47) u64 64),Z930,Z930⟩,(R (R (R Z2080 u72 72) u103 103) u112 112),(R u121 (R u91 Z3041 91) 121),(R (R Z5037 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),(R (R Z5566 u48 48) u112 112),(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨(R u121 Z1268 121),(R Z7034 u47 47),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 (R u117 Z2544 117) 121),Z3384⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R Z5840 u48 48) u112 112),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z7369 u64 64),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,(R u117 Z2750 117),Z3725⟩,⟨⟨Z713,Z6326,Z713,Z713⟩,⟨(R u100 (R u68 Z1863 68) 100),(R Z7704 u64 64),(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,(R u57 Z2926 57),Z4265⟩,⟨⟨(R u4 Z989 4),Z6781,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u106 Z2171 106),Z3100,(R (R Z5228 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z5688 u48 48) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1328,(R Z7131 u30 30),Z1328,Z1328⟩,Z2623,Z3446⟩,⟨⟨(R u4 Z557 4),Z5859,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1595,(R (R Z7450 u30 30) u47 47),Z1595,Z1595⟩,(R u117 Z2787 117),Z3775⟩,⟨⟨Z743,(R Z6446 u64 64),Z743,Z743⟩,⟨Z1935,(R (R (R Z7763 u30 30) u47 47) u110 110),Z1935,Z1935⟩,Z2946,(R (R Z4655 u48 48) u112 112)⟩,⟨⟨(R u86 Z1104 86),(R Z6873 u64 64),(R u86 Z1104 86),(R u86 Z1104 86)⟩,Z2219,(R (R Z3181 u30 30) u64 64),(R (R Z5297 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R (R Z5732 u48 48) u103 103) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1387 91),(R Z7192 u30 30),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2693,Z3563⟩,⟨⟨(R u78 Z629 78),Z6010,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1698 65),(R Z7554 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2836 117),Z3828⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z6600 u64 64),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1975 u110 110),(R (R Z7814 u64 64) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2999,(R Z4941 u103 103)⟩,⟨⟨Z1134,Z6923,Z1134,Z1134⟩,(R (R (R Z2268 u36 36) u42 42) u48 48),Z3257,(R Z5364 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5410,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1182,(R (R Z6997 u30 30) u110 110),Z1182,Z1182⟩,Z2440,Z3351⟩,⟨⟨(R u65 Z427 65),Z5814,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1471 u30 30),(R (R Z7287 u47 47) u110 110),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u53 Z2736 53),Z3651⟩,⟨⟨(R u78 Z699 78),Z6238,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u100 Z1794 100),(R Z7659 u64 64),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2907,Z3877⟩,⟨⟨Z956,Z6716,Z956,Z956⟩,(R u57 Z2102 57),(R Z3074 u64 64),(R (R Z5041 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5570 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7042,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2576,Z3412⟩,⟨⟨(R Z514 u27 27),(R (R Z5844 u48 48) u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u32 Z1557 32),(R (R Z7396 u47 47) u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u53 Z2754 53),Z3730⟩,⟨⟨Z722,Z6350,Z722,Z722⟩,⟨(R u53 Z1877 53),(R Z7735 u30 30),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u121 Z2930 121),(R (R Z4393 u48 48) u112 112)⟩,⟨⟨(R u53 Z1038 53),(R Z6805 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u106 Z2182 106),Z3104,(R Z5263 u103 103)⟩⟩,⟨⟨⟨(R u86 Z264 86),(R (R Z5692 u48 48) u112 112),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u91 Z1368 91),(R Z7144 u64 64),(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2660,Z3470⟩,⟨⟨(R u4 Z564 4),Z5865,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1599,(R Z7460 u64 64),Z1599,Z1599⟩,(R u53 Z2807 53),Z3786⟩,⟨⟨Z747,(R Z6490 u64 64),Z747,Z747⟩,⟨Z1944,(R (R Z7768 u30 30) u64 64),Z1944,Z1944⟩,(R u57 Z2951 57),(R (R Z4665 u48 48) u112 112)⟩,⟨⟨(R u86 Z1114 86),(R Z6883 u64 64),(R u86 Z1114 86),(R u86 Z1114 86)⟩,Z2228,Z3206,Z5312⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R (R Z5736 u48 48) u103 103) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1391 91),Z7200,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u100 Z2700 100),Z3586⟩,⟨⟨(R u78 Z634 78),Z6038,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1718,Z7586,Z1718,Z1718⟩,Z2859,Z3832⟩,⟨⟨(R u65 Z840 65),Z6634,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1998 u47 47),(R (R Z7831 u47 47) u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z3010 57),(R (R Z4972 u48 48) u112 112)⟩,⟨⟨Z1150,(R Z6936 u30 30),Z1150,Z1150⟩,Z2295,Z3261,Z5382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5392,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1158,(R Z6958 u64 64),Z1158,Z1158⟩,Z2320,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u4 Z353 4),(R (R Z5789 u48 48) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1406 32),(R Z7248 u30 30),(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R Z2714 u84 84),Z3595⟩,⟨⟨Z651,Z6074,Z651,Z651⟩,⟨(R u106 Z1743 106),Z7621,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R Z2884 u64 64),Z3841⟩,⟨⟨(R Z887 u22 22),Z6666,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2030,(R (R Z7841 u47 47) u64 64),Z2030,Z2030⟩,(R u121 Z3028 121),(R (R (R Z5005 u48 48) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5535 u48 48) u103 103) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1202 32),(R Z7015 u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R Z2450 u112 112),Z3359⟩,⟨⟨Z440,(R (R Z5821 u48 48) u112 112),Z440,Z440⟩,⟨Z1498,(R Z7292 u64 64),Z1498,Z1498⟩,(R u117 Z2741 117),Z3684⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z6294,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u100 (R u68 Z1851 68) 100),(R (R Z7684 u64 64) u110 110),(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,(R u57 Z2914 57),Z3882⟩,⟨⟨(R u4 Z976 4),Z6742,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u121 Z2121 121),Z3089,Z5196⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5583,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1302,Z7080,Z1302,Z1302⟩,Z2601,Z3422⟩,⟨⟨(R u91 Z535 91),(R (R Z5849 u48 48) u112 112),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1568,(R Z7434 u30 30),Z1568,Z1568⟩,(R u53 Z2761 53),Z3738⟩,⟨⟨Z734,(R Z6398 u64 64),Z734,Z734⟩,⟨(R u117 Z1903 117),(R Z7752 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2937 121),(R (R (R Z4525 u48 48) u103 103) u112 112)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R Z6847 u30 30) u64 64),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,(R (R u106 Z2187 106) u110 110),(R u121 (R u117 Z3136 117) 121),(R (R Z5285 u48 48) u112 112)⟩⟩,⟨⟨⟨Z303,Z5698,Z303,Z303⟩,⟨(R u91 Z1375 91),(R (R Z7169 u64 64) u110 110),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2666,Z3498⟩,⟨⟨Z613,Z5970,Z613,Z613⟩,⟨(R u32 Z1623 32),(R Z7478 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2818 53),Z3801⟩,⟨⟨Z752,(R Z6518 u110 110),Z752,Z752⟩,⟨Z1954,(R Z7786 u64 64),Z1954,Z1954⟩,(R u121 (R u106 Z2975 106) 121),Z4717⟩,⟨⟨(R u86 Z1123 86),Z6902,(R u86 Z1123 86),(R u86 Z1123 86)⟩,Z2238,(R (R Z3232 u47 47) u64 64),(R Z5352 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5399 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1165,Z6976,Z1165,Z1165⟩,(R Z2344 u110 110),Z3317⟩,⟨⟨(R u1 Z396 1),(R (R Z5798 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1424 91),(R (R Z7256 u30 30) u64 64),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u53 Z2725 53),Z3615⟩,⟨⟨(R u78 Z683 78),Z6110,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z7637,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,Z2894,Z3861⟩,⟨⟨(R u86 Z908 86),(R Z6674 u110 110),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R (R Z2055 u36 36) u48 48),(R (R Z7852 u47 47) u64 64),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,(R u121 (R u91 Z3038 91) 121),Z5026⟩⟩,⟨⟨⟨(R u4 Z145 4),Z5557,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1235,(R Z7030 u64 64),Z1235,Z1235⟩,(R u57 (R u53 Z2518 53) 57),Z3376⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z5837,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z7342 u64 64),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,(R u117 Z2747 117),Z3719⟩,⟨⟨Z708,(R Z6310 u30 30),Z708,Z708⟩,⟨(R u100 (R u68 Z1859 68) 100),(R (R Z7694 u30 30) u47 47),(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,(R u57 Z2920 57),Z3886⟩,⟨⟨(R u4 Z984 4),Z6762,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u121 Z2128 121),Z3097,Z5202⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5673 u48 48) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1314 u30 30),Z7112,(R Z1314 u30 30),(R Z1314 u30 30)⟩,Z2610,Z3430⟩,⟨⟨(R u4 Z551 4),Z5855,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1591 91),(R Z7444 u30 30),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u117 (R u86 Z2783 86) 117),Z3746⟩,⟨⟨Z739,Z6426,Z739,Z739⟩,⟨(R u117 Z1917 117),(R (R Z7758 u30 30) u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2943 121),(R (R Z4649 u48 48) u112 112)⟩,⟨⟨(R u117 Z1065 117),Z6861,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R Z2210 u47 47),Z3158,(R (R Z5294 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z330 u67 67) u72 72) u103 103),(R Z5723 u103 103),(R (R (R Z330 u67 67) u72 72) u103 103),(R (R (R Z330 u67 67) u72 72) u103 103)⟩,⟨(R u91 Z1384 91),(R Z7184 u110 110),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2677,Z3538⟩,⟨⟨(R u78 Z626 78),Z5998,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u1 Z1663 1),(R Z7488 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2822 53),Z3823⟩,⟨⟨Z758,(R Z6550 u30 30),Z758,Z758⟩,⟨(R Z1971 u110 110),(R Z7802 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 (R u106 Z2980 106) 121),(R (R Z4930 u48 48) u112 112)⟩,⟨⟨(R u86 Z1127 86),(R Z6913 u110 110),(R u86 Z1127 86),(R u86 Z1127 86)⟩,(R (R (R Z2264 u36 36) u42 42) u48 48),Z3243,Z5359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5404,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1178,(R Z6989 u47 47),Z1178,Z1178⟩,Z2356,Z3337⟩,⟨⟨(R u65 Z421 65),Z5806,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,Z7281,Z1464,Z1464⟩,(R u53 Z2731 53),Z3635⟩,⟨⟨(R u78 Z690 78),Z6202,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1787 u36 36),(R (R Z7649 u30 30) u47 47),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2903,Z3874⟩,⟨⟨(R Z938 u27 27),(R Z6710 u64 64),(R Z938 u27 27),(R Z938 u27 27)⟩,Z2083,Z3052,(R (R Z5038 u48 48) u112 112)⟩⟩,⟨⟨⟨Z175,(R (R Z5567 u48 48) u112 112),Z175,Z175⟩,⟨(R u121 Z1270 121),(R (R Z7035 u47 47) u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 (R u117 Z2550 117) 121),Z3385⟩,⟨⟨Z493,(R (R Z5841 u48 48) u112 112),Z493,Z493⟩,⟨Z1553,(R Z7385 u47 47),Z1553,Z1553⟩,(R u117 Z2751 117),Z3726⟩,⟨⟨Z716,Z6330,Z716,Z716⟩,⟨(R u100 (R u68 Z1864 68) 100),(R Z7720 u47 47),(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,(R u57 Z2927 57),Z4267⟩,⟨⟨(R u4 Z990 4),Z6787,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u106 Z2176 106),Z3101,Z5234⟩⟩,⟨⟨⟨(R (R Z254 u14 14) u22 22),(R (R Z5689 u48 48) u112 112),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1337,(R (R Z7133 u30 30) u110 110),Z1337,Z1337⟩,Z2634,Z3462⟩,⟨⟨(R u4 Z560 4),Z5860,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1596 91),(R Z7451 u30 30),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u117 (R u86 Z2788 86) 117),Z3776⟩,⟨⟨Z744,Z6466,Z744,Z744⟩,⟨Z1937,(R (R (R Z7765 u30 30) u64 64) u110 110),Z1937,Z1937⟩,(R u57 Z2947 57),(R (R Z4657 u48 48) u112 112)⟩,⟨⟨(R u86 Z1105 86),Z6876,(R u86 Z1105 86),(R u86 Z1105 86)⟩,Z2221,(R (R Z3182 u30 30) u64 64),Z5302⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R (R Z5733 u48 48) u103 103) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1388 91),Z7193,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2694,Z3566⟩,⟨⟨(R u78 Z631 78),(R Z6014 u110 110),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1700 65),Z7567,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2843 117),Z3829⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R Z6618 u47 47),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R Z1976 u110 110),(R Z7822 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z3000 57),(R (R Z4945 u48 48) u112 112)⟩,⟨⟨Z1135,(R Z6928 u110 110),Z1135,Z1135⟩,(R u106 (R u100 Z2270 100) 106),Z3258,(R Z5365 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5414,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1189,(R (R Z6998 u30 30) u47 47),Z1189,Z1189⟩,Z2443,Z3352⟩,⟨⟨(R u65 Z428 65),(R (R Z5817 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u30 30),(R Z7288 u110 110),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u117 Z2737 117),Z3671⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z6250,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u100 Z1799 100),(R Z7666 u64 64),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2908,Z3878⟩,⟨⟨(R u91 Z958 91),Z6719,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u121 (R u106 Z2112 106) 121),(R Z3075 u64 64),Z5043⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5571 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7047,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2581,Z3413⟩,⟨⟨Z515,(R (R Z5845 u48 48) u112 112),Z515,Z515⟩,⟨(R u32 Z1561 32),(R Z7397 u64 64),(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u53 Z2755 53),Z3732⟩,⟨⟨(R Z729 u47 47),Z6358,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u53 Z1879 53),(R (R Z7737 u30 30) u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2932 121),(R (R Z4395 u48 48) u112 112)⟩,⟨⟨(R u53 Z1041 53),Z6821,(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R (R u106 Z2183 106) u110 110),(R u57 (R u53 Z3110 53) 57),(R Z5267 u103 103)⟩⟩,⟨⟨⟨(R u86 (R u78 Z274 78) 86),Z5693,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u91 Z1370 91),(R Z7151 u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2661,Z3471⟩,⟨⟨(R u4 Z566 4),Z5866,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1603 u96 96),Z7468,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u53 Z2808 53),Z3787⟩,⟨⟨Z748,(R Z6492 u64 64),Z748,Z748⟩,⟨Z1945,Z7776,Z1945,Z1945⟩,(R u57 Z2953 57),(R (R Z4667 u48 48) u112 112)⟩,⟨⟨(R u86 Z1116 86),Z6895,(R u86 Z1116 86),(R u86 Z1116 86)⟩,Z2233,(R Z3207 u110 110),Z5332⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R (R Z5737 u48 48) u103 103) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1392 91),(R Z7201 u64 64),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2703,Z3589⟩,⟨⟨(R u78 Z635 78),Z6042,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z7587 u64 64),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,Z2878,Z3833⟩,⟨⟨(R u65 Z843 65),(R Z6638 u110 110),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2000,(R Z7832 u64 64),Z2000,Z2000⟩,(R u57 Z3011 57),Z4975⟩,⟨⟨Z1151,Z6937,Z1151,Z1151⟩,Z2302,Z3263,(R (R Z5383 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5395,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1160,(R Z6961 u30 30),Z1160,Z1160⟩,(R Z2321 u47 47),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z387,Z5794,Z387,Z387⟩,⟨(R u32 Z1407 32),(R Z7251 u30 30),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u53 Z2721 53),Z3596⟩,⟨⟨(R u78 Z679 78),Z6078,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1744,(R Z7628 u110 110),Z1744,Z1744⟩,(R Z2885 u64 64),Z3854⟩,⟨⟨(R u86 Z895 86),Z6668,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z2033,(R Z7842 u64 64),Z2033,Z2033⟩,(R u121 (R u91 Z3029 91) 121),(R Z5008 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5538 u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1205 u22 22),(R Z7021 u64 64),(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R (R Z2451 u103 103) u112 112),Z3372⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5822 u48 48) u112 112),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1499,Z7298,Z1499,Z1499⟩,(R u117 Z2742 117),Z3686⟩,⟨⟨Z705,Z6298,Z705,Z705⟩,⟨(R u100 (R u68 Z1853 68) 100),(R (R Z7686 u47 47) u64 64),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,(R u57 Z2916 57),Z3883⟩,⟨⟨(R u4 Z978 4),(R Z6747 u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u121 Z2123 121),Z3091,(R Z5197 u103 103)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5584,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1310 u30 30),(R Z7081 u64 64),(R Z1310 u30 30),(R Z1310 u30 30)⟩,Z2602,Z3424⟩,⟨⟨(R u91 Z538 91),(R (R Z5850 u48 48) u112 112),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1569,Z7438,Z1569,Z1569⟩,(R u117 Z2780 117),Z3739⟩,⟨⟨Z735,Z6402,Z735,Z735⟩,⟨(R u117 Z1905 117),(R (R Z7753 u30 30) u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2938 121),(R (R (R Z4527 u48 48) u103 103) u112 112)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R Z6855 u64 64),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,(R (R u106 Z2188 106) u110 110),(R u121 (R u117 Z3142 117) 121),Z5290⟩⟩,⟨⟨⟨Z321,Z5699,Z321,Z321⟩,⟨(R u91 Z1377 91),(R Z7172 u64 64),(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2667,Z3501⟩,⟨⟨Z615,Z5974,Z615,Z615⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z7483 u47 47) u110 110),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u53 Z2819 53),Z3803⟩,⟨⟨Z753,Z6526,Z753,Z753⟩,⟨Z1963,(R (R Z7793 u64 64) u110 110),Z1963,Z1963⟩,(R u121 Z2976 121),Z4719⟩,⟨⟨(R u86 Z1124 86),(R Z6907 u30 30),(R u86 Z1124 86),(R u86 Z1124 86)⟩,Z2239,(R Z3233 u64 64),(R (R Z5356 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5400 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,(R Z6981 u64 64),Z1172,Z1172⟩,(R Z2345 u110 110),Z3319⟩,⟨⟨(R u1 Z398 1),(R (R Z5799 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z7264 u64 64),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R u53 Z2726 53),Z3619⟩,⟨⟨(R u78 Z684 78),Z6138,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u106 Z1755 106),Z7641,(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2898,Z3866⟩,⟨⟨(R (R Z914 u66 66) u84 84),Z6682,(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,(R (R Z2056 u36 36) u48 48),(R u121 Z3039 121),(R (R Z5029 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5559 u48 48) u112 112),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u57 Z1242 57),(R (R Z7031 u47 47) u110 110),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 (R u53 Z2524 53) 57),Z3380⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z5838 u48 48) u112 112),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R Z7361 u30 30) u64 64),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,(R u117 Z2748 117),Z3721⟩,⟨⟨Z710,Z6318,Z710,Z710⟩,⟨(R u100 (R u68 Z1860 68) 100),(R (R Z7696 u30 30) u64 64),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,(R u57 Z2921 57),(R (R Z4093 u48 48) u112 112)⟩,⟨⟨(R u4 Z986 4),(R Z6763 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u106 Z2164 106),Z3098,Z5203⟩⟩,⟨⟨⟨Z225,(R (R Z5680 u48 48) u112 112),Z225,Z225⟩,⟨Z1322,(R Z7117 u64 64),Z1322,Z1322⟩,Z2611,Z3441⟩,⟨⟨(R u4 Z554 4),Z5856,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1592 91),(R Z7448 u30 30),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u117 Z2785 117),Z3756⟩,⟨⟨Z740,Z6430,Z740,Z740⟩,⟨(R Z1919 u103 103),(R (R Z7760 u30 30) u47 47),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u121 Z2944 121),(R (R Z4651 u48 48) u112 112)⟩,⟨⟨(R u117 Z1067 117),(R Z6862 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2215 u47 47),(R Z3179 u64 64),(R (R Z5295 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u72 72) u103 103),(R (R (R Z5725 u48 48) u103 103) u112 112),(R (R (R Z332 u67 67) u72 72) u103 103),(R (R (R Z332 u67 67) u72 72) u103 103)⟩,⟨(R u91 Z1385 91),(R Z7187 u64 64),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2684,Z3540⟩,⟨⟨(R u78 Z627 78),Z6002,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u65 Z1689 65),(R Z7511 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2833 117),Z3826⟩,⟨⟨(R u32 Z764 32),(R Z6562 u30 30),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R Z1972 u110 110),Z7806,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2981 121),Z4933⟩,⟨⟨(R u86 Z1128 86),(R Z6916 u64 64),(R u86 Z1128 86),(R u86 Z1128 86)⟩,(R (R Z2266 u36 36) u42 42),Z3247,Z5360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5406,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1179,(R Z6991 u64 64),Z1179,Z1179⟩,(R (R (R Z2370 u14 14) u42 42) u48 48),Z3339⟩,⟨⟨(R u65 Z422 65),Z5807,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1469 u30 30),(R Z7282 u64 64),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u53 Z2732 53),Z3637⟩,⟨⟨(R u78 Z692 78),(R Z6232 u64 64),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1788 u36 36),(R (R Z7651 u30 30) u64 64),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2905,Z3875⟩,⟨⟨(R Z941 u27 27),(R Z6712 u64 64),(R Z941 u27 27),(R Z941 u27 27)⟩,(R u57 Z2095 57),Z3072,(R (R Z5039 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5568 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1271 121),(R Z7036 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 (R u117 Z2551 117) 121),Z3386⟩,⟨⟨Z500,(R (R Z5842 u48 48) u112 112),Z500,Z500⟩,⟨(R u32 Z1555 32),(R Z7387 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u117 Z2752 117),Z3727⟩,⟨⟨Z717,(R Z6334 u110 110),Z717,Z717⟩,⟨Z1871,(R Z7722 u64 64),Z1871,Z1871⟩,(R u57 Z2928 57),Z4291⟩,⟨⟨Z1023,(R Z6790 u47 47),Z1023,Z1023⟩,(R u106 Z2177 106),Z3102,(R (R Z5251 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u86 (R u78 Z262 78) 86),(R (R Z5690 u48 48) u112 112),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1338,(R Z7135 u30 30),Z1338,Z1338⟩,Z2635,Z3465⟩,⟨⟨(R u4 Z561 4),Z5861,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1597 91),(R (R Z7452 u30 30) u64 64),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u117 (R u86 Z2789 86) 117),Z3778⟩,⟨⟨Z745,Z6470,Z745,Z745⟩,⟨Z1939,(R (R Z7766 u30 30) u47 47),Z1939,Z1939⟩,(R u57 Z2948 57),(R (R Z4659 u48 48) u112 112)⟩,⟨⟨(R u86 Z1107 86),(R (R Z6880 u64 64) u110 110),(R u86 Z1107 86),(R u86 Z1107 86)⟩,Z2222,(R Z3183 u30 30),Z5309⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R (R Z5734 u48 48) u103 103) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1389 91),Z7196,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2697,Z3568⟩,⟨⟨(R u78 Z632 78),Z6022,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1706,Z7576,Z1706,Z1706⟩,(R u117 Z2845 117),Z3830⟩,⟨⟨Z811,(R Z6626 u64 64),Z811,Z811⟩,⟨Z1981,(R Z7826 u64 64),Z1981,Z1981⟩,(R u57 Z3001 57),Z4948⟩,⟨⟨Z1137,(R Z6931 u64 64),Z1137,Z1137⟩,(R u106 Z2271 106),Z3259,(R (R (R Z5366 u48 48) u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5417,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u32 Z1191 32),(R (R Z7000 u30 30) u64 64),(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2446,Z3353⟩,⟨⟨(R u65 Z430 65),(R (R Z5818 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1473,(R (R Z7289 u64 64) u110 110),Z1473,Z1473⟩,(R u117 Z2738 117),Z3675⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z6262,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1805,(R Z7672 u64 64),Z1805,Z1805⟩,Z2909,Z3879⟩,⟨⟨(R u91 Z961 91),Z6725,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u121 (R u106 Z2115 106) 121),Z3083,Z5047⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5573,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),(R Z7050 u47 47),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2582,Z3415⟩,⟨⟨(R Z517 u27 27),(R (R Z5846 u48 48) u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 Z1562 32),Z7421,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u53 Z2756 53),Z3733⟩,⟨⟨(R Z731 u47 47),Z6374,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u53 Z1883 53),(R (R Z7738 u30 30) u47 47),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u121 Z2933 121),Z4415⟩,⟨⟨(R u53 Z1043 53),(R Z6828 u64 64),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R (R u106 Z2184 106) u110 110),(R u57 (R u53 Z3116 53) 57),(R (R Z5278 u48 48) u112 112)⟩⟩,⟨⟨⟨Z281,Z5694,Z281,Z281⟩,⟨(R u91 Z1372 91),(R Z7157 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2662,Z3472⟩,⟨⟨Z599,Z5867,Z599,Z599⟩,⟨(R u32 Z1611 32),Z7474,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2809 53),Z3789⟩,⟨⟨Z749,Z6506,Z749,Z749⟩,⟨Z1947,(R Z7779 u47 47),Z1947,Z1947⟩,(R u57 Z2955 57),(R (R Z4669 u48 48) u112 112)⟩,⟨⟨(R u86 Z1117 86),(R Z6898 u47 47),(R u86 Z1117 86),(R u86 Z1117 86)⟩,Z2234,(R Z3208 u110 110),(R (R Z5333 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z347 4),(R Z5745 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1393 91),(R Z7237 u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u100 Z2704 100),Z3591⟩,⟨⟨Z637,Z6046,Z637,Z637⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z7595 u30 30),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R Z2880 u64 64),Z3835⟩,⟨⟨(R u65 Z845 65),Z6646,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2001 u47 47),(R Z7836 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z3013 57),Z4978⟩,⟨⟨Z1153,Z6940,Z1153,Z1153⟩,(R Z2316 u47 47),Z3291,Z5388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5397 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1161,Z6964,Z1161,Z1161⟩,Z2336,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u1 Z389 1),(R (R Z5796 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1413 32),(R (R Z7253 u30 30) u110 110),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u53 Z2722 53),Z3613⟩,⟨⟨(R u78 Z680 78),Z6082,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u106 Z1746 106),(R (R Z7629 u64 64) u110 110),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2892,Z3859⟩,⟨⟨(R u86 Z897 86),(R Z6670 u64 64),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2040,(R (R (R Z7850 u47 47) u64 64) u110 110),Z2040,Z2040⟩,(R u121 Z3036 121),(R Z5009 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5540 u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1212 86),(R Z7024 u47 47),(R u86 Z1212 86),(R u86 Z1212 86)⟩,(R (R Z2452 u103 103) u112 112),Z3373⟩,⟨⟨(R Z464 u42 42),Z5830,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u86 Z1531 86),(R Z7303 u110 110),(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R u117 Z2744 117),Z3691⟩,⟨⟨Z706,Z6302,Z706,Z706⟩,⟨(R u100 (R u68 Z1854 68) 100),(R Z7687 u64 64),(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,(R u57 Z2917 57),Z3884⟩,⟨⟨(R u4 Z980 4),Z6757,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u121 Z2125 121),Z3093,Z5200⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5586,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1311 u30 30),(R Z7094 u64 64),(R Z1311 u30 30),(R Z1311 u30 30)⟩,Z2607,Z3425⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5851 u48 48) u112 112),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1573,(R Z7441 u47 47),Z1573,Z1573⟩,(R u117 Z2781 117),Z3741⟩,⟨⟨Z736,Z6406,Z736,Z736⟩,⟨(R u117 Z1907 117),(R (R Z7756 u30 30) u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2940 121),(R (R Z4621 u48 48) u112 112)⟩,⟨⟨(R u117 Z1062 117),Z6857,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2189,(R u121 (R u117 Z3148 117) 121),(R (R Z5292 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u72 72),Z5704,(R (R Z328 u67 67) u72 72),(R (R Z328 u67 67) u72 72)⟩,⟨(R u91 Z1379 91),Z7173,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2668,Z3505⟩,⟨⟨Z618,Z5978,Z618,Z618⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z7485 u64 64) u110 110),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,(R u53 Z2820 53),Z3806⟩,⟨⟨Z754,(R Z6530 u64 64),Z754,Z754⟩,⟨Z1966,(R (R Z7795 u47 47) u64 64),Z1966,Z1966⟩,(R u121 (R u106 Z2978 106) 121),Z4923⟩,⟨⟨(R u86 Z1125 86),Z6908,(R u86 Z1125 86),(R u86 Z1125 86)⟩,Z2240,(R (R Z3234 u47 47) u64 64),Z5357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5401 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1174,Z6983,Z1174,Z1174⟩,(R Z2346 u110 110),Z3323⟩,⟨⟨(R u65 Z415 65),(R (R Z5800 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,Z7278,Z1447,Z1447⟩,(R u53 Z2728 53),Z3620⟩,⟨⟨(R u78 Z686 78),(R Z6168 u64 64),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1765,(R Z7642 u64 64),Z1765,Z1765⟩,Z2899,Z3868⟩,⟨⟨Z917,(R Z6686 u64 64),Z917,Z917⟩,(R u100 Z2068 100),(R u121 (R u91 Z3040 91) 121),(R (R Z5036 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z5564,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z7033 u64 64) u110 110),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u121 (R u117 Z2538 117) 121),Z3382⟩,⟨⟨(R u106 Z476 106),(R (R Z5839 u48 48) u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u86 Z1544 86),Z7364,(R u86 Z1544 86),(R u86 Z1544 86)⟩,(R u117 Z2749 117),Z3722⟩,⟨⟨Z711,Z6322,Z711,Z711⟩,⟨(R u100 (R u68 Z1862 68) 100),Z7699,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,(R u57 Z2922 57),(R (R Z4095 u48 48) u112 112)⟩,⟨⟨(R u4 Z987 4),(R Z6778 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u106 Z2166 106),Z3099,Z5206⟩⟩,⟨⟨⟨(R (R Z249 u14 14) u22 22),(R (R Z5687 u48 48) u112 112),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1326,(R Z7127 u64 64),Z1326,Z1326⟩,Z2613,Z3443⟩,⟨⟨(R u4 Z555 4),Z5858,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1593,(R (R Z7449 u30 30) u110 110),Z1593,Z1593⟩,(R u117 (R u86 Z2786 86) 117),Z3763⟩,⟨⟨Z741,Z6442,Z741,Z741⟩,⟨Z1924,(R (R Z7762 u30 30) u64 64),Z1924,Z1924⟩,(R u121 Z2945 121),(R (R Z4653 u48 48) u112 112)⟩,⟨⟨(R u117 Z1069 117),Z6872,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2216,(R (R Z3180 u30 30) u64 64),(R (R Z5296 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u103 103),(R Z5730 u103 103),(R (R Z333 u67 67) u103 103),(R (R Z333 u67 67) u103 103)⟩,⟨(R u91 Z1386 91),Z7191,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R Z2692 u36 36),Z3548⟩,⟨⟨(R u78 Z628 78),Z6006,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u65 Z1692 65),(R (R Z7530 u30 30) u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2834 117),Z3827⟩,⟨⟨(R u32 Z766 32),(R (R Z6568 u30 30) u64 64),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R Z1974 u110 110),(R Z7807 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 (R u106 Z2982 106) 121),Z4936⟩,⟨⟨Z1129,Z6917,Z1129,Z1129⟩,(R (R Z2267 u36 36) u48 48),Z3256,Z5361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5407,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1181,(R Z6992 u30 30),Z1181,Z1181⟩,Z2439,Z3341⟩,⟨⟨(R u65 Z424 65),Z5809,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1470 u30 30),Z7285,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u53 Z2735 53),Z3641⟩,⟨⟨(R u78 Z695 78),Z6234,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1789 u36 36),Z7654,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2906,Z3876⟩,⟨⟨(R u91 Z954 91),Z6714,(R u91 Z954 91),(R u91 Z954 91)⟩,(R u57 Z2097 57),(R Z3073 u64 64),(R (R Z5040 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5569 u48 48) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z7038,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2560,Z3390⟩,⟨⟨Z506,(R (R Z5843 u48 48) u112 112),Z506,Z506⟩,⟨(R u32 Z1556 32),(R (R Z7394 u64 64) u110 110),(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2753,Z3729⟩,⟨⟨Z719,Z6342,Z719,Z719⟩,⟨(R u53 Z1874 53),(R (R Z7731 u47 47) u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2929 57),Z4303⟩,⟨⟨(R u53 Z1036 53),(R Z6792 u64 64),(R u53 Z1036 53),(R u53 Z1036 53)⟩,(R u106 Z2178 106),Z3103,(R (R (R Z5261 u48 48) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z5691 u48 48) u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1339,(R (R Z7136 u30 30) u64 64),Z1339,Z1339⟩,Z2639,Z3469⟩,⟨⟨(R u4 Z563 4),Z5864,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1598 91),Z7455,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2806,Z3780⟩,⟨⟨Z746,Z6486,Z746,Z746⟩,⟨Z1942,(R (R (R Z7767 u30 30) u47 47) u64 64),Z1942,Z1942⟩,(R u57 Z2950 57),(R (R Z4661 u48 48) u112 112)⟩,⟨⟨(R u86 Z1113 86),(R (R Z6882 u47 47) u64 64),(R u86 Z1113 86),(R u86 Z1113 86)⟩,Z2224,(R Z3205 u110 110),Z5310⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R (R Z5735 u48 48) u103 103) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1390 91),(R Z7198 u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u100 Z2698 100),Z3570⟩,⟨⟨(R u78 Z633 78),Z6034,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1712,(R Z7577 u64 64),Z1712,Z1712⟩,(R u117 Z2847 117),Z3831⟩,⟨⟨(R u1 Z814 1),Z6630,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1984,(R (R Z7829 u64 64) u110 110),Z1984,Z1984⟩,(R u57 Z3002 57),(R Z4968 u103 103)⟩,⟨⟨Z1146,Z6934,Z1146,Z1146⟩,(R u106 (R u100 Z2282 100) 106),Z3260,(R Z5371 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5525 u48 48) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1192,(R Z7006 u47 47),Z1192,Z1192⟩,(R (R Z2448 u103 103) u112 112),Z3355⟩,⟨⟨(R u65 Z431 65),(R (R Z5819 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1495,(R Z7290 u47 47),Z1495,Z1495⟩,(R u117 Z2739 117),Z3680⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z6274,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z7677 u64 64),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,Z2910,Z3880⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6730 u64 64),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u121 (R u106 Z2117 106) 121),Z3085,Z5048⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5575,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),Z7071,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2583,Z3417⟩,⟨⟨(R Z518 u27 27),(R (R Z5847 u48 48) u112 112),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u32 Z1563 32),Z7428,(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u53 Z2758 53),Z3735⟩,⟨⟨Z732,Z6378,Z732,Z732⟩,⟨(R u53 Z1885 53),(R (R Z7740 u30 30) u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2934 121),(R (R Z4485 u48 48) u112 112)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),Z6831,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,(R (R u106 Z2185 106) u110 110),(R u57 (R u53 Z3122 53) 57),Z5281⟩⟩,⟨⟨⟨Z301,Z5695,Z301,Z301⟩,⟨(R u91 Z1373 91),Z7158,(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2663,Z3489⟩,⟨⟨Z611,Z5868,Z611,Z611⟩,⟨(R u32 Z1612 32),(R Z7476 u47 47),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u53 Z2810 53),Z3791⟩,⟨⟨Z750,Z6510,Z750,Z750⟩,⟨Z1948,(R Z7781 u64 64),Z1948,Z1948⟩,(R u121 Z2973 121),(R (R Z4671 u48 48) u112 112)⟩,⟨⟨(R u86 Z1118 86),(R Z6900 u64 64),(R u86 Z1118 86),(R u86 Z1118 86)⟩,Z2236,(R Z3209 u110 110),Z5336⟩⟩,⟨⟨⟨(R u4 Z351 4),(R Z5750 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1394,(R Z7245 u47 47),Z1394,Z1394⟩,(R u100 Z2706 100),Z3593⟩,⟨⟨Z639,Z6058,Z639,Z639⟩,⟨(R u106 (R u100 Z1740 100) 106),(R (R Z7596 u30 30) u64 64),(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,(R Z2881 u64 64),Z3837⟩,⟨⟨Z859,(R Z6650 u64 64),Z859,Z859⟩,⟨(R Z2002 u47 47),(R Z7838 u110 110),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u121 Z3026 121),(R (R Z4995 u48 48) u112 112)⟩,⟨⟨Z1154,(R Z6942 u110 110),Z1154,Z1154⟩,(R Z2318 u47 47),Z3295,(R (R Z5390 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21268 ok21268)
