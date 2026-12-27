import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s26313 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408231) (lf 90117) (lf 90117)) (node (lf 87421577519247) (lf 138550947971130) (lf 87421577519247) (lf 87421577519247)) (node (lf 98530627489893313900199942) (lf 990868890009862156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 990893079265738800) (lf 1908841) (lf 1908841))) (node (node (lf 1646745) (lf 9060319278) (lf 1646745) (lf 1646745)) (node (lf 7046766629) (lf 1022405085738827788) (lf 7046766629) (lf 7046766629)) (node (lf 52232104501263) (lf 8191201123528620867598) (lf 52232104501263) (lf 52232104501263)) (lf 811059)) (node (node (lf 10403111059) (lf 1035944469373550597) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286629) (lf 1022424877887946778) (lf 33538930286629) (lf 33538930286629)) (node (lf 9002984002601856041108) (lf 8117315072439892623382) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3383707)) (node (node (lf 12550627467) (lf 954857684640301100) (lf 12550627467) (lf 12550627467)) (node (lf 106115557187765) (lf 1022424880169648188) (lf 106115557187765) (lf 106115557187765)) (node (lf 6376054863) (lf 8117414157129253093408) (lf 6376054863) (lf 6376054863)) (lf 3473717))) (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 1297054836638023696) (lf 981897981350068302) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 5436416071) (lf 8191345237617185357836) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 8117414170323392626744) (lf 909355) (lf 909355))) (node (node (lf 1155085) (lf 16911876103) (lf 1155085) (lf 1155085)) (node (lf 3959775243) (lf 1022399588314824718) (lf 3959775243) (lf 3959775243)) (node (lf 8781587041621250719886) (lf 7231844334202947633172) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 7852564533)) (node (node (lf 7822230218758660702340) (lf 138553900974085) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025301) (lf 1022431475360464928) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 8560145016600784257046) (lf 122609976533143) (lf 122609976533143)) (lf 3326223)) (node (node (lf 14832607387) (lf 105565598990382) (lf 14832607387) (lf 14832607387)) (node (lf 34638576148511) (lf 1022425980218163268) (lf 34638576148511) (lf 34638576148511)) (node (lf 122609976598687) (lf 8560262115688654241824) (lf 122609976598687) (lf 122609976598687)) (lf 3244349))) (node (node (node (lf 122887) (lf 3539327) (lf 122887) (lf 122887)) (node (lf 1351717) (lf 138553901711462) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 8117243010447808053262) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 8117540273311982485564) (lf 2056363) (lf 2056363))) (node (node (lf 711647915559436422) (lf 116561118134277) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 90673421238057828838834188) (lf 1130512367651176462) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698586323) (lf 8117414150532183326740) (lf 14698586323) (lf 14698586323)) (lf 16443449529)) (node (node (lf 1253401) (lf 954868684722700318) (lf 1253401) (lf 1253401)) (node (lf 11511025036863824265240) (lf 1022439172210409508) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794139) (lf 6936714446720102334490) (lf 1794139) (lf 1794139)) (lf 3408159)) (node (node (lf 1302559) (lf 981890283963367476) (lf 1302559) (lf 1302559)) (node (lf 106115691421881) (lf 5534662810227242549260) (lf 106115691421881) (lf 106115691421881)) (node (lf 6241853521) (lf 7305766427282834440228) (lf 6241853521) (lf 6241853521)) (lf 3490125))) (node (node (node (lf 598041) (lf 105564660080684) (lf 598041) (lf 598041)) (node (lf 88858040197222780681601030) (lf 1135026967092609108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982089117834) (lf 738668407435853838) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958119) (lf 8191345265104976052286) (lf 1958119) (lf 1958119))) (node (node (lf 9731956877) (lf 16913006727) (lf 9731956877) (lf 9731956877)) (node (lf 26941189365777) (lf 1022405086409916438) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726246480931749908) (lf 8191048005539336503318) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 974959)) (node (node (lf 12416393365) (lf 138550008201260) (lf 12416393365) (lf 12416393365)) (node (lf 11584825526706189451290) (lf 124807723647024) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9224371956382669815962) (lf 8191291202118238208026) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227943)) (node (node (lf 52231030431771) (lf 12885721142) (lf 52231030431771) (lf 52231030431771)) (node (lf 8338874188302428700867) (lf 8117243009348296425484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 8117396146029278461990) (lf 1859779) (lf 1859779)) (lf 3359067)))) (node (node (node (node (lf 548871) (lf 3178857) (lf 548871) (lf 548871)) (node (lf 122606218076303) (lf 1135026965347778618) (lf 122606218076303) (lf 122606218076303)) (node (lf 98531217821735768159698950) (lf 8117396131735627300876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282128667113555558440) (lf 990895278289027120) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1006739467) (lf 105565196288005) (lf 1006739467) (lf 1006739467)) (node (lf 11342766245) (lf 1022420478901846028) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945547) (lf 7674728318260832927758) (lf 122609573945547) (lf 122609573945547)) (lf 2007267)) (node (node (lf 14161240211) (lf 981902375571374166) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 1130493677161185312) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 999881586956959766) (lf 52232775720983) (lf 52232775720983)) (lf 3260681)) (node (node (lf 102815008776331) (lf 1135023665873322028) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685107373) (lf 972880880249536572) (lf 12685107373) (lf 12685107373)) (node (lf 6375989279) (lf 8117423164328507850784) (lf 6375989279) (lf 6375989279)) (lf 3506487))) (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (node (lf 12953329817) (lf 981901279884951636) (lf 12953329817) (lf 12953329817)) (node (lf 5973286981) (lf 5903624714399380570126) (lf 5973286981) (lf 5973286981)) (node (lf 13355938164704931299370) (lf 8117450199120411656248) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 81000834017446539126980612) (lf 927843786880041018) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550758563) (lf 1130491476929937422) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 6936714443421567451156) (lf 1712209) (lf 1712209)) (lf 2007221)) (node (node (lf 47832447049751) (lf 1135001674700914718) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 1022439171941974048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917878962077846) (lf 8117459187627968741398) (lf 999917878962077846) (lf 999917878962077846)) (lf 3277077)) (node (node (lf 12684894349) (lf 16912056366) (lf 12684894349) (lf 12684894349)) (node (lf 4228341791) (lf 1022439174357893188) (lf 4228341791) (lf 4228341791)) (node (lf 122610177917086) (lf 7305658340891777351716) (lf 122610177917086) (lf 122610177917086)) (lf 3195205))) (node (node (node (lf 1171591) (lf 105563720572958) (lf 1171591) (lf 1171591)) (node (lf 88255274414891845003001860) (lf 138552827101260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302231115) (lf 7010456380421731205134) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 8560289152679581302844) (lf 7315693645) (lf 7315693645))) (node (node (lf 927828394254614662) (lf 117660630163542) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1062944631225090188) (lf 1130525561790906382) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134467) (lf 7674701299961603538964) (lf 14430134467) (lf 14430134467)) (lf 16376332472)) (node (node (lf 5972893719) (lf 138551351296030) (lf 5972893719) (lf 5972893719)) (node (lf 106115288703129) (lf 1130507971215212582) (lf 106115288703129) (lf 106115288703129)) (node (lf 12765570287955625000986) (lf 8117315074638915878938) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211553)) (node (node (lf 52229017165851) (lf 138550545317940) (lf 52229017165851) (lf 52229017165851)) (node (lf 869299194305118368) (lf 6936615359831718608908) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6241787937) (lf 8191246171619522560036) (lf 6241787937) (lf 6241787937)) (lf 3457359))) (node (node (node (lf 1187975) (lf 94564711235591) (lf 1187975) (lf 1187975)) (node (lf 92370185240710) (lf 1135026967226826838) (lf 92370185240710) (lf 92370185240710)) (node (lf 51132727140365) (lf 6936723447322287325198) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906709713) (lf 8191345268403510935620) (lf 15906709713) (lf 15906709713))) (node (node (lf 14026940557) (lf 126450682920965) (lf 14026940557) (lf 14026940557)) (node (lf 1369121227708629008) (lf 1022420479572934678) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 117112149942421) (lf 7010483406417541988374) (lf 117112149942421) (lf 117112149942421)) (lf 7986864191)) (node (node (lf 14564139161) (lf 8043591158634331406380) (lf 14564139161) (lf 14564139161)) (node (lf 103916399583387) (lf 124808529051696) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294605) (lf 7969732118148251156512) (lf 51133398294605) (lf 51133398294605)) (lf 3440941)) (node (node (lf 52231030431759) (lf 138552692867126) (lf 52231030431759) (lf 52231030431759)) (node (lf 55531042086981) (lf 720652909414711308) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 8117414160427787976742) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122608365592727) (lf 116561118134348) (lf 122608365592727) (lf 122608365592727)) (node (lf 127008023109831) (lf 7305766414088694906892) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257865) (lf 990896377800671280) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 138550545121285) (lf 9597722763) (lf 9597722763)) (node (lf 15637749925) (lf 1022424876948422668) (lf 15637749925) (lf 15637749925)) (node (lf 131406606508239) (lf 8191327224318187470862) (lf 131406606508239) (lf 131406606508239)) (lf 2056403)) (node (node (lf 10182836929063844724740) (lf 1035947767908483077) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 137999447097376) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 7674692293861860409366) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195149)) (node (node (lf 10805797005) (lf 1135026964408254508) (lf 10805797005) (lf 10805797005)) (node (lf 12953559213) (lf 1130524465366270012) (lf 12953559213) (lf 12953559213)) (node (lf 6376087631) (lf 8191237162221244547104) (lf 6376087631) (lf 6376087631)) (lf 3277113))) (node (node (node (lf 106501) (lf 3219847) (lf 106501) (lf 106501)) (node (lf 2617548835) (lf 981902379396579414) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 5903633721598635327502) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 7231979464182001549372) (lf 1941707) (lf 1941707))) (node (node (lf 1171471) (lf 138550947823621) (lf 1171471) (lf 1171471)) (node (lf 26941055131661) (lf 137998239137806) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912791167120) (lf 7010510426915794632724) (lf 114912791167120) (lf 114912791167120)) (lf 974951)) (node (node (lf 84023517546408279848181766) (lf 864790095105261598) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772698647) (lf 846766896543399972) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385289) (lf 8117540252421261557782) (lf 5973385289) (lf 5973385289)) (lf 3211543)) (node (node (lf 14832279693) (lf 138552827101230) (lf 14832279693) (lf 14832279693)) (node (lf 4228243487) (lf 1022435876628267088) (lf 4228243487) (lf 4228243487)) (node (lf 778333) (lf 990882084149395492) (lf 778333) (lf 778333)) (lf 3162439))) (node (node (node (lf 57349) (lf 981871589245796382) (lf 57349) (lf 57349)) (node (lf 774711505958748292) (lf 1135023668155023438) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6107553867) (lf 6789122473134578204686) (lf 6107553867) (lf 6107553867)) (node (lf 1941677) (lf 7969885257028256448574) (lf 1941677) (lf 1941677))) (node (node (lf 3288473615) (lf 119859653435482) (lf 3288473615) (lf 3288473615)) (node (lf 34637904994343) (lf 1022418280415428628) (lf 34637904994343) (lf 34637904994343)) (node (lf 1744981) (lf 8560145015501272629268) (lf 1744981) (lf 1744981)) (lf 2056411)) (node (node (lf 3825475609) (lf 1135020366398865438) (lf 3825475609) (lf 3825475609)) (node (lf 12953526441) (lf 1022438072832983078) (lf 12953526441) (lf 12953526441)) (node (lf 122610379350227) (lf 7010609509406131847194) (lf 122610379350227) (lf 122610379350227)) (lf 3522851)) (node (node (lf 34636831121423) (lf 1135024765921837108) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115490054304) (lf 5903624713299868942348) (lf 106115490054304) (lf 106115490054304)) (node (lf 729121) (lf 8191345250811324891172) (lf 729121) (lf 729121)) (lf 3473749))) (node (node (node (lf 1187973) (lf 138550008184839) (lf 1187973) (lf 1187973)) (node (lf 126455045701766) (lf 1135033564565127258) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939109294114947084) (lf 846754799298150414) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15973843152) (lf 8191327260602071187536) (lf 15973843152) (lf 15973843152))) (node (node (lf 1812111379) (lf 16912539724) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1022439171270885398) (lf 3959873587) (lf 3959873587)) (node (lf 134704738771093) (lf 8191075027137100775446) (lf 134704738771093) (lf 134704738771093)) (lf 3227907)) (node (node (lf 10404224882845061103626) (lf 864793394579718188) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9224227824150620029082) (lf 138003608223792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 8117315077937450762272) (lf 16980353243) (lf 16980353243)) (lf 3522863)) (node (node (lf 105014166282395) (lf 16912252982) (lf 105014166282395) (lf 105014166282395)) (node (lf 109964384813188) (lf 7969732107153134878732) (lf 109964384813188) (lf 109964384813188)) (node (lf 108203214782563847118798918) (lf 8117423167627042734118) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3457387) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843104918) (lf 126456722931788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486466157489772093574) (lf 8560145011103226118156) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893003) (lf 990899676335603760) (lf 893003) (lf 893003))) (node (node (lf 10403045515) (lf 102258474139655) (lf 10403045515) (lf 10403045515)) (node (lf 3154485291) (lf 1022438071088152588) (lf 3154485291) (lf 3154485291)) (node (lf 122609439662223) (lf 7010438369321756573716) (lf 122609439662223) (lf 122609439662223)) (lf 1728691)) (node (node (lf 14295408787) (lf 126450683117573) (lf 14295408787) (lf 14295408787)) (node (lf 103915996995749) (lf 855771896774901792) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881943) (lf 7674701301061115166742) (lf 122610110881943) (lf 122610110881943)) (lf 3162383)) (node (node (lf 12684845205) (lf 981883680853491758) (lf 12684845205) (lf 12684845205)) (node (lf 16980091053) (lf 972881979761164350) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 8117504229121800667168) (lf 6375989279) (lf 6375989279)) (lf 3440955))) (node (node (node (lf 1155205) (lf 3408255) (lf 1155205) (lf 1155205)) (node (lf 12013838499) (lf 1035947773948379226) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 6936651389728249266190) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 8560145037491505184828) (lf 1958091) (lf 1958091))) (node (node (lf 81605370723237347941498886) (lf 12885991500) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538393350157) (lf 1130507969604599822) (lf 33538393350157) (lf 33538393350157)) (node (lf 5704933443) (lf 990873288056373268) (lf 5704933443) (lf 5704933443)) (lf 7986798647)) (node (node (lf 7895918115861830975622) (lf 864793393640194078) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730988573316399126) (lf 1130507971080994852) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384921) (lf 8560289131788860375062) (lf 14564384921) (lf 14564384921)) (lf 3162395)) (node (node (lf 990879889287708812) (lf 138550545137716) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 105565935583390) (lf 1022439175700070488) (lf 105565935583390) (lf 105565935583390)) (node (lf 6376071201) (lf 7231970443788607258660) (lf 6376071201) (lf 6376071201)) (lf 3342663))) (node (node (node (lf 204817) (lf 94561087356935) (lf 204817) (lf 204817)) (node (lf 1368103) (lf 138552290345038) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 7969714093854136991758) (lf 14698537163) (lf 14698537163)) (node (lf 7449927727) (lf 8117504245614475083838) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 126456722931717) (lf 5435957261) (lf 5435957261)) (node (lf 34637770711055) (lf 1022435872601735188) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972254741) (lf 693636809208578070) (lf 48933972254741) (lf 48933972254741)) (lf 1139548161054703804)) (node (node (lf 10805780631) (lf 1135026963468730398) (lf 10805780631) (lf 10805780631)) (node (lf 34638710399003) (lf 103360737280048) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956933029675210) (lf 8117423161029972967450) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260709)) (node (node (lf 34636696870935) (lf 105565598990390) (lf 34636696870935) (lf 34636696870935)) (node (lf 13624713411) (lf 8191020978444014092300) (lf 13624713411) (lf 13624713411)) (node (lf 843875) (lf 855775192826642470) (lf 843875) (lf 843875)) (lf 3490135))) (node (node (node (lf 1253521) (lf 102258474074119) (lf 1253521) (lf 1253521)) (node (lf 3825541159) (lf 1130481581190922252) (lf 3825541159) (lf 3825541159)) (node (lf 52232238784583) (lf 8117396132835138928654) (lf 52232238784583) (lf 52232238784583)) (lf 974947)) (node (node (lf 10134659219) (lf 1035941173053407310) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 846761398985261082) (lf 12550824099) (lf 12550824099)) (node (lf 134704470204565) (lf 8117306065240637866006) (lf 134704470204565) (lf 134704470204565)) (lf 3416479)) (node (node (lf 12550660251) (lf 963875884916981804) (lf 12550660251) (lf 12550660251)) (node (lf 1548349) (lf 1022438074040942648) (lf 1548349) (lf 1548349)) (node (lf 6376087639) (lf 8117396142730743578656) (lf 6376087639) (lf 6376087639)) (lf 3260721)) (node (node (lf 122606352326807) (lf 981890284366020666) (lf 122606352326807) (lf 122606352326807)) (node (lf 1630279) (lf 846753699786522636) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 8191291208715307974694) (lf 131407143297191) (lf 131407143297191)) (lf 3424613))))) (node (node (node (node (node (lf 90119) (lf 3424615) (lf 90119) (lf 90119)) (node (lf 105014032031895) (lf 1135020368277913658) (lf 105014032031895) (lf 105014032031895)) (node (lf 98531217785703672605851654) (lf 999876089398820876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 1044936275599491120) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1646761) (lf 119855827861550) (lf 1646761) (lf 1646761)) (node (lf 3825606697) (lf 1022407284762116108) (lf 3825606697) (lf 3825606697)) (node (lf 100949364644900102929465414) (lf 7969849201842958352398) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 679987)) (node (node (lf 12013723795) (lf 138552693268564) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 1022438072027676698) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002017000365523092) (lf 8191102048734865047574) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178761)) (node (node (lf 14698111115) (lf 138550008447020) (lf 14698111115) (lf 14698111115)) (node (lf 106115557187757) (lf 1130511271226540092) (lf 106115557187757) (lf 106115557187757)) (node (lf 778327) (lf 8191201133424225517600) (lf 778327) (lf 778327)) (lf 3408183))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 10805829785) (lf 113262583382094) (lf 10805829785) (lf 10805829785)) (node (lf 5973286983) (lf 8560280119092047478796) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 8117423177522647384120) (lf 811083) (lf 811083))) (node (node (lf 42334217707533) (lf 16912539702) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611234467) (lf 1130485979371716622) (lf 11611234467) (lf 11611234467)) (node (lf 8781650092566125297806) (lf 7969714097152671875092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7852433461)) (node (node (lf 1237015) (lf 138553901228134) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 1022435873407041568) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917878962176198) (lf 7674728322658879438870) (lf 999917878962176198) (lf 999917878962176198)) (lf 3178773)) (node (node (lf 10805747853) (lf 138550947823662) (lf 10805747853) (lf 10805747853)) (node (lf 4228341815) (lf 1022431477776384068) (lf 4228341815) (lf 4228341815)) (node (lf 122610177982670) (lf 8191345248612301635616) (lf 122610177982670) (lf 122610177982670)) (lf 3350935))) (node (node (node (lf 188423) (lf 16912523271) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 138552290164812) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 8191029986742780477454) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 8191327249606954909756) (lf 1663147) (lf 1663147))) (node (node (lf 7600770206283894702214) (lf 116561118535764) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 95119232770189) (lf 1022431474152505358) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 8191201126827155750932) (lf 14295916739) (lf 14295916739)) (lf 15638143161)) (node (node (lf 1677910037) (lf 963875883977457694) (lf 1677910037) (lf 1677910037)) (node (lf 1405154423445192728) (lf 137999849750566) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 52233044189211) (lf 7231862351899992031258) (lf 52233044189211) (lf 52233044189211)) (lf 3490079)) (node (node (lf 18144022454295) (lf 105565196681268) (lf 18144022454295) (lf 18144022454295)) (node (lf 106115691421857) (lf 5903597691702104670220) (lf 106115691421857) (lf 106115691421857)) (node (lf 761945) (lf 7969849213937586257956) (lf 761945) (lf 761945)) (lf 3359055))) (node (node (node (lf 598057) (lf 105564660097068) (lf 598057) (lf 598057)) (node (lf 88859811084653856798556166) (lf 138552692998228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 6936714440123032567822) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958095) (lf 8117459212916736180292) (lf 1958095) (lf 1958095))) (node (node (lf 10805715087) (lf 113258757996620) (lf 10805715087) (lf 10805715087)) (node (lf 11215841098488869093392) (lf 124804636475414) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400518164) (lf 720658406972850198) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 909375)) (node (node (lf 14563877013) (lf 864790096044785708) (lf 14563877013) (lf 14563877013)) (node (lf 11584834533905444192282) (lf 138001863180336) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810525) (lf 8191327230915257237530) (lf 1810525) (lf 1810525)) (lf 3260711)) (node (node (lf 34636696838159) (lf 16913006646) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 8191029985643268849676) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 8191183122324250886182) (lf 1859747) (lf 1859747)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3211625) (lf 155659) (lf 155659)) (node (lf 122608365592731) (lf 138550948167738) (lf 122608365592731) (lf 122608365592731)) (node (lf 127007486189767) (lf 7010609501709550452748) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621353597059530792) (lf 999902477677985840) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1812045835) (lf 105565196967988) (lf 1812045835) (lf 1812045835)) (node (lf 12416524455) (lf 1130506869958737932) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300559) (lf 8117450176030667472910) (lf 114912858300559) (lf 114912858300559)) (lf 2007251)) (node (node (lf 7748434236364146507923) (lf 117656804687958) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 1022408385615937568) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106488855) (lf 8117396137233185439766) (lf 48934106488855) (lf 48934106488855)) (lf 3293449)) (node (node (lf 120409073901723) (lf 8043744281021662281772) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091067) (lf 1022435875286089788) (lf 16980091067) (lf 16980091067)) (node (lf 778271) (lf 8191210140623480274976) (lf 778271) (lf 778271)) (lf 3522871))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 12953329809) (lf 116561118265428) (lf 12953329809) (lf 12953329809)) (node (lf 7047028805) (lf 8117234003248553295886) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 8117504242315940200504) (lf 1958125) (lf 1958125))) (node (node (lf 11610988683) (lf 954865384644313146) (lf 11610988683) (lf 11610988683)) (node (lf 12550758539) (lf 1022408384407977998) (lf 12550758539) (lf 12550758539)) (node (lf 5436465229) (lf 7010501419716539875348) (lf 5436465229) (lf 5436465229)) (lf 16980549845)) (node (node (lf 84022336846697872777953286) (lf 105563719843870) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002839869819446395028) (lf 1130525562998865952) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917328870719638) (lf 8191246163922941165590) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293461)) (node (node (lf 14832377997) (lf 981897974504865838) (lf 14832377997) (lf 14832377997)) (node (lf 34638307647519) (lf 1044959921273897028) (lf 34638307647519) (lf 34638307647519)) (node (lf 122609909481630) (lf 8117315080136474017828) (lf 122609909481630) (lf 122609909481630)) (lf 3227973))) (node (node (node (lf 1237127) (lf 86870478913566) (lf 1237127) (lf 1237127)) (node (lf 95119098552483) (lf 138553095569484) (lf 95119098552483) (lf 95119098552483)) (node (lf 5167996995) (lf 8117261024846317568014) (lf 5167996995) (lf 5167996995)) (node (lf 7315693613) (lf 7969876249829001691198) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 119859653066757) (lf 1187857) (lf 1187857)) (node (lf 1062952877763674252) (lf 1022405086275698708) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 7969849205141493235732) (lf 14430134419) (lf 14430134419)) (lf 134155989614776)) (node (node (lf 2214797333) (lf 138549068922910) (lf 2214797333) (lf 2214797333)) (node (lf 12953526453) (lf 1022424878693253158) (lf 12953526453) (lf 12953526453)) (node (lf 12765570287955624935450) (lf 8191102050933888303130) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244321)) (node (node (lf 18144022421519) (lf 1135020367875260468) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115624304824) (lf 7010402336126691033100) (lf 106115624304824) (lf 106115624304824)) (node (lf 761889) (lf 7969930278730879074340) (lf 761889) (lf 761889)) (lf 3490127))) (node (node (node (lf 1253511) (lf 1035922479140667397) (lf 1253511) (lf 1253511)) (node (lf 1035920284480454790) (lf 138552827215958) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132458639373) (lf 7010510423617259749390) (lf 51132458639373) (lf 51132458639373)) (node (lf 130857723298000) (lf 8560280149878373056580) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14027071633) (lf 16912056325) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 1022424877619511318) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 7231844335302459260950) (lf 121510599237781) (lf 121510599237781)) (lf 1720439936224313406)) (node (node (lf 7969822190145161576596) (lf 1135006073687015468) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911276699) (lf 124809065988144) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820749) (lf 8117306070738196004896) (lf 6241820749) (lf 6241820749)) (lf 3457325)) (node (node (lf 86441664369572614550798358) (lf 1035945568885194806) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 97926090784102505085681668) (lf 8117288045344570212364) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 8191201136722760400934) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539291)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 122608365592719) (lf 117660629778508) (lf 122608365592719) (lf 122608365592719)) (node (lf 7896134315035445444742) (lf 7969849200743446724620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257833) (lf 999903577189630000) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403029131) (lf 138550545784884) (lf 10403029131) (lf 10403029131)) (node (lf 15637881001) (lf 1022425976460066828) (lf 15637881001) (lf 15637881001)) (node (lf 122609573945487) (lf 8191345238716696985614) (lf 122609573945487) (lf 122609573945487)) (lf 2056371)) (node (node (lf 10182981044251920580612) (lf 138553095921754) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916265447603) (lf 1022418281220735008) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610110882003) (lf 8117414151631694954518) (lf 122610110882003) (lf 122610110882003)) (lf 3244301)) (node (node (lf 12684894363) (lf 138550008643628) (lf 12684894363) (lf 12684894363)) (node (lf 16980123837) (lf 999902478013808700) (lf 16980123837) (lf 16980123837)) (node (lf 6376087583) (lf 7969885240535582031904) (lf 6376087583) (lf 6376087583)) (lf 3309881))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 87650737709102135901454371) (lf 117660629893206) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13490512069) (lf 6124994650483552600078) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 7305766440476973973564) (lf 1941675) (lf 1941675))) (node (node (lf 43433863667727) (lf 138550948438074) (lf 43433863667727) (lf 43433863667727)) (node (lf 24741897609229) (lf 1130504671069667342) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 8117315071340380995604) (lf 1728595) (lf 1728595)) (lf 974935)) (node (node (lf 118208171548823) (lf 1135006072747491358) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307581975) (lf 1022420480512458788) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691760790363645214744) (lf 8191327228716233981974) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3227927)) (node (node (lf 14832607381) (lf 138553095569454) (lf 14832607381) (lf 14832607381)) (node (lf 106115691405471) (lf 1022438075651555408) (lf 106115691405471) (lf 106115691405471)) (node (lf 6376103969) (lf 999889283538354212) (lf 6376103969) (lf 6376103969)) (lf 3211591))) (node (node (node (lf 139271) (lf 86870479110174) (lf 139271) (lf 139271)) (node (lf 810740302977712260) (lf 8043744299713359953998) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6107521091) (lf 6936696425724523053070) (lf 6107521091) (lf 6107521091)) (node (lf 16980484269) (lf 8117459209618201296958) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957263) (lf 12885721093) (lf 5435957263) (lf 5435957263)) (node (lf 26941189316623) (lf 846758100450377748) (lf 26941189316623) (lf 26941189316623)) (node (lf 46734814781461) (lf 8191246162823429537812) (lf 46734814781461) (lf 46734814781461)) (lf 2056379)) (node (node (lf 5972959257) (lf 1135023664933797918) (lf 5972959257) (lf 5972959257)) (node (lf 12953526425) (lf 1130524463889874982) (lf 12953526425) (lf 12953526425)) (node (lf 122610379350171) (lf 8117414153830718210074) (lf 122610379350171) (lf 122610379350171)) (lf 3178789)) (node (node (lf 52229017165839) (lf 1135026964945125428) (lf 52229017165839) (lf 52229017165839)) (node (lf 4765294659) (lf 6051198665889813790732) (lf 4765294659) (lf 4765294659)) (node (lf 663585) (lf 8560289139485441769508) (lf 663585) (lf 663585)) (lf 3490133))) (node (node (node (lf 1253509) (lf 138550008930348) (lf 1253509) (lf 1253509)) (node (lf 1384489) (lf 138553900974180) (lf 1384489) (lf 1384489)) (node (lf 100344827939107644646129676) (lf 855761998687109134) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15973810384) (lf 8191345275000580702288) (lf 15973810384) (lf 15973810384))) (node (node (lf 5570207763) (lf 954876379760590926) (lf 5570207763) (lf 5570207763)) (node (lf 12550840499) (lf 1130525562327777302) (lf 12550840499) (lf 12550840499)) (node (lf 134705007206597) (lf 6125057705276382412822) (lf 134705007206597) (lf 134705007206597)) (lf 3260675)) (node (node (lf 10404368998033136959498) (lf 1135009372221947948) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9224227824150619963546) (lf 846777891659677752) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353237) (lf 8191102054232423186464) (lf 16980353237) (lf 16980353237)) (lf 3178801)) (node (node (lf 122606352326811) (lf 138553900974134) (lf 122606352326811) (lf 122606352326811)) (node (lf 954873085387358340) (lf 8117306059743079727116) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214782563847118798886) (lf 8191210143922015158310) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3506539) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104910) (lf 16913006668) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486466157489704943750) (lf 8191237151226128269324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 990906273405468720) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 12885344263) (lf 11476787339) (lf 11476787339)) (node (lf 3959791659) (lf 1022439170599796748) (lf 3959791659) (lf 3959791659)) (node (lf 131405532684431) (lf 8117243013746342936596) (lf 131405532684431) (lf 131405532684431)) (lf 1126034062429536434)) (node (node (lf 12147957909) (lf 16912252933) (lf 12147957909) (lf 12147957909)) (node (lf 99517816152213) (lf 1130507970812559392) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 7969849206241004863510) (lf 119311441649815) (lf 119311441649815)) (lf 3211535)) (node (node (lf 14832328853) (lf 138550545121326) (lf 14832328853) (lf 14832328853)) (node (lf 9298023808194401697964) (lf 1130522266477199422) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 122610245099727) (lf 8191291205416773091360) (lf 122610245099727) (lf 122610245099727)) (lf 3473723))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (node (lf 11476983971) (lf 138553096405082) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 7010438366023221690382) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 8191237177614407335996) (lf 1958059) (lf 1958059))) (node (node (lf 81605370723245044590043142) (lf 12886007884) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 59927477755949) (lf 1022424877082640398) (lf 59927477755949) (lf 59927477755949)) (node (lf 6107619411) (lf 999880487445331988) (lf 6107619411) (lf 6107619411)) (lf 7986667575)) (node (node (lf 963853893275631750) (lf 1135009371282423838) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 1022424878559035428) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 7010483408616565243930) (lf 14564368585) (lf 14564368585)) (lf 3244315)) (node (node (lf 990895282853200020) (lf 1135009372758818868) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105565935583390) (lf 1130525566756962392) (lf 105565935583390) (lf 105565935583390)) (node (lf 778321) (lf 7969840206738331500580) (lf 778321) (lf 778321)) (lf 3375437))) (node (node (node (lf 335889) (lf 810742499852582956) (lf 335889) (lf 335889)) (node (lf 56627600613411) (lf 1135033563759820878) (lf 56627600613411) (lf 56627600613411)) (node (lf 13893197963) (lf 8117288046444081840142) (lf 13893197963) (lf 13893197963)) (node (lf 909391) (lf 8191291221909447508030) (lf 909391) (lf 909391))) (node (node (lf 3288604689) (lf 16913006597) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943850287122169894) (lf 1022438071625023508) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132995510293) (lf 6936669408524805292054) (lf 51132995510293) (lf 51132995510293)) (lf 1139548161054572732)) (node (node (lf 12416393367) (lf 138549069119518) (lf 12416393367) (lf 12416393367)) (node (lf 11584834534455804051498) (lf 124807186710576) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9224371956933029675162) (lf 8191210137324945391642) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309861)) (node (node (lf 52228882915351) (lf 138550947823670) (lf 52228882915351) (lf 52228882915351)) (node (lf 14161584323) (lf 5903633720499123699724) (lf 14161584323) (lf 14161584323)) (node (lf 811075) (lf 990883183661023270) (lf 811075) (lf 811075)) (lf 3178841))) (node (node (node (lf 1384593) (lf 12885991470) (lf 1384593) (lf 1384593)) (node (lf 7046766631) (lf 1022398488668962828) (lf 7046766631) (lf 7046766631)) (node (lf 44535523106831) (lf 8191183109130111352846) (lf 44535523106831) (lf 44535523106831)) (lf 974931)) (node (node (lf 10403094675) (lf 138552290615374) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1022420479841370138) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406084) (lf 8191093041535610290198) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3482023)) (node (node (lf 14698143899) (lf 981890283426496556) (lf 14698143899) (lf 14698143899)) (node (lf 33539064504365) (lf 1022439173552586808) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087631) (lf 8191183119025716002848) (lf 6376087631) (lf 6376087631)) (lf 3309873)) (node (node (lf 105014166282383) (lf 105565599334458) (lf 105014166282383) (lf 105014166282383)) (node (lf 47834058006599) (lf 882782497342357516) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071984270166999238) (lf 8191327237512327004198) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3457381))))) (node (node (node (node (node (lf 155655) (lf 3457383) (lf 155655) (lf 155655)) (node (lf 122606218076311) (lf 1135023666812846138) (lf 122606218076311) (lf 122606218076311)) (node (lf 98531217821732469624815622) (lf 7231952416195958210572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 855787287454646320) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7379454317793767374980) (lf 16912523310) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7046832169) (lf 124803965386764) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644900102929465358) (lf 8117423154432903200782) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13651122103079349665842)) (node (node (lf 14161207443) (lf 138552692867079) (lf 14161207443) (lf 14161207443)) (node (lf 64325524332597) (lf 1022439171539320858) (lf 64325524332597) (lf 64325524332597)) (node (lf 9003002018649834291348) (lf 855766396733620246) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211529)) (node (node (lf 14698373275) (lf 1135020367338389548) (lf 14698373275) (lf 14698373275)) (node (lf 12953559227) (lf 891816086956720188) (lf 12953559227) (lf 12953559227)) (node (lf 6376054815) (lf 7674701306558673305632) (lf 6376054815) (lf 6376054815)) (lf 3424567))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 10805829777) (lf 138552291098702) (lf 10805829777) (lf 10805829777)) (node (lf 7047028807) (lf 8560289126291302236172) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 8191210153817619808312) (lf 811051) (lf 811051))) (node (node (lf 9887652990688889487364) (lf 105565599621178) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550774955) (lf 1022401787338113038) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125265038) (lf 8117288049742616723476) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2072821)) (node (node (lf 47830836387863) (lf 138553901244518) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 1022438072430329888) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999917878962176150) (lf 8117450180428713984022) (lf 999917878962176150) (lf 999917878962176150)) (lf 3195157)) (node (node (lf 12684894357) (lf 126456722931758) (lf 12684894357) (lf 12684894357)) (node (lf 34638576082975) (lf 1022435875822960708) (lf 34638576082975) (lf 34638576082975)) (node (lf 1004422578034032798) (lf 8560280130087163756576) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3547567))) (node (node (node (lf 319495) (lf 774706006386376734) (lf 319495) (lf 319495)) (node (lf 88253503491431971867082756) (lf 963886874261880908) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638143177) (lf 5903651735997144842254) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 8191345264005464424508) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 927820697673220230) (lf 116561118552148) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915460010125) (lf 1022435872199081998) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 7231979442191768993812) (lf 14295916691) (lf 14295916691)) (lf 16376463576)) (node (node (lf 2214797335) (lf 981890282486972446) (lf 2214797335) (lf 2214797335)) (node (lf 1405154423310975000) (lf 846767996055027750) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 50033349713947) (lf 8117306067439661121562) (lf 50033349713947) (lf 50033349713947)) (lf 3522847)) (node (node (lf 18144022454287) (lf 1035933479491911732) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115691389089) (lf 6051171644292049518604) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241853473) (lf 8191210142822503530532) (lf 6241853473) (lf 6241853473)) (lf 3408207))) (node (node (node (lf 79791760605869320014184452) (lf 94563100622855) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 88859811120682653817520134) (lf 1135033564162474068) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140421) (lf 7231862345302922264590) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911055) (lf 8191291225207982391364) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940559) (lf 116557292929100) (lf 14026940559) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 137998776008726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510599237843) (lf 6789122477532624715798) (lf 121510599237843) (lf 121510599237843)) (lf 778303)) (node (node (lf 12416458905) (lf 810742496027377708) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559987) (lf 124807857881136) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241869909) (lf 8191345245313766752282) (lf 6241869909) (lf 6241869909)) (lf 3309863)) (node (node (lf 52228882882575) (lf 16912056374) (lf 52228882882575) (lf 52228882882575)) (node (lf 46734412161093) (lf 8191048000041778364428) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 8560118003799113007142) (lf 57731139018789) (lf 57731139018789)) (lf 3440987)))) (node (node (node (node (lf 286731) (lf 3228009) (lf 286731) (lf 286731)) (node (lf 105014031999119) (lf 1135033562417643578) (lf 105014031999119) (lf 105014031999119)) (node (lf 118211393151171) (lf 7969840193544191967244) (lf 118211393151171) (lf 118211393151171)) (node (lf 1621353596925313064) (lf 891817184522125360) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 1812062219) (lf 1035926877187244037) (lf 1812062219) (lf 1812062219)) (node (lf 15637749927) (lf 1022421578413490188) (lf 15637749927) (lf 15637749927)) (node (lf 122609573945543) (lf 8191237152325639897102) (lf 122609573945543) (lf 122609573945543)) (lf 2007219)) (node (node (lf 1220629) (lf 138552827486294) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 1130494776672829472) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 8191183113528157863958) (lf 52232641372183) (lf 52232641372183)) (lf 3326217)) (node (node (lf 8043618172539877081226) (lf 8486466138791496826924) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557138605) (lf 990895278759051324) (lf 106115557138605) (lf 106115557138605)) (node (lf 52232909938767) (lf 7969876233336327274528) (lf 52232909938767) (lf 52232909938767)) (lf 3211577))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 864779649745617040) (lf 1035944475413495892) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5973352521) (lf 8191020979543525720078) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 8191291218610912624696) (lf 1941731) (lf 1941731))) (node (node (lf 11611021453) (lf 981886982408585274) (lf 11611021453) (lf 11611021453)) (node (lf 837764100167843978) (lf 1130494775464869902) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448521) (lf 8117306064141126238228) (lf 14027448521) (lf 14027448521)) (lf 16980549813)) (node (node (lf 84023517438318590189256710) (lf 981871586225537054) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857884217955877012) (lf 1022408385884373028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 8117504223624242528278) (lf 1777753) (lf 1777753)) (lf 3326229)) (node (node (lf 14832607393) (lf 138552290164782) (lf 14832607393) (lf 14832607393)) (node (lf 4228309039) (lf 1022435875957178438) (lf 4228309039) (lf 4228309039)) (node (lf 6376104025) (lf 882795691481890852) (lf 6376104025) (lf 6376104025)) (lf 3293509))) (node (node (node (lf 1368199) (lf 927828393717252126) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 16912253004) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107537483) (lf 8191048001141289992206) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 8117450202418946539582) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140973581) (lf 119859653419098) (lf 1140973581) (lf 1140973581)) (node (lf 8707709974640019669132) (lf 1022407285298987028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 8117423157731438084116) (lf 14698569923) (lf 14698569923)) (lf 15571026104)) (node (node (lf 3825410069) (lf 7896134291938117009438) (lf 3825410069) (lf 3825410069)) (node (lf 12416622761) (lf 1022425978204897318) (lf 12416622761) (lf 12416622761)) (node (lf 12765561280206010400794) (lf 855768595756875802) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3277089)) (node (node (lf 34636831121431) (lf 1135023666410192948) (lf 34636831121431) (lf 34636831121431)) (node (lf 106115624304800) (lf 8117206980551277395980) (lf 106115624304800) (lf 106115624304800)) (node (lf 729169) (lf 8117540260117842952228) (lf 729169) (lf 729169)) (lf 3375445))) (node (node (node (lf 1384583) (lf 138550008184837) (lf 1384583) (lf 1384583)) (node (lf 1035920284480454790) (lf 1135033564296691798) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939109294114947140) (lf 8117315068041846112270) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15973843176) (lf 8191345269503022563398) (lf 15973843176) (lf 15973843176))) (node (node (lf 1204243) (lf 16912523340) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 1022435872735952918) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771141) (lf 7969714098252183502870) (lf 134704738771141) (lf 134704738771141)) (lf 3162371)) (node (node (lf 1269787) (lf 105564659433516) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 124809334456368) (lf 105015911211163) (lf 105015911211163)) (node (lf 139103053766869) (lf 8191093047033168429088) (lf 139103053766869) (lf 139103053766869)) (lf 3408175)) (node (node (lf 88521357615255) (lf 138552827101238) (lf 88521357615255) (lf 88521357615255)) (node (lf 97926681079912863791333380) (lf 8191075021639542636556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 7305766428382346068006) (lf 1892455) (lf 1892455)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 1335429) (lf 1335429)) (node (lf 7010483411371519295630) (lf 119859653066828) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8486430125394151096454) (lf 8117423153333391573004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908937) (lf 1044939574134423600) (lf 1908937) (lf 1908937))) (node (node (lf 11476770955) (lf 138550545121287) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962468516) (lf 1022431474018287628) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 131405666967695) (lf 8560280120191559106574) (lf 131405666967695) (lf 131405666967695)) (lf 1859795)) (node (node (lf 10182981059645284720644) (lf 138553095569415) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101716973740197) (lf 846764697520144416) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 8191201127926667378710) (lf 119311441748119) (lf 119311441748119)) (lf 3260685)) (node (node (lf 14832378011) (lf 1135033561478119468) (lf 14832378011) (lf 14832378011)) (node (lf 12685058221) (lf 1044938474623098940) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 8117459193125526880288) (lf 6376054863) (lf 6376054863)) (lf 3359035))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (node (lf 11208532131) (lf 138552827969622) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 675618012652552206) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 8117423179721670639676) (lf 1958115) (lf 1958115))) (node (node (lf 81604190059559036492267526) (lf 138550948454458) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538393350181) (lf 846754801915494414) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 8191102047635353419796) (lf 5839167571) (lf 5839167571)) (lf 974903)) (node (node (lf 118208171532435) (lf 105563719909406) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855654) (lf 1130506871569350692) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384981) (lf 8191345243114743496726) (lf 14564384981) (lf 14564384981)) (lf 3277079)) (node (node (lf 14832607373) (lf 16912252974) (lf 14832607373) (lf 14832607373)) (node (lf 105565935583390) (lf 1044959922079203408) (lf 105565935583390) (lf 105565935583390)) (node (lf 6376071249) (lf 8117396144929766834212) (lf 6376071249) (lf 6376071249)) (lf 3227975))) (node (node (node (lf 204807) (lf 138549069389854) (lf 204807) (lf 204807)) (node (lf 810742502000967812) (lf 1135024767666667598) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6107521035) (lf 7010483402019495477262) (lf 6107521035) (lf 6107521035)) (node (lf 909415) (lf 8191246185913173721150) (lf 909415) (lf 909415))) (node (node (lf 2214731789) (lf 12885991524) (lf 2214731789) (lf 2214731789)) (node (lf 34637904994319) (lf 1022420479438716948) (lf 34637904994319) (lf 34637904994319)) (node (lf 51133264076869) (lf 8191345242015231868948) (lf 51133264076869) (lf 51133264076869)) (lf 139104127525053)) (node (node (lf 5973155865) (lf 8043744273325080887326) (lf 5973155865) (lf 5973155865)) (node (lf 864792845361676440) (lf 1130525563401519142) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 122610245066907) (lf 8191201130125690634266) (lf 122610245066907) (lf 122610245066907)) (lf 3195173)) (node (node (lf 52231030448159) (lf 138550545514548) (lf 52231030448159) (lf 52231030448159)) (node (lf 5570650179) (lf 7010429357724455305228) (lf 5570650179) (lf 5570650179)) (node (lf 12986931216839938277408) (lf 828753594659766310) (lf 12986931216839938277408) (lf 12986931216839938277408)) (lf 3359063))) (node (node (node (lf 1384581) (lf 3624255495) (lf 1384581) (lf 1384581)) (node (lf 2751782949) (lf 138001326563388) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114897932) (lf 990869989521489934) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15839592656) (lf 8191345279398627213400) (lf 15839592656) (lf 15839592656))) (node (node (lf 1812127763) (lf 963883579015348302) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 1022405086678351898) (lf 12148170915) (lf 12148170915)) (node (lf 121510330671253) (lf 6936714444521079078934) (lf 121510330671253) (lf 121510330671253)) (lf 3293443)) (node (node (lf 10671579283) (lf 105564659613740) (lf 10671579283) (lf 10671579283)) (node (lf 9224218816401005428890) (lf 1022420481854636088) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138553297944788) (lf 990879885126139936) (lf 138553297944788) (lf 138553297944788)) (lf 3211569)) (node (node (lf 88521357582479) (lf 105565599137850) (lf 88521357582479) (lf 88521357582479)) (node (lf 116561454579844) (lf 8191093036038052151308) (lf 116561454579844) (lf 116561454579844)) (node (lf 108203214782563297027211302) (lf 8117450189224807006246) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 8191210140077751713934) (lf 954876383585796174) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 8191246158425383026700) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 999920069864292400) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 12886007862) (lf 13624270987) (lf 13624270987)) (node (lf 3959808043) (lf 1022398488803180558) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125297862) (lf 8191029990041315360788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007157)) (node (node (lf 14295441557) (lf 16912523364) (lf 14295441557) (lf 14295441557)) (node (lf 103916265447589) (lf 1022424878290599968) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 8117423158830949711894) (lf 122609976631495) (lf 122609976631495)) (lf 3244303)) (node (node (lf 12684845197) (lf 12885344302) (lf 12684845197) (lf 12684845197)) (node (lf 1564735) (lf 1022438074443595838) (lf 1564735) (lf 1564735)) (node (lf 122610245099679) (lf 8117540257918819696672) (lf 122610245099679) (lf 122610245099679)) (lf 3506491))) (node (node (node (lf 1351813) (lf 3473791) (lf 1351813) (lf 1351813)) (node (lf 12013854883) (lf 126456722931812) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 7231799294908138962958) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 8191246184813662093372) (lf 1859787) (lf 1859787))) (node (node (lf 113810124972175) (lf 113262583652430) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538124849165) (lf 1130511268139532302) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107586579) (lf 8117396136133673811988) (lf 6107586579) (lf 6107586579)) (lf 16443580633)) (node (node (lf 963857191877664902) (lf 105563720089630) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 31339772813353) (lf 1130522264732368932) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564368537) (lf 8117288053041151606810) (lf 14564368537) (lf 14564368537)) (lf 3277083)) (node (node (lf 990895282853200012) (lf 105565196484660) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12886466718) (lf 1022439175968505948) (lf 12886466718) (lf 12886466718)) (node (lf 6376005665) (lf 8117414159328276348964) (lf 6376005665) (lf 6376005665)) (lf 3440973))) (node (node (node (lf 598033) (lf 810742494416699399) (lf 598033) (lf 598033)) (node (lf 30239724199971) (lf 8043744303011894837332) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698504387) (lf 8191075022739054264334) (lf 14698504387) (lf 14698504387)) (node (lf 909359) (lf 8117540274411494113342) (lf 909359) (lf 909359))) (node (node (lf 5436088337) (lf 16913006725) (lf 5436088337) (lf 5436088337)) (node (lf 91277957943849737030778894) (lf 1022439171136667668) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726248130400632900) (lf 7010456384819777716246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1139548160517701820)) (node (node (lf 14563877015) (lf 1135033560538595358) (lf 14563877015) (lf 14563877015)) (node (lf 11584834534455804051482) (lf 138001326243888) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9224371956933029609626) (lf 8560145018799807512602) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162407)) (node (node (lf 34636696870927) (lf 12885524534) (lf 34636696870927) (lf 34636696870927)) (node (lf 13624729795) (lf 6124994649384040972300) (lf 13624729795) (lf 13624729795)) (node (lf 811043) (lf 999890383049981990) (lf 811043) (lf 811043)) (lf 3211609))) (node (node (node (lf 1646737) (lf 12885278727) (lf 1646737) (lf 1646737)) (node (lf 3288670245) (lf 1022399588180606988) (lf 3288670245) (lf 3288670245)) (node (lf 52232238784527) (lf 7010609502809062080526) (lf 52232238784527) (lf 52232238784527)) (lf 974899)) (node (node (lf 12013707411) (lf 138552290631758) (lf 12013707411) (lf 12013707411)) (node (lf 837768498751226002) (lf 1022421579353014298) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8117540287063797563540) (lf 7010510428015306260502) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3514795)) (node (node (lf 12550627475) (lf 105564659810348) (lf 12550627475) (lf 12550627475)) (node (lf 1423171021246464044) (lf 855787289937690684) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 778331) (lf 7674692299359418548256) (lf 778331) (lf 778331)) (lf 3375413)) (node (node (lf 122606352326799) (lf 1035933479894564922) (lf 122606352326799) (lf 122606352326799)) (node (lf 56630687899719) (lf 936825693676109836) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071984270166999206) (lf 8191345251910836518950) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3506533))))) (node (node (node (node (node (lf 286727) (lf 3539303) (lf 286727) (lf 286727)) (node (lf 105014032031887) (lf 1135024766324490298) (lf 105014032031887) (lf 105014032031887)) (node (lf 98531217821735768226848774) (lf 7674674273965792755724) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282128667113555558440) (lf 972880879511109680) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1138699) (lf 16912539694) (lf 1138699) (lf 1138699)) (node (lf 7046897705) (lf 846753702403866636) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644899552838074382) (lf 8191210130727875624974) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2056437)) (node (node (lf 12013756563) (lf 138552693284948) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 1022407286104293408) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 990874387568001046) (lf 1761367) (lf 1761367)) (lf 3227913)) (node (node (lf 102815008776339) (lf 7896161321232462676012) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107381) (lf 936852083230507068) (lf 12685107381) (lf 12685107381)) (node (lf 778319) (lf 7969849211738563002400) (lf 778319) (lf 778319)) (lf 3473719))) (node (node (node (lf 1335443) (lf 3473779) (lf 1335443) (lf 1335443)) (node (lf 12953329823) (lf 963886881375436884) (lf 12953329823) (lf 12953329823)) (node (lf 5436416069) (lf 5534689832924518449166) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 7674728341350577111096) (lf 614443) (lf 614443))) (node (node (lf 9887797105876965343236) (lf 102263641702458) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11611234443) (lf 1022405085873045518) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092016033906830) (lf 8191075026037589147668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007253)) (node (node (lf 47832447000599) (lf 864785697058684958) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 1130524463487221792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 972895731106496662) (lf 8191237156723686408214) (lf 972895731106496662) (lf 972895731106496662)) (lf 3227925)) (node (node (lf 14832378005) (lf 16913006638) (lf 14832378005) (lf 14832378005)) (node (lf 4228341807) (lf 1022438074846249028) (lf 4228341807) (lf 4228341807)) (node (lf 122610177982622) (lf 7010510435711887654948) (lf 122610177982622) (lf 122610177982622)) (lf 3178821))) (node (node (node (lf 581639) (lf 837756401169678366) (lf 581639) (lf 581639)) (node (lf 88255274378863047984037892) (lf 138552692867148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 693632411162066958) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 8560280145480326545468) (lf 1941613) (lf 1941613))) (node (node (lf 927828394321764486) (lf 117660629778437) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1062952877763674276) (lf 1022438071222370318) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14698602707) (lf 7305766418486741418004) (lf 14698602707) (lf 14698602707)) (lf 16376463544)) (node (node (lf 3825410071) (lf 105563720286238) (lf 3825410071) (lf 3825410071)) (node (lf 106115288703145) (lf 1022420480646676518) (lf 106115288703145) (lf 106115288703145)) (node (lf 12765570287955625001034) (lf 8191093043734633545754) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178785)) (node (node (lf 34636831121435) (lf 138551351476276) (lf 34636831121435) (lf 34636831121435)) (node (lf 106115557171361) (lf 639588116121894924) (lf 106115557171361) (lf 106115557171361)) (node (lf 761937) (lf 8117450188125295378468) (lf 761937) (lf 761937)) (lf 3440975))) (node (node (node (lf 1106053) (lf 954857684640038919) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 981902373222563926) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 8117306060842591354894) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927441) (lf 8191327254005001420868) (lf 16040927441) (lf 16040927441))) (node (node (lf 10805715085) (lf 117656804573260) (lf 10805715085) (lf 10805715085)) (node (lf 1369121227842846736) (lf 846759199962005526) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 119311307530389) (lf 6936696430122569564182) (lf 119311307530389) (lf 119311307530389)) (lf 7986864223)) (node (node (lf 14563942553) (lf 7822230229749414133804) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 138001997414448) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869901) (lf 7231862355198526914592) (lf 6241869901) (lf 6241869901)) (lf 3375405)) (node (node (lf 52231030431767) (lf 138552290164790) (lf 52231030431767) (lf 52231030431767)) (node (lf 55530505183301) (lf 6051252709085342334988) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280644) (lf 7010609516003201613862) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473755)))) (node (node (node (node (lf 286739) (lf 3260777) (lf 286739) (lf 286739)) (node (lf 122606218043535) (lf 113262583201868) (lf 122606218043535) (lf 122606218043535)) (node (lf 127007486173379) (lf 8191201122429109239820) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908967) (lf 972881979022753840) (lf 1908967) (lf 1908967))) (node (node (lf 5033385995) (lf 1035926877187244039) (lf 5033385995) (lf 5033385995)) (node (lf 12416524453) (lf 1130507969470382092) (lf 12416524453) (lf 12416524453)) (node (lf 114912858267791) (lf 8117540248023215046670) (lf 114912858267791) (lf 114912858267791)) (lf 2056419)) (node (node (lf 46732801122323) (lf 138552827502678) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568007182266614972436) (lf 124805307564064) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038939215151174) (lf 7010609507207108591638) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178765)) (node (node (lf 10805797013) (lf 1135024765384966188) (lf 10805797013) (lf 10805797013)) (node (lf 12953559221) (lf 1022438074309378108) (lf 12953559221) (lf 12953559221)) (node (lf 6376087639) (lf 8117450185926272122912) (lf 6376087639) (lf 6376087639)) (lf 3227961))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 138552693751892) (lf 1335331) (lf 1335331)) (node (lf 7047094345) (lf 5682272792713718054926) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 8191345261806441168952) (lf 2056429) (lf 2056429))) (node (node (lf 774698310208405636) (lf 102263641899066) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 124804099604494) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 8191093040436098662420) (lf 14027448465) (lf 14027448465)) (lf 16443416757)) (node (node (lf 84023517546404981246148614) (lf 138549068677150) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 1022418281489170468) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401685) (lf 8191291199919214952470) (lf 5973401685) (lf 5973401685)) (lf 3162391)) (node (node (lf 12684796045) (lf 138552692867118) (lf 12684796045) (lf 12684796045)) (node (lf 4228309023) (lf 1022438074980466758) (lf 4228309023) (lf 4228309023)) (node (lf 6376104017) (lf 972867685371478052) (lf 6376104017) (lf 6376104017)) (lf 3342661))) (node (node (node (lf 1630343) (lf 954849991481524254) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 138553900974156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5167996939) (lf 720654008926339086) (lf 5167996939) (lf 5167996939)) (node (lf 2072813) (lf 8191237178713918963774) (lf 2072813) (lf 2072813))) (node (node (lf 2214731791) (lf 119859653066759) (lf 2214731791) (lf 2214731791)) (node (lf 1062952877763625100) (lf 124804502257684) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698569875) (lf 8191210134026410508308) (lf 14698569875) (lf 14698569875)) (lf 2072827)) (node (node (lf 5972893717) (lf 8043708244528061857822) (lf 5972893717) (lf 5972893717)) (node (lf 12416622745) (lf 1022435873809694758) (lf 12416622745) (lf 12416622745)) (node (lf 12765570287405265141786) (lf 999883785980215322) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3359011)) (node (node (lf 52229017165847) (lf 8043744285419708792884) (lf 52229017165847) (lf 52229017165847)) (node (lf 106115624272032) (lf 8190993956846249820172) (lf 106115624272032) (lf 106115624272032)) (node (lf 5973352481) (lf 8191327236412815376420) (lf 5973352481) (lf 5973352481)) (lf 3424597))) (node (node (node (lf 1646727) (lf 138550008913964) (lf 1646727) (lf 1646727)) (node (lf 126455112851590) (lf 138553095651418) (lf 126455112851590) (lf 126455112851590)) (node (lf 100344237589254090412032012) (lf 8191102044336818536462) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130857723298000) (lf 8117540284307098763344) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1543675923) (lf 16912056327) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 1022438071759241238) (lf 3959857203) (lf 3959857203)) (node (lf 119311307415701) (lf 8117288050842128351254) (lf 119311307415701) (lf 119311307415701)) (lf 3195139)) (node (node (lf 50031738740763) (lf 138550008266796) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029098) (lf 124809468690480) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853205) (lf 7969741125347505913888) (lf 14832853205) (lf 14832853205)) (lf 3457327)) (node (node (lf 88521357615247) (lf 138553095569462) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681115941660810297348) (lf 7231862344203410636812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 7674701309857208188966) (lf 57731273252903) (lf 57731273252903)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3441003) (lf 1597573) (lf 1597573)) (node (lf 8191075032088930599054) (lf 12885721164) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486466154191170060422) (lf 8191210129628363997196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908905) (lf 936856480001851440) (lf 1908905) (lf 1908905))) (node (node (lf 13624254603) (lf 138550545801268) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 1022435872064864268) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 5903633724897170210836) (lf 113813078204559) (lf 113813078204559)) (lf 1859763)) (node (node (lf 12147925139) (lf 138553095938138) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740181) (lf 1022420480244023328) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 7305766419586253045782) (lf 122610110881991) (lf 122610110881991)) (lf 3293453)) (node (node (lf 10403094669) (lf 954862082686615598) (lf 10403094669) (lf 10403094669)) (node (lf 16980091061) (lf 1022424880303865918) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 7969930276531855818784) (lf 6376054815) (lf 6376054815)) (lf 3391803))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 11476967587) (lf 119859653148762) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 6789077437138304417806) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 8191210156016643063868) (lf 2056431) (lf 2056431))) (node (node (lf 81605370651179753903570950) (lf 12885524485) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941055082509) (lf 1130506870092955662) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 855765297221992468) (lf 6107603027) (lf 6107603027)) (lf 7986798679)) (node (node (lf 711652314142883974) (lf 138549068742686) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730989123407855638) (lf 1022421580024102948) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 8560280124589605617686) (lf 14564384969) (lf 14564384969)) (lf 3326231)) (node (node (lf 846764701211852940) (lf 138553900974126) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12886466746) (lf 1022438076188426328) (lf 12886466746) (lf 12886466746)) (node (lf 778329) (lf 7010609514903689986084) (lf 778329) (lf 778329)) (lf 3260743))) (node (node (node (lf 204805) (lf 138549069406238) (lf 204805) (lf 204805)) (node (lf 810742502202318980) (lf 1135026966689955918) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13893198019) (lf 7231844330904412749838) (lf 13893198019) (lf 13893198019)) (node (lf 7449927759) (lf 7969930293024530235454) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 12886007908) (lf 3288473613) (lf 3288473613)) (node (lf 61026184060943) (lf 1022424877485293588) (lf 61026184060943) (lf 61026184060943)) (node (lf 51133264076821) (lf 5903651740395191353366) (lf 51133264076821) (lf 51133264076821)) (lf 1139548161054703836)) (node (node (lf 10268893333) (lf 1135024764445442078) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 138001057775664) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 7305766421785276301338) (lf 122610245001371) (lf 122610245001371)) (lf 3227941)) (node (node (lf 17044242358287) (lf 1135033562014990388) (lf 17044242358287) (lf 17044242358287)) (node (lf 13356277955) (lf 7231790286609372577804) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 846767993437683750) (lf 827491) (lf 827491)) (lf 3424599))) (node (node (node (lf 1646725) (lf 9060139054) (lf 1646725) (lf 1646725)) (node (lf 3288670247) (lf 1022395190134030348) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 999877188910448654) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 8560289170271767347292) (lf 958547) (lf 958547))) (node (node (lf 5570256915) (lf 981897977524863054) (lf 5570256915) (lf 5570256915)) (node (lf 12148170899) (lf 124804904910874) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206549) (lf 7010501420816051503126) (lf 134705007206549) (lf 134705007206549)) (lf 3326211)) (node (node (lf 10671579275) (lf 954868685662224428) (lf 10671579275) (lf 10671579275)) (node (lf 9224227823600260169882) (lf 1022424879901212728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 999887084515098656) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 105014166282391) (lf 954868686601748538) (lf 105014166282391) (lf 105014166282391)) (node (lf 116561655931012) (lf 6936723446222775697420) (lf 116561655931012) (lf 116561655931012)) (node (lf 128108608413863) (lf 8191246172719034187814) (lf 128108608413863) (lf 128108608413863)) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 963883582840553550) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 8191291194421656813580) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 1044956066809086000) (lf 909387) (lf 909387))) (node (node (lf 7453250302387237781643) (lf 16912523318) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959775267) (lf 1130484879860072462) (lf 3959775267) (lf 3959775267)) (node (lf 8191291231262545068174) (lf 7010456383720266088468) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7852564565)) (node (node (lf 14295670933) (lf 16912539748) (lf 14295670933) (lf 14295670933)) (node (lf 101716973625493) (lf 1022425977802244128) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 8191210135125922136086) (lf 118211661586583) (lf 118211661586583)) (lf 3260687)) (node (node (lf 14832328845) (lf 16911876142) (lf 14832328845) (lf 14832328845)) (node (lf 34638576148527) (lf 1022439173955239998) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245034143) (lf 8191327234213792120864) (lf 122610245034143) (lf 122610245034143)) (lf 3522875))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (node (lf 8338730055520019054755) (lf 16913006692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 7969669057857863204878) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 8191291220809935880252) (lf 1859755) (lf 1859755))) (node (node (lf 113810124955787) (lf 113262583668814) (lf 113810124955787) (lf 113810124955787)) (node (lf 90673421238059478307651620) (lf 1022425976594284558) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430150867) (lf 7010609506107596963860) (lf 14430150867) (lf 14430150867)) (lf 16443580601)) (node (node (lf 963857191810515078) (lf 927847086958428190) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772813337) (lf 1022438072698765348) (lf 31339772813337) (lf 31339772813337)) (node (lf 977398781112287384) (lf 8191075029336124031002) (lf 977398781112287384) (lf 977398781112287384)) (lf 3293467)) (node (node (lf 990895282853150860) (lf 954868686199095348) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12819316894) (lf 1130525567025397852) (lf 12819316894) (lf 12819316894)) (node (lf 778273) (lf 8191201135623248773156) (lf 778273) (lf 778273)) (lf 3457357))) (node (node (node (lf 335897) (lf 810742499986800684) (lf 335897) (lf 335897)) (node (lf 56628540203047) (lf 1135024768069320788) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504331) (lf 6125057700878335901710) (lf 14698504331) (lf 14698504331)) (node (lf 7449731119) (lf 8191327250706466537534) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436219409) (lf 16913006599) (lf 5436219409) (lf 5436219409)) (node (lf 26941189365801) (lf 1022401787874983958) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762089264516544363790356) (lf 8117261029244364079126) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9335178535360133824700)) (node (node (lf 10805780629) (lf 105564659367980) (lf 10805780629) (lf 10805780629)) (node (lf 11584834534455803985946) (lf 138001460478000) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9224362949183415074970) (lf 8117450182627737239578) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211559)) (node (node (lf 52228882915343) (lf 116561118134326) (lf 52228882915343) (lf 52228882915343)) (node (lf 14161600707) (lf 7010438364923710062604) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 1044926379994775590) (lf 1892579) (lf 1892579)) (lf 3277145))) (node (node (node (lf 1384601) (lf 12886007854) (lf 1384601) (lf 1384601)) (node (lf 3825541157) (lf 1022401787203895308) (lf 3825541157) (lf 3825541157)) (node (lf 43435743043599) (lf 8117414147233648443406) (lf 43435743043599) (lf 43435743043599)) (lf 811091)) (node (node (lf 14161191059) (lf 963886877550231636) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 1130507970409906202) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 7305658333195195957270) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3547567)) (node (node (lf 14698111123) (lf 138551351410732) (lf 14698111123) (lf 14698111123)) (node (lf 173726931255340) (lf 882808887701962812) (lf 173726931255340) (lf 173726931255340)) (node (lf 6376087583) (lf 7969840204539308245024) (lf 6376087583) (lf 6376087583)) (lf 3424565)) (node (node (lf 122608365609119) (lf 138551351525434) (lf 122608365609119) (lf 122608365609119)) (node (lf 56630687948871) (lf 972854491231944716) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071983720075411622) (lf 8560280133385698639910) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p26313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cd444b481384ae175c3488085095e2ce420c8b3d1026048c5dd8b091ea2275a5ddcf5113292cf63688b3d161226442c8898496132cd45844b3d8da2274c2c889ca96731a445dd8123102615dc291850490270cec3698f610c962c2459a89d70d62204a59ac37b04862cd41e08b3896131b4c4dd8243167a174458448139ec60a6c7af86d113de279432a86eb0ace11344094f6385de0bc44dc4f6192e626544b786b505e23d7e32a86eb066e20ec3c2c82d0f092eee36886911ec2149c2d18bbb0ba22caa7adca8f0c1e185c5ae8f631eb63d7a7b1c069151e183c30b8f3a9ec31a442bb85250a093d7e47080849ebb1a84412c82d104a1a127adc06b1e751c6641787189eb320ac3a545058da23d642828a689eb3163c2ca8a569e773cec52089a704be278a7abc9ff1eab0e8c4f14f518d6219542938f510a493d4e77886ea9ea315dc1fc86eb1de217c27a7cf2f0f353d3641887109e8f0e9c4cf479796ba18dc3cb8f3f8c2e19b25aec6370d0e185433587e988821b123cbcf3f1e8e1e5c31b86710cda183c25486d10c821b4c5378a0b123a247c51f8a73010a0d2c32a80e9095e27541658a59149a264c12b857d08a2159c326829b06f62cd43f482b716b93d2e07580849e9302b41654f478f2e3d1c1a98a3e9e8f1a1c364816707a228fa7a2c39d079d3d0e02187310259299e2be8a669e8318dc3384f3b8da60edc1378b4895ff3a4c3c14a8f8c6e19b23abc82b0ead1e5e1bc86d10da61a1c5378a0b1e723cec4ad859302de2a3c363860f14e6195435886eb10722934419844d0fc61e5c2a7868306b92a3e57f819d0da6282c79c891d147e0e3c1c883c106a2095c4c98a8f16be0adc59c4f3d81ca021257fc6d314161b445378f3b12b605bc79c8aff1e7a3cfe3698a0b1e721b4453786370d0e3cfa79dc6370da229bc3698a0b1e721a1c79d8f3f8d921b1c30086170c2a183c53986710d62195448f891d1e7e29642578a4d010a15f42b3844d0a721bac53588391df23caa79fc6b10caa17642c884510dd620f441c881f106620143f18f2114d614d4531877114993cee79d8f3d878228fa79dca3f0da6282c79c891f123a18dc1c78391044e264c1e7835116be19c4336825708862ce475982b701d22a3a79cc3a313e114162c88a5489fb13f434585049e6f3c942af8645099e133415382a300593a360bc87ef87123a323f5c79f0f4a1faa3f0c7ef0fc13c8e35d8f229dcf1b447734ea78d9e1aac2b986d68faf20b43eb48139d4e204a79ac7f50f953cce3d2879e9e631e1c797c81f10093bb63148eed0f353bae1d18eea9e5b10442fd4f2b897615e42a34f2982de3c9e2bf854a8f8720dc3e1476f8bb21dba792c63d0d2a157a791c12906713c861ff85f09e3f193c36c4815887e0212409c7e3102a204a78ec6d31cfa0dd474082f905f63bda78dc7470e7320bc39c4f198e9a1c2638480649cfb1b4c32182a9055639f23c7c82b0f1d3c5e40a88330f891e4e3f687929e2b20643144f138ca211647804ef58da61a6417c82fb1dea1582788c6d30ab61a641bb4eff9dfe1f5a787c68d0d3213fa786c8370fc13c2e32e8eb09e131aac2b986da9e0f198c7634f05820204fa262c52f0a21130e26184c500593c0e369818b10013c0633186449dff20b441d4efd88b6115c01645f58bb217d277dc5df0cca10442ff4ee38bbe178c13548138a8e19fc31447e988e23b8c3dd867f0e031c0440986288dfb1bf43f44ef990661f8a77bc45f1deb11740164ef19de220ea779c5e10bc600b2400c4c70b3a15823dfc81f0f7d1dc625b85690a8d1db611e82708df3176431488150df21db4400883905ba17d424086ea8df717643cb879b0df21bec3b6880110320b742fa847f0c511bfe37f87709de320b4401476f87fe17d216dc6eb0ede0b6a777c6290fce3bb640f88189dd70bc41ad4ee9853a0bc41b14ee78d5615b436b4ee38a8e11c477187e09dcb20d4771c8370f751dbe3b7881f10793b8606480c7004201e409c4edf81f2048276ec04d04d13b6e1a180650f221c2640e87089db30f5c20a432f807a0a2411a8252864b0c94346832e9daf1c9441887489dab131c2ad40fd81fe03f434d4ed3800600140b84ed185e60dba289c5130d353b3e01d816101093af62fb84391d793b362ef85f90c893b2e11a82509d931aa41944ec78da60a943224ec582d211147604ebd809a3af2761c00d00020ad41224ec1809a0a2c0424ebf90621dd275ec26d0056105a75dc04f0872021275cc355065b1aa41964eb7834606a4196475590621d5275ac289009a08d413647b1905e1ec2759c35106a60212758c6b5075e1baa757c825105a1e62756c0790a7d3aae3e086290dfa206a754c5370a453a2e26386d11d16158422e84148f2b20dc3ca47ef906e1fba753c6f9107139ee73d85609d4b1b4c152838306e53a3e2eb86a10c963a3a751c0a104820b32750c6cf0ca60e6435286d89d3f1ccc415871c9d3b0d2c1944e9b887a1b120f5c12903d53a6636884c70b3611642ac4e978da2131c2cd84590ac13a5641c8e9390661e5a748c2ef06b53a3e12185ea9d1b0a941b94e8b88b2131c2b04e898c5220e441988149d0f0f5c21986a707e53a1641b88349d071bf441f4e818abe1a641ba4e7f8ad6137273ec55f1cf71334267802c9cf3160422483ff0905) (q (ReplayFast.packedGroup 6 0x95a129c03d04a5095601e825487e300fc1f843f5807e0fd21f9c03f07e50fde01f83f686df1b4c1b743718da60dc21b9c6d306e50dd636983748dbf1b3c36f46dd8d9e1b7236cc6cf0db11b5e36786d696bb00f45ae4f258da23c92771c04d1dc53a1e01f8e869e2f3c5c3144f6d870a0efa376c6ed00213dae060809b013a19127b4c06502221c943824f67882e17841ef869a9ecb1a6c0858f5a9ec318fc15582a90d363d7e26484cb00593d6e31f863d013e3bca741c1bf0376024c05744858cb6121437587cb9d061f2a1eec3dd08293d6634486c49ea702740614f478c96090c15f4f418b1615f44ac4f2d8cc6177c3078f2c97772eec02785289e77178c31f825305913c862eb85d914e53afe22484ab09093abe353853d0d913a4635886b314d936a62c3858314a9361673b8dd10bca39a262fc52517ef1a2c3644bbf8d4e14d43644aad8cba19544db445b804a116c5564bbb8a5214941ef8414973712fc2804b718b0e15f452b4b6782ba056c3644b638d8a1b1c0b4835496bf29041ff8a3496bb01b400e825296af321c72d847b1ca92d5669e8cef03ae316a5a9c6a70a761b125a4c663095e19c25a1c5d90cb21ae412f85f2967b053476d4b358d16145436448558d520bcc42a4b2b8bae1fdc3be85e9061a180419d86c695cb177c5724b118f021dae40f876a961b1ce40b84b09853a3a42572c60f04d12b2630786610cd92b065608e388f93207c3e44ac18bca38c242ac03b007a2152547c2fd0d3529e614e839f06b5248e01d803d1245200e18687fb8ff6207c3c04017807600f4442880311ba005c449892386960e3c1924017802e183c49186590c0224742eb86a1113e1ae412f85f30ffe20dc3fb85e90c9223b240cc7f9105a1da2401c0170c1e248c44286590c0224742eb803b007a237440188930d520d2c192832b113e0de41c6838105d61ae412f886f116617cc14c839f1031200e48e8243100621ba40ccf4f06b5200e01e803907220b3a37dc63b0ce11be614e82ef1dda0d6a2f6cd850b9a361a23fceaf0d09005e00b86350cd90b3653c806484d70a941c482cc84d319842fe4017802e23ec331866c80cf13042b78502802f161c32d8885002e227c35a880311b9005e48e8067002a01d443780171246198413485fc802f192c009847700ce01c40628885002a01d42f6826b0df2227c03b801708ee019c2f684150d620a6432d8039007a0eb412f847f05b60ad415b8bf68df301d403380150bda09ac03b801708ee1054358864b110a0a640098071018a196c01e8379113e0eb412f847f0df6090c46e8eeb11260e04459447f8d62196c1d6825f18be36a423f86f8900700e401e82cf06f20e3444982c9052e0a9445983a70dd60bbc41c8e9306b51e5e401882d0f8d0b5e16b8039007a2a3c3cb8b5d0c823d04164881890ab0d2c19548198c1e18042eb86d10d221b4c4768649122622cc491886f089a0a6c35886550c52205c40c882d103e200c3f385f107f2113403884b10ace15f47958f290ee2243442a89030b422af629a85229573207c3fd4ab392720ebc4ec470790561c1c0324ab183a224ae49583a712712aa60ad80848fb71f6c397c82f0e5d208e41988230d092a8e7ac87328e4b20c439247118e223afc1744a9f80ca029453ccf4d0e09294e1698876902703bc09646378b06161c52942d7951e183c30b86010f2e2d7431b867110260b5a41ac8350aca159c5234835949615ac530480582ba04da343c2e706860ff63c7877685af1a1c36486d116122cd41fe82d701ca02140b3853d100a15d42df85b1164d20163688505092615d459585cb177d141607284b087fb14b42eb89b3136e15f432a86b10dd620d441e8837103e1f3440283fd135e14d429e89b1010a3c8425789ac87fb159434f84b709ba0fa44d442d78d0e1b2455c86d116122cd413782d70a0a0ff404280cb01d203ac2578a7905a62d5c5b885a90b46084429a8517167a2b9253cc0450da22aa45598ac914f2054413c85a90b4600c410885350a2e2a8c1fb8ac106622c3455e43fd808a1b440a0853902ce05740b1853d16222aa45598ab115462b2454f80db04f20cc42d1848d006627cc4f68ac107fa3b6a588c6d105a62d5c5888b7115ca033c2d1848d167b0cc41fb8b3c8a0b1a1c3648b490a0a12bc042816716852d2629c808501d62d0e5a182d30b7e2c425a1c5bf15512cf60228b5716222d8c5b3827902a200dc586c41f1db52ab620b84a685af1a1c36486d116122cd45a18aad05ae175c3688b0d14e21ac42f98803105a20ec37585830b622cf45344b0d8da215f45aa8b49010a03ac2578b0d0b46172c59ec53516792d2636881670a7a2c342e58b3d8aea2d4a59ac5d7122e249432a86b1110e228c12f857d1ea617ca55cc6870d922c245af8b35079e059c07580850092013455c8b4905a6221a59ac6870d922c244708f3a96131b4c1ce8b09166a02140b383cf1ead2cd61ce80eb079e2cf2409cb3510252cf63698f56966b1b4c59a8b3987460eb44d14b358da62c6e7a389da96131b4c45a83a31145204e54786c30c6e19c430786170c021e5c5ae86411eb60d2c1a9881316123acc760801d124a228c1298887058e097c1e08b48961318dc338864101d203ac16583c11736174458d481384ae2c2404280eb10252c2636988b510e6) (ReplayFast.packedGroup 6 0x11642cf8560a04f0a941c482caa04b0a3c12850238396051480d80f50e3a1ccc0964815807e2052810c9c712fe0dec4ff501f812202ba80ec4bb096a298280dc08d016d099e13b8266a0330594116501789ae044a80ac7050f521832809cf5f0a4920ae219882aa02308c4122500f877a0dc2806c2a506e5402e0ac813ca013038c06350078e4a1cc2802c3b120071974375500183ae31527f4c6491fd13ffe22684728fbf1c243ef47db8fb614ca3efc7df0a653ff608081389ff70a941c4836e9ff304a419b4ff78b9a11b27dac52d1f690b6e32e82da9feb199420885fa8bd3090c35085e89fe719f43754ff187063f027f7c6a50db13fb60b783609fd7090c1864549896e15227f4c3e90bd53f9e1de8fd09fcb0e1c7684fd1870e3f42794c44d1e513f8e12f8f229fc33bf43224fdf8f1e0d127eecf6106e93ee63328fb896a7188c2a34837977e14d45a988369fb70ddc0d0836e9fb302440164fd78cb63ac27eac6a906961b227e9c157026d3cc635c825f16863cc419a4fd185e60dc25a9c07716a520b632f882c9f9f0aac1b94fcd8f421c9c0884f199e3208827cfc0b30cbe3afa288cf9f0a21131609486bb096a131274ec6a91d393f2e32182ca9f93057409e4fc7851609ba357c6af023e13fa1fec3f109f90ba61fe82e89f8b0bcc1944f8d87123e32648cd33039632427e1c159026d3f06152836e9f7f0bcc34d4fbd85520aac2614fbb82ca02127dcc41109390f6e1ed83f29f6f1a8c4124eff9dfe14427dac6010d893ece37e85489f63047c29f4faf830a0dd27d6c4c109f53eae0c28f1c9f5308e41274fa7830a0e1478e4fa587ae104a7d1c1c30a213e86324852f0d3e12d42b587d187d2137423687bf0fa13e7e3ec86849f3b12fc27d4f9b8c2217ea7c9c28d1db92d4e29b8083010201f435384bf16a63aec21f8f929f331bf43424f9787d239ea7cac09901813e4e280852701f204da7c8c1011f1f056c09b48379776056c09b8837005210527c6c2a506e93e2e1c383749f1309ec383454f8752153c1ae4f878486209a6d0c099019135be6b785ef1b413e163828f838ef60b9a418c649106139ee2b48e7b0ee13e0641c8ef90ee139fe1f4852f096a1a7c73f4f7f8dde1c6a7bec72f0ded3dee04c80c29ef3180429686cc9eef159c2268f2a9eeb13042ac4ee18ace3b827b9c5e71ed7137479bc7d30ff9204e25588129e2b03940634ee98f921f9a770c44d0a8d3b0e1418eda9d1712dc740c4510a8d39ee26e87cf0fc939e6080813696571c143bd82e8906f14a429184cb026d20ce263855890630fa42f3482f853a0d8a3e3c7c70fae143a416c2990fc5127e31c849e90570f5c20b48298dda1bda3b8c44d0ee1209e3508b2a90431b4479b481f80923daa22dc01908b520763688e7a9037013c74548178da63a02409c6571cf120460218812859f1944167426b8ca209aa407c15b06a920360258ee08fff0e7c77447f984fa3b0a2f3c5d70bcd044601981108be317642f84247806a091a124c0350491091601a824487db00dc1f643eb806e0faa1f7c03707dd02a601880a8814b00c405240a78062029a097c043025d04b6021812c8263010c098412b808604aa05ac041016902e602080b8816f010405b40bb808202ea131c04504c50996022826484c30114130411580660452133c04504cd044e01981128807011c2014405808e1012200c047080110260238408880f011c20345f38bb217ca3a7c8370e9d1c2e41b870a8feb20dc3ff47d5906e1f52379c81d0de51d8e40e87628eb320743ac4715903a1c523f6c81d101d1de640e87788e3f207438f47b7903a1eda378c82b0de11ed6415880c8f5720ac3d5476190561d82399c82b0e651c9e41587268f4b20ac3da42338f4a08ca3c5c7a50f151d163d287448fb31fd43ec47d38fea1f4a3e0c7f50f811d0e3fa87428fc7207c78a477f905a1dfa3e7c82d0f9d1ebe41687f88f471e8c3d747b98f461ee23d4c7ed10211dee3f6877a8ecb1fb43b2475b8fda1d6a377c8310ddd1e7e41887a88ddb20bc376475d905e1d72342c8290d091d4641386848e9f20843424629903618a2386c8170c5108ce3a882328e171d3c11940658e1a0192382c70b00c91c0e38280648def1c0c03240118dee0042379c6f300211bd637a80108de31bc400846ef8dde00422a7c79f0f4a0d7e42086ea86bb164c1d4816f06ba1a0c1af86270cfa1884375883910661f8c2a745e98bae17a22f5c5d70bd50f7602783dc9ea701247a94f718ca22d22402c04b100909a62ef826885af1b3c16b47ef8da61fba746c6d31d193c7e3678f1e8edb01343b64f6f85123b72784c6cf1e113b7e01d8ede9db3013c76c4f0580963c12400c6d110013b563688ed49da31b4c7684ecb85123b2a75ec28d1d7909b6026826c84e301341384417809e105a20dc04f0835105602784148827013c2094419809e1062137c04d04dd094601e82508abb1b442ae455b8da2156a1bbc6d306ed158636885608ab31b442ac455f8da2157a36dc6cf0db508fe2f1823e87c317841f040c580920312064c049019117fe2ef85fe8273012c09c413b809604ea09fc04b027d04f6025813c818f012406340c180920302061c049018502be01c80ae824300ec0904137809604da2fec5df0bf917ee2ef85fa849f00f41274257807a))) (q (q (ReplayFast.packedGroup 6 0x46660b380eb1029465e07280c489f303a405744e989f213a434d519585ea00b27b7c2351edd408e1eb9022a327124c2824f4b82b23d2a57fc2f106722bfc1ad4fbf8da63efa8c8c44908d92cd62948b350a45463e2f085df0d2a148c8c6c43508291b6e35286da8e8b07ac3a288411d61462e30786cca3133bcc74383d70d360be401651878bc20fca8c2c0e31ef5460e34586c4a07703bc81d514f83e207fc2ae4479884e0f4c23c914ea097050c82551818e0a18228bfc08922fd2fe60668bf8a2ff0334053516388f2458a8bec021018145ee21b8084a25f023489751798d8203f28bbc1f5018145d60ee912ea1bf083c86f5173893207f481551718f7201928b7c0e50185415621b81670a2e41528b6c11122d741bc1a24109860e0d12083c109020d448e222912287cb022402e8f4d0e4a029c1f28112a247059c8915039880a447c1f747dd8bee09b2299c53320721f728b4c3d708660fca8b3c43d0a7d459606c8467014d458e2108400a2c30a4c042515f8ade4576260855ea2b7038c880c493018d40ee0a1903b220115e62bc8172a2b30a2c1aa51578c62129a8aac089019a02da8a9d0770271454621b8412a29f1434200514d85223aea8a5c0f902754526260855aa0b7011c82d514784720bf28a2c0130032021289bc205226d411e7a69046a28711ac05351418086070c78c513f888244f607584b087b30f641f8513b8882123428b8412862b0c54129432182420c5c190869aa27303a41f8802507b202bc1618666812f052c8204095812a025c32251378a323ff289ac44102ba146429f513385b202d2861c289218544c63a58220a25f11ec05b512d83ae0b4c05a512b83ae406a835c03320d544a61038f948153022423380a8a24f194433851258d561b6a7fec15d1ff9448e01c80e70109448620f83d308020fac88fc79f0f6544762cf8558a237125c24d8644a233142c096511781d2025c057511581e20c1c088511380f2020425851118056103c136510f8056094a886c10110093ab603e8eaca21712fc29a86a70a0144260a180ef03b640f2811c43b09ea0fca5bac08d0169194e329868907321b62597c0991de52b460679022956718fc165493595660e8c1d48934959b2b345978b7506122b42883cacb029e2c8a882c303029a0442881c143220303bc09550f782163bca5dad0f71756109c5da50118612404256cc15302962b6287fc729022543f60708091018143ee06a90f981160292561c0df01a22b0a566d0f915aa0c0456650f986060c1c59950f7885e10ac5d150478e4a411a87ac31f21a12aae0228041155543ce04880c4a1b310dc86c50f18fc61e6c1b050ef937e270c1f489bca1db1c6405a50d18bc64342875c7950ef943a62478414a1cf1a542ef85e10a4e14942468414a1b702f42514bb19762436a872c5e321c70a441294f738c920fa47b950e1963a136459150df892640aa86ecacb0ba22b6279dc07100f603a479d50db9642173459147058f521c1286cc5df0bc2145c20b42e585a60b925d8c5d10ba62ec286bc43b07e14356149866ca1a703a425847e98d12110c3f450d1851e094a867c6a10bca0c32589cb13160e0c1c56550cd85260d52865c6890dad43260c1817f005941160ae90448a3f147c34d50c78e4a0442862c28b04d93b7e0ab8edea18708d41274dd785b2375a7c9c2f905520dba2ffc5ff1f2617ea860c0eb0799303e6078dbf056e382a85fc0e31f2942f60258049043942de0c58ef5216d42ee85a8374a1731ea439550b7831642d41bb4ef58d323bd285ac64305520aac40e50b39d66021430b86cca1630fa484b50af851e095a856c02704a519d6330860f0cd519ce33a862b0ce542ae3528f1ea153056409c45558d3215442aa8e7d06ed429e0ad813ca14b01e409b4ef58ac2117c77a50a38822148a850c5551e39427e2248482a13b035c17180a51e9a1dd284dc7e30ea1426655c87e6a12f179c23690958f821ff274dc3f7087e3a6a849c29104ad424621f83f6a11f048c19b508d85360d6a845c45d07e107ae1d781eaa113059c843c0eb04591abe260856f0d5d1e2e5a1825f100e1e2c19c5085820a2012841c9890aca2642840c617002e021283fc60f08310416081810520fb1af434d507b860e091283cc13b20ef0414081869aa0eb1004390c7b90e4141ce17c82a906e941c6088834120df1e4c395506d883e0f4c089905d07d541ae81c87028ccf19a43338644a09f0c7c0904d2b887e0fc2252c7b90e6d127e24f84a490f3011c0218d2a85cb1c143bd82e490eb21e41d188748ea7413c3a9506988861104041808106aa1aa436250678256003c13050658d4e1b1a831d05d02254186260856f20bf05ec2ad505d8f461cb282dc4250e0d41663188643058d415e35686dea0ab14fc353869aa0a7050c07781e50226413405b50519e5e1d42827c75d04c5407e070901ea09b1c9c38e4107820e1a6a825c0ef0225412611c82528eb7018402e8063048a1d6c3958717208f044400580a4a08b146c09d50438e260292820c0f1022540fe2468521082540f6408903b8e6240e63928112a06f0cc41188264a05f022481750359e9a1c6a819c111200e04b205cc089017140be05b902f0e3540c607a8173025a1ccc39d502f9e9a029a816c08b014a05cc39c870ea057024407080c2a053) (ReplayFast.packedGroup 6 0x27f650689fd1e3f1a9478f528585da1a8c411528382ce021421b8441093d4a0625f85350a49419e399876120cd49fe04480b4a4fb193c93dc6a50dad49e62e88e5ea4ef0bec1bb4f999eee12ec7cc52759ff647b47c65273830a3a5a740c4bb0b1a3a02938c4c121d949be1f1810d0a0549b676b81149e130e5c784526b81de41aa91fc44d0fc508c613a8230a2b707f48ad512d811a44b2850c0d121413fa6359923e90631a7c7f445f58d6217d22f4c69f10610c5632585e8847308e418a5189809e4622238c44d0ace11c2401c64b0bd2090c40151918c923c5a776c29d1dda29e21d0c441096108ee11d827086c70e841b14f1787d23c5a755c4491d553c5e25591909907112478b46ff9b0e072c64142dd8dfe0b72934d077026d29e61788a78a4cf05ec10b503381de40ca932ce9324c70a741ad52618afa288292fc571240949761eb83f0a4b7198c2505259930615ac4c4509f8956427a7f0c6631fc145262b79148867301140218338a4af089c0bd81baa4ab08d487152518bae1924928525387e2140a928c65d053a1f8a927c43d0a054936094898ea4970f8c28152499db2149a923c56f240949162be8ee08ea7141c818423184621d4c12452438c9e3a9a2cac5951461490632d85910dd548fe32d85950dd548ee32e923aa47b18c431c866ca477196c4d650518bb241445a151b18bae0fa48d84ce599ca20f291cc4590ab148de2ef8ffea463006c9185235820604fa919c6510cd948c60358120a45f10341f050d5851e467486a522d87261b6a915c22707993d3e83b813e8fff1ffc7a78b42a453110c25850a382f6428a847c33b211d489e3318670a44b05e41b94ce588923392851c411214644342955223851a09ba910c64b0c51487e40c8f46a43b0cec1e750eb85de0a6c121836121d60c4290dc3a921193e8e2cb8fa28c4b0ea4312908d0c3a11fa312c3a90b2e189441c86ea9f03164c7c09004a0af0e5c82b5219904a1f942a352178c9e1ab284dc5d90caa426a551c7950fed1ab635683970db104c65518130a42b3a640ca8e96a427194416452118306117c2b0520f8ca20b2a2fac6550be9483607180c2a41706147c6520582f64812904d09107ee10ec337520788b2167c2ae52058b3a3b5218cc3190d35480e2ac81a10ac104e60ab8138a4031bf43b851ff84be17d25a9cef916a518967498624a3fb10e42944e2b8bb2114471546258c4a208a8fdc7eb0a9147e621d83f69efb3df409651f782ce08b28fac5651d1547ce21e83f69d573aac8c84f438dde050c7a14e8b8af63a2a7cbc4b71f2d47c60b08120a3df407c0db451f809e3d7c28f810aa3db05e41de51eb82f23f428f4c63d0d35479e35482f31ec23e2a77bc2f51ded33ae8ca869a8d0312d467546258c4a1a041ad51e588b215727c5c2f31f15478e1f491909ff31aec7fc51e18d1a1b2a8efc1d719251d8e32182c884c309843b18734a3bb020c13651db81e204428ecc033006e1382675c5d919d52a3e014802b151d3cde79b85eaa3af13646ce45e78c96179a603d095180d46c626e87d30d093ffe263869a9c57195c3804c078ad23ffa602cc0708ca30122a6d1b10a99343680f81b899d71adc412424d85ea09322a6c5690a99339e05581bc849b0a8c1264c099c56119c6044ce58c9a1f8a62bcc5703ca33aa63dcced03ca3162629cc5319ce07946c14c5198b633bc0f28da29873314468a81d3187131460e781cb190130de61b8d7b19ca07946284c3798f634340e98c36992f31d470e81e51a0d30a664b8ca703ca30a25edcbed178607945ed51d583a630d28e9d0b51dea0dd28e8c4db1995473e4ae893704be24ba2a6c4b7089a15328e6c74f0fed472e21e83f2a393058c0904f119e22190c2ae51c7896e208a8e2d0b51dea0dda85dc18b217504e607c81389def1a6417b8ef70ac1470e8e090c90ab61574267845f00594706266845d0ab10936126823ea37f05e48dec2f31f1946ee7498362a373194415282c69e0f194422c8f06930319243258980a11b0bbc1bd908ca2eb0cec1e55141828a4502840c61521013f763698fdc9ea317647a85139888244e21f2c14b07c9415686c90548a67053c299432182c20c82838c14d20e13d863698f609ecf013c7b3502f819a40ba896c0d322e94286046912c8e8b165c3a241eb8b2e07aa3c5c6b90f1515462a890a0a36f10ec258454f8b26153a73dc4b71cf53e5e34f8f96a36b0bc48da4f4b80963d2a88ac14d222944be069912ea233052488c40a981a602a2808c2752021435632890d4a35b052c089507b84fe41ea7cfc5891f3d1c2e2ee870a84671774119511d892646b2879c44307e10c5614783148fbb0a343ee50ed88b2447279dc62d1e752ace3168ab2a09f0584827503f886a40fa05cc0cd01713f5e2cc8fd69023050c408477381a20b9c87687729f4b0384879462f88663e9216bc62f05ad3b662198ed89d9700f476551b585360e8c1ad4c7b8396073c63d519585ee46528d9c225044602128d8c7eb06c13c7e1c98f1ea35f0fc401280ae8f07208c3c18334a35b083c78a51ab8086052438351a98462091a104c0e5092608247bd51a78cc619bc8d2c6310945405e078814f202d468e31d8643094d40be235902ea0ff123428b907ea343124c78a519f838a2dd28cec62b0c760b1a8cdc01f07e1)) (q (ReplayFast.packedGroup 6 0x2eac0ad8ba105263aea98bc045265140465b09011262e03c43ba872502220bfc18490d1167540460b292d901d200e43ba8755029e050c5d28aeb08823b047a58b4b051e2cec0d48b81056a4042993cb61163a052c580803301b61c1c38e93271576467c1699329a5da2d2a993c033163a052c06d8b0100724b6408686950d2e178c2f08049012200b408590df1752072478c50258bc60abc15b9025167546ae8d5871ca63f4b9c87bc1a1174d1dd69768b4b0eea2bac0a1931f00660114398911d0e0643dc54880d716c14c9606f8b60a1ef00e45a5877515d6050c98f8033008a1cc488e8703021a1a5434b8b6101b6034458e8abb009202440c890f6a64717bc305511d95d6177c2f0841d223a4c543618bab084a2e8420a8417091a123c2838ba9157607944085315883a1a5c34785df0d122e9421190e7262944769918ba28eeb2d8488e8b970eea032c06b80db01a22a4458e8abb012207dc0604775969609dc992877505cd4c9688e8b9702b62d2c022803316c209dc1698abb041a04dc01080c10196038c0728b1d1746052c3819323885a2ed43618ba4a23b2d2c88e82d116c144765a5877516c209dc88e8ba301be0b9a88ecb4b16c209dc3ba86e51752447455d80d105cd4c860fa822ca63f09dc5b0531d808a09ec381531b883a4bbc2129319a5aa2e827b4c0ef1ed14c5e0d48b80a62b3d9c5d0531382ee3bca988c5df0bc60b641388b4aa61f1a844c9530d819e036c55752d180764b42984c68925da4c22982d30503860714550530b8c6a18b433880eb21014c2677186c6a60f180c7c2530595c2075c55353038076178c2f0809901f600b2980c795104d4b4e45592d2a5ff033c97d80b49fbf05347ef52fd851a1b1a97dc7190e8e088297cc227077d4bde11383d0a5eb17445d252f38102020c1aa52f18bc2435a977c42b08622e92976c5df0bc64312975c5df0bc2105c2cd8414a5d32a4454b84d914f543868708acaa59b4b345b54bb98ba22ee2971c1fb20312d3e9718b0e96172d3c2e88b0a95470c54551908ca5cf2a442348ba2a5cb2c3c15a8b16a5c717445b552e195022c3c15b8b0695bf0b4c5854aa595be2a940e58af4a5bf0a3413652dd80f601fc11652c782b24b1a96dc3e30a014b6631a862d0ce14b5e34486c8a5ab177c2f0851b082d461e2779186a5a718d4316866ca5a3068c0c78f5a8be71adc2f952c98bc6178496452cf871a0942966cacf09b22d82965c62d0d1206a40d586de9dc70a3477152c9a1923c928c3c43d230d4b1e0fb822c861b0bbc350829b04863d1c588830c965f040459752c58d121b1a961c303060e36f2960c2ed066946968d285d30ba239ba8d2cd9d0b9a36628c8c6330c7619b28abc0d51e7b052c1104a0f889a11445074ee788823cf2691cd6b1aea0adc5f54c898c564692457c82d0fcd22b629a86c49157185430b8084915318ac8ab48a5916a3c7c45248a7898e4ae2423c8b5115e193c4538ea7108e22a42bb806b00de14b429f88ab0b363e5c456484788ee01bc03484b1116a322442388af08ee348c29a8ee70b45348e2bb806b00de14b429f88ab0b3a22b47cb88a6991322bc23b8577003e0124025806f0a5a07042d5853511560fcc453856b095646441f48c890f7e348c0e587f30ba94afe21b8441093917ee30785faa29b00f48a652bd886e411428d802908254aee1458edca573012c027852a9eff3dfc05b5237809e131c368869b246e178477980770829230e46188c501094ade19882649fa703e47e9517b809e45ea8d8c56b2321428e34f856b23613ba6101910c9d03131c851468785061a1a15fc8391d2620ec3bf883d0ed62ae4325829b05de0dec3508243062a3bac15f830d25420c442f5842b050a2cf2243c4511d023ba424352b581823e547e75175838a321a53cc39f05e229e419a837922e93b9e3278ee6a56710d420b52b18d66165c375476f8d6e1dba675c6a90da218f422f8ceaa3d31b448f48560a55f1ac43754fb7a11a186674a8fe888eb12dc7db446f88ea186423752218bae0a6c910462988a218a2956c29104a14aae17c82a906ed33de15b8cf68edf195c3b752a9812600b27ffc6d11ffd33b60bc8f8a98b331640f18cec8e4f1c9c378805502213aae2eb8eaa9907175c3248c831d7d4a9e33085fe905b175c4164de98c9217a42b58de8a30b07bc8c249d9874e0eb44ec52a5874e24ba951c66309394a8616080d7057d20b6325882ca53f103424e4f17889249426f4d0951e2d31fe2bf8ff68c4f382463f82d31bd10ace31382b29d570fa4324856b1d554a7635a86ea9fe715ac25a8ff289c312dc1f4856909c14a6e328919d0ce12b065608db69fe714bc26e435b8cb611243f1879b107a3fcc1ad4eab89563aaa382c44d0ad212dc32483e90bae4a343b88f970fce1f9455c87bf0fc61f3c2f4847308da19542708281085e03640a78704980f0fa4603883088ff0bc423f8eea8a2312d429782f102521aec2885299881e17fa94bc4590ac117d602380450be94a560c783d0a52710342954b0d961a1c8a948c6a70d914a3e5058f9714010ace15984729f4312ac2248fa09fef1dc43f387bf089a0fa43248ff71f2d1c16382860aa51b1dc484c8830a51710dc20b528989f6069c2804f498ca23d228b0c44322c14a1e75683a0a0531304506c17b2051) (ReplayFast.packedGroup 6 0x2ddc1988a5316c11d6e31686890dae20d23a5c00f15ae04640078ad705ca04e45758329174e09142e585c7163a2e8c8ad92d08e2f003c56b82e502722bac1948ba70d2a18b434484fb0e2e2c74395c1a50dbe20d238bc00f15ae0b9409c8aeb06521c5c5d24329801e2b5c0cd83288e3f003c56b803b0bc6178496490c90653069c5808b1d05c60ca2172c00f15ae0b941dac15722950b9657583b505ca2c0238bc5c5174d0ed6122800f15ae00ec07d819d02ee082c7798abb172e01345a59311066621da172c2e5048a003c56b803b0d2a18fc34b862d0d1205b41da81a7034606940fe81ff174e2e041ba86df172e20d41ac81192512211c7ad442d80923f621dacb1d03824ca4194c145001e2b5c0d981b117022a4406a810921f63d343a4822085cb07040078ad70a8205ec5808f2501ea06cc0d381b117022c7454880d5021240b2171c00f15ae070c0e58b01033a2aea162c62d219509165d48245174e003c56b862d0d120b8c16286de85c718f412282e515222ea45d382e31602150c34a8559001e2b5c2f18835023e0ca412a8b3b0b662c740d28b81057a2642194c245001e2b5c5d382e517522acc162c1a505890b965d48245174e003c56b81a305890b8e0078ad7048a2e9c5d4818f058b16cc58e42459752003c56b81a70b7e2c720cec049260504be2ef85e12565042615c8b60801f003c38f82e316ed003e0848ba30e3e2ddc0a6800f15d603bc0ce8a91048a0444992812e848b1c7c5bb85e305fe0c1c1818b3b17020b1412a419d801e2bac077804302122e8c38f8b77029a00cc2f180d9025e044417f83071676439412a8b61176a0abc595412f81de010c5d1871f16ee053401985df0bc21c8c394872f0e1210745da84211742105c283812f06623b8c5a5400f82122e8c38f8b77029a00cc025819d076a1ca42168717157601043818f4d0eaa0b9459d8307222a044458080ed001e09141948a9122fe0af497390f717010ca62f185e100724aa2172c109174610b4019819d0e3e2ddc0a68717157601043818f4d076a1ca4025810d0d2e178c2f08689007a0b9417f8329022203b4078802d1602024c548931f22fd0b9638f8b6100822ddc0a680330bc60cbc12a8b4b055e0b9238bc109174610b41da8729033a012c38f8b77029a00cc2f18b610e2e2cec01e8b2f160203c408882ff06060cbc872825517022d2c5d582af058a4c745488f4d06811c5e1da872916c204245d1842d033a012c38f8b77029a00cc183911502222c04002800f165e1c0c01c875515220adc122442d8196034c06c80dd15762a4458e809122ed0ed60848ba3264a04245d1819d0e3e2ddc0a680330d121c240238ba1076a10dc21c86ca876b00cc0848ba3033a1c7c5bb814d0e12010455d80471742177c2f0841525aa12645d285b51751067620e842d08424c645d2410982122c04078871f16ee067417f82e3029a45b21bfc2b7068106760848b0101e21c7c5bb814d033a0444395879305c61c7c5bb814d06890d0604580d7014906760848b010e3e2ddc171814d021a00cc34a86970d1e177c2f185e10d120c1c1818b3b170200f412990e516ba095419782c516c2020c5d582af16962a4406b804521f21c4c383905b26362e848748f6482131c7c5bb8109163a06741818193170106760848b1d0e3e043434a86970bc61784344819d15220dfc59d832b06822e0455982bd10be216c0ca90c9174e140c4b489670ad225921bfc109163a067431f862d0bc60dfc12a819305950dfe38f8697021a1a241948341821240420cec10903222c72084c10901b62d82084c71f16ee0b8c0a685e3021208849958b97033a0bfc183830316762e041298255058a01ec1578a9122521c4c38b877b0ee90b8e1418b60833b1c7c5bb814d021208849958b9703821d2c38987a10eee0b8c38f810d0d2e1a241958b3b16ee05345b08341076a2a440ce8b81056a0dfa1dac033056e0294823885d001a1d6c38143418c7e18b4164819d058d0b8e2f18b610682095419782af1e762d2c17182d31f2a2aea1a0c71f021a2ddc0a680330d2e178c3448329076a0d048388791000a002c0778709033a2bac98d8a911756029415792ac876b0d9c2ef85e31d6a2d2c1988aeb020204dc03f92cf07691d2e38f8fdf16ed042638f8b77029a1d2c3a6878f0ef2042459d8b6105061dd417f83448eeb1c7c5bb8b610506053401985df0bc617848728255065e094c5d582af1696020c82d82e317420b4c20a848f157504263a5878f029a09fc084471f8eea3d3496c871f16c24bbc58e814b204a1d2c88e8bab0d864bd2812c0db204a08849958b97262a2a440cf9328a65707540e88ba904122aea994c5cb174d4c5e23b8400a23b2d8414292ef163a036c0a5931700661ccc383931b2239409607480e515222aec812808901494c9e164839aa62b036c8129129814a02248948abaa5df2d8438f92d90eea3d34086863d0d2a18b43448193032206545c08a91174e140c36f82b901ae02940448abb0412156441a501183262c7238fc7751e9a2c0438f8a9116c2035c81290f88e3f2c0407893170eea1c948088b1d0296044417f90d116761c7c993827d16c11c7e96c85df0bc2107402e92ef0d862eac98d842515d644745d08735082a1c7c23b848f22562aea977c0e900722e9497793150846)))) (q (q (ReplayFast.packedGroup 6 0x1944004442d80121944020901f188508ee693809b88664972028c2e70eee1ed430540098082310c04d80e500f60114681887904de17e42fb866e800f01440048007000a000c02983090e4e410a04dc879008a340c11d85f715e60104621809b0936123c337423b90f201146818af30082310c04d8af10476446a04dc0c5004a008c04d809d1d9a477420a441b83ba2dd2200c3a91341067635c905081bb192485840a381221a5434b80a301ba2b840d181910216100455080d115c504be5b680d1158d037605180dd032e02440d181af0d2a18f40d8855f161e034455384010232045c09790f521ca4b12097c62d0d121b7c592863f058e2c1c972908281bb028c01c809100b2017400780dd0322067c5658b2501de136c08987230f622c3c06880df154e2c84024896504121de458f8b2920560f4c286931681bb028c04886950d2e042c20080dd154e034458740dd8d2a1a5c08580dd0146016400783e30d12059c0d592cb0a06067406980d1025e110429f8507001e2bdc5b68acf01ea075c26d903c833b1a5431e81ab0abe003c1f186890a064b2c2008835158d04be34a863d0abe20d45d940dd812203745878b231596034406f80ef154e2c844b28b1f0a16067206ec0a30d2a1a5c0c892cb0216100406e812f158a142c216412f8a0e034c0688b6916d604bc2858b6481bb106c21680d301a22da42a180dc885b2abc55f857b1585106e34a83f90a4e03740688a9d01de067456244018072178c2f0842c833b017400784d90a65037634a800f07c61a2428092cd14bd028e0488059001e0f8c34a863f0c5a1a2406e80d70802106c2a1812f16ca2c3c5718b6b0a164a240ce81a7035a2b3c96682cb01de41b40518986833b003c0ce8b6c8a871a542a185268837037406b80d916d1100606e80d701b22da406e80d7019a032c20d8167155e012420092d300260312200c00f01ba035c0668aaf12ca2d941e98ae30836059c220805d0d2a11dc249852b16de14fc28684d1080244843d9846b0e4a2db482584eb159d106e06e80d701222c3a0cec46b09aa291206ec0dd15260244540819d083643640fe8a7701a62a542bdc12f0a8710d4873441b833a297454d8091150207ec3728a8c833b0374549804f14fa02445408059001e0f8c31e86950bbe1784344819d0076069c0c78a990abe29fc36b84fb0232436421b8ef31536105c043854303b61d4a0cec0dd1526177c2f0819d153615ec09785a5083515ee34a800f07c61a2406e8a93033a2a6c86c850125d229ec2bd8a7c8b4b126454a80d314ed15ee28380ef01222a0402c86970c5a1a2482587230e5e04b42bd8a7f032a064c54c86df106a05fc0c18e99246d15ee06581d714ee1264063419d94f603745498a7d01222a0402c805d0196003c34a86970bc615dc0ce85070a4a059c116857b09b62a640ca81ad14fe2a2474e81db156640cc12a8309150515ee53d80ef20961c8c397858b0259067653d80ef001e0f8c34b868f0bbe1a247b3843725d22a5c284853281bb29f4007869507f20f4c0ce8a7b01de16942bb850d0a562a142bd8a9114ee079424080dc9523024485f8a808af72a142868577001e0f4c34a86970d1229fc8f481db01ba15ec4aa4a858a1a003c1e981c10b0e03722d2ca851536024454085a514ee07f40659100833b29f40ce8a5d01962a44542ca9501be2a120cec19d152a024454081a70b8e2a620cec19d14bb29dc2d2c0d1150906760488a81001e0f4c1fc8a7d01961a5434b8689033a29fc07a8abb01ba11dc2d28a9b0a5647a40d3800f07c61a543448a99227e150c54b84fb09aa29722d2c04900761a540fe81a709624b2422085270b492aee0ce8a7f0382076c8808a9a95232594549850d0a162a6c54b84930741037602c805d01b9259624787b78bbe17848c640dd81ba04b2130c3d3080104ae130812a81bb1cd43db84008123036c06e86950d2e4c344b28b690092024401c8ef31522048c55d8b6d033e06c40854abb81b6259498680dd16d2032c04885b316de124c0624a9195c6437c2df8b6e94a7109438449679d3e440a42fd2ed10bd2056149881492cb036c06a8a8490ef054c0a28aec90bf011c0228b4c85c70b8c5d7485d884a035c194485b84e20a52423cb250b862c8a422c2931d9d0c8e19190e48f4309dc15c82d321391e4e0a190328f2318d431686c30cd91de60ba9312801f003c172c2e525e21dd631a862d0cdd1d6e0fb8f8e8e970f14363471f82b204040f681368653050c93542e58bc234aa171cbb70a162bba122d035014904265258a0102de252a007c00f15ae09145d28109034e174458e4109801e2b5c17180f902ae0424122872b00761a543448ba709f64b2417242e395d609145d28329174e003c56b81090e561c7c344869509f61b5c171472b8d2a012c02785268e2f03d409642458e2e2c7408482450a322bac19493288e2f0424122851915d60ca45d3800f15ae18f434a818f0abe14d436bc62d0d121caa172c62d0242415c41a41098212003c56b82e502722bac1948ba7174a1c5c792818f05c7171458e4109801e2b5c172813915d60ca401d86d725923c940cc8197031e2e045488b1d02120b8c55988448daf091486c8ba126122d2c0078ad705ca04e45758329174e18b42ef86890eb61d2c0248abb0dae24942f78bab0d86) (q (ReplayFast.packedGroup 6 0x2eac23987bd0f5e24642f5c035006e1a842f54bab8c9224625d4d0951d1d247649088e9006200d47848919123a2402588c31116220b02489c2d512250b3606b8277059a0d025d3c26f04e2020c01584148027004c969477980261de25d2c0131dcd2e8e00992c89157004c4554ba1802633aa5cbc01323652e06009917a96ef004c8e24b7580263eaa5b7c01325052dae0098fe096d3004c85b4b658026474a28fc0130a3d2d8e00991e696c3004c8e14b4d80263bda5a5c01321752cee0098f4a965f004c8ca4b2980264622590c0131f4d2c7600990b49603004c8644af7802642ca2aac0130aa92bce0098fbc95db004c77a455180261542575c0131fb92b8e009901295af004c7af4acf80263d82565c0131d052b160098f649587004c7ad4abf802639f2410c01310412af60098f1c9577004c77e44c38026130a557c0131de52076009881c9553004c7604aa180263b1254ec0131d7500b6009802c810b004c0424a9b80263aca53fca9b14fe386c2338e1894ff11ac53f4a9b98022ff42328bfa952f119c5f04a93952607c41de4a9582ce1b22549c1f107860f140c788fb077d1dbe12f876e95230ae415a8bc4950b1a54925800e8d27004c34982fb05f20a947f0476f8ede3bc47f44a8384de3f1c14686cc9047175c35082ed10451a4634a86910d163d3a53ec08307ed14462c285108b1b0eac7f144878b1a121a30dc64923c50ace30d82b294ef159463f4a458aca3fda1c6d187071910061d88400885b0a6c216430d86f60c32491c0e325c5247e2cd8e8089c31a7c270491d8c92301a45cc37b117104460a1811089bf039426f4261883e0982017c437005d001e15e80069227033c8cf490d899248ba481c0cd24fd23ee3548fc491db1aa47df43278d520c9a004c043001107be0f790be91cb1aa487148dd82c2058c36648d5870646e2466c6b31f452326358909a917b1aa475b48038d42200a45cc6a121d52216221907e902f4bc489c411181de044236ec58b0b0e24fa250c049009e221424f84a10b4e116492d462b830a205a250c049009e2214250862b24f6215a315c8850dba218474c8049009e128431588b9122d18ae74c801b0032063474c862b122d1b7643086dd0ace159447246dd90c2221474c8049009e128400d80191192063436e862b11e11b7600f806f07e622f4315c06b00d2006c91690570dba08b4090862b037122f645a890702de22f46af48c9910a2184024804f094222e4478890711461ad47c0888691731a9445c48bd87d2247a45cc38b0dbd22ce0e28c40915b0b4c64a4861897e218244fc9170aca241a449c4bf0a6a080a315c06900320e6405744a18c5618c42504885910a162c027927d11fa196c2fd89250d62221c0599005107a1f2475f88f0910b49f442b487b8d16149a437c04f0096131c2934861809e012c29a852690ab07440e68c428b8317046cd48438b96171c6cd45e98ee242642f44797820242947ca432b8d520caa386c5191f9113de35484f71dbd1be60ad92688cef0ae41a04645802645822f8c1c30259179e1e9841f07dd15b6147831f215a413a271c031019a1bda26fc48f01850e362778163087a14fc8bc832109920fca1b4c4bf15790ab62f88797090509ae00986c517ee0a4c7dd42038d4e13fa03bc2d505a637c203acc7518da0b4464240738d4e22b2038c0d101ae2f32033c2031f2100fe0a4812c807b138c33b84de8077004c0258aa88073034c23d80ba805f146c8228029082d005e8468243260100563508fea802700ec01f801311ba0054353910b121a1acc00b88b310aa224c0338a4505da227a00bc013007e005401d910b121a160c35980170ca221bc48e88850cba2374421802f074e1bac15f8074802b004c48e801311da240c00a844911f601cc437844d1226237401c803d007e1a7c1f4856b1246224c1218e8f17de371c3fe87d31fe624346d68e97057206846dc40158026005447688850cba237401c803d00e2192403b886f059e09ac5418379071a22cc37c889280ef004c476807107d2192400a88850cba237414c870d0f5e3a3c03ac923112501ce009803d11ba00e453e40718026247200ac5d71239004e78f88b91e3e235475088610c9621ec14c85d70c9e19740398071007600fc03a807724f6158c00988c30ada442c46688c9089a3bbc79540139e3e193c93d85632156235475088610c9621ec14c865d0d9e004c00a8a7707d23aac00788bd0cc619b433886010952179c84b87fd088e11343e98645119a3fcc15683691d2e2322541c3ad113d29fe2348e1694fb0e4416745fb8cc217ea53dc2ed10c929de34f88d494bb183c5b147058d3e1c12522ca4511d9019e01d803f00cd2916486891d1226175c3508f98930f0964572432980860ca24b2c60f0d8911fe35a847e90f30fa41218dc690d3433c74746ab81e214ca2b6c4c1007600fc355856c90cb175c7ae4753857236ca2b6c56d0a051c9e0ef81d719e11b9662e81db18611b5e34c85008bf334ec8008ce88b4b068474b457b9b1e475c652424581120334122927e893705ec40044338d3e3dca216c31506f6487a11dc3e91d1d002643c823b001234bc0228d0308663b2c67d842d17c6119c43282b71a1100260228d03086600247658cfb085a2f8c43c84350cd249746848d391a4e0adc2f288688867) (ReplayFast.packedGroup 6 0x38fe12b835107a1005e177837b002d303e10585a6975346c41f48ba886d3442c04d8368939f15f42c189ce97eb303c3a9c753056a0af460147538ea62fd270dc0b3090921a61bd88689c2f174c2e88e709be338ec66184d91c851fee00a87fb1d1d371e15e8db98bca25f2606c2b718192a465488c63056e2f224aac58b0b0615f44aa4db3a3fa1b126bec037006a00c45f74d5f9abe38fc2df8d7c9abf16ec2e98d829a731ad419a4ceb8c963e1a63fc58706b5301e2df85b71b0d21a61778aa3211a18043cd87990d9a2ae43bf833b10d1223e2fa888e97fb03c40778cdc929b162c2c38583129918de2be86368bdb17b42e885d31cad0bf6014802b05f9253e2c3857d0b16253a5fdcce1039631325e8c08300fe14fa5e6c65b0dd63fa444886b513d52f1641d8890976b17942159014976711342b3854a974318a437e924493270bd4128497d92fa3c7c4c94b778c9e2b22064c0c9018e008c03d8edc93b315c493e49c588ba2e82172c69b05ca13ea474c07906a9061e17d818706e1219632c91fe90473b7414592fc88db12dc22683e910624a3427287fd0b6a1f0423644e587d23dac418439395362efa14bc391036d06762b7857309ca12fc259868b16ee067441186c51faa28ec51f860f1dc2175c3248a410fce1bf432a8393247e0e747ab82971fc9208e2b9868b096612fc272856f16ee067441189d30d8a3b84300860f13721f9c4eb8f2f1686266a411c4d10ae612fc474882310c923a635a8e910d6623a2432c5730d1612cc272819d09ca12fc259868b0ae615bc362860116ee183c53789f114e63b843f38f2f168626d2411c5730d1612cc25f84e50ade1a645bb819d0bae1a844118a3514761b147708f990c021f9c37e82ef15720e4c4ff8315073a3fec4bf48238ade15cc34584b30d3212fc27288230d42175c5bb89ef13da1b147708f990c021f9c37e8f6315720e4c4ed8315073a3fc44b748238d42175c5bb882305da1f143a8886515721f949228a69122e276436486c514ae0d4c30089c51155067650d86c51faa18043078a4d1392279452782ed0d4206744d44bab85de21925bbc5830afa29a24ecc65b1026427c53883f90bf527167b883151321269692784fe92c70ad41808962863b0c741274921856e43ea48fc43f07b524768ae855f01fe048248dc28f059d24660779104922300c406b870892030dd4839869705f62daa30fc91f1d2d187630f861d2431236e4ec899d0746268246ac18516ed234e314857d1f6522be314857d24011e7638c8808825717a47da8f96801b00cc0a580db0ded002e13b90670e3a02d4005800d02551b860b184ef22cd1b5628c81f9027111f607a85090be102ee23e80ba8d0b0edc10c4661874e400a323c6b50a6a2efc25f80730676180419b81231ea1188e35a86290dfa15f42b284b70a8e187c31186eb250a20e2314c661107e15f4323862924761b82314c83f0726198432386850daa15f431489a3115e17ec1fc84770f3a26a435984bb0ace3ddc73087e5091a1f5c72c85cd0a1d22be572860f0bf615f42a083b3125e3dbc4cf8fd7135a26d4796840f0816169c1f888d313511e2621a848f0a091b563238661134d1a1636a86478c5219842be883f1122197437586b50d6627cc30788db0c8e27b479689e68c8f2b9422889db13c63dbc4f488d523ea27c4457896e8c5319842be883f11221a1432e829d0dd619e435a86b313e627b45648f2d0c8e18a44f346858cc220fc2be86850dc31bac35a899e8d0b196c30e86d515ca096430786610f121b843ce899f09760bc419a868506761a7436348d98d521b1a469c5671b091b56330857d107e22444db4661a4fa0e4e33088d90daa2b2433088d3072615f441f88910ae628b246cd0ab0cc1234e78f86618726198446c88d311d3183c4f488db80e627b2469c6610ac615f441f85410d6612ec375861f11a5236633085630afa20fc2a086b50dd6490430f865d0f3a12ec469cf2b0fca1f5c2ba86a7116f17ec30783f90d8a14b4287479d935a3cb44d846618afa20fc33086b5155a1baa330c57d107e22444f94393872613442a08574872742ac268857d107e22443ce88b70cc215042ba83790daa1ab41c98ac9134a2c244e2466189a215f441f88910a8219844fe48c7872615d2330c6610aea1b54307866c916f150426888b691831ad44f948b7871615d2448c655255d222625790da812b0254057486d845608a4455431386160e441c7838507260de4018803511622244436829b06260b043b487af0bd6246a189c64b12350c2e46c88c711d2236c48090ab0c9e1a943678037001e22dc46084bf177e0c2c34d83130f02234c4448ab90c9217aa460c8b7119600c401b803311821ab40da81b3035a22245e886a30ba216fc73d430b86f200dc0078035006612fc5df869b06760c4c175830b1111240646d857111d349f446d48d991a600d445b88db24fa193c46c88311d4e230246cc8b70fee3c347bb8571119521ae14783548b2f165c0948eff10d5223607e91c88edf0eb43b7486b8b2e3ac2239c473122224842b8922d11b111ce239886b0aca2402435c4730ac62484892892110d60e5c446486b90d61a8448c486b86f2248401a803310d60c44177838b13f921ae3c08ab91232248401b8e8f073221aa239c8e9123a22340188037089a))) (q (q (ReplayFast.packedGroup 6 0x19ec04681c50cc21dca2bfcf1f11de290c15f85870afe0e8c4f2457f8c96005c44886bd149e48f42fd85171fc50ac65018a011376282c32d824307d23aac6d682b117dd153629a91f3070a0e441c78f1f06f2231c41a8b710a9a2dc441a8a63148e27345288a050bae260412182ef0cb6112414d835b1ba23e8c1ce85a902da086a2a6c52d200215344e489d31f2e27522a6c29b05de33e45268a6f115e15342bf839d02da086c4ad4cf98d460bbc14d85070bae090c43c8d6b1ba2292c28c84b70afe33e423f8130a0034a3c5044ffb8b4a3a627fbcab91d1d3fb61ce83a707520f3c113892e9fd70afc4484fe59d2e15d27f1c4c7240539962dd8d9898a331447328d350396324a76fc1df18a904d60258135041a2b0a765c6950d2e1a248f48574863304d418c4cd988423b7a61accd91869374e1e9841f08090c6618c91468bf30ee42fc4cff942a28444fa8bfb82de234a393c7b108091b9639386e517f6073c67f4caf9d960e5419745a58b4a15d2639c74922ad17c607a85f098a72e8c41a46938d2e1a4a61ccc3918a5234e2b288d28e4f05b439348898cc6222205dc0d3017511f60a9847c8be305142f844e38082138a421c5b1108509d613a9036924710ec1f9490d84ea46a218ec28f06391e5e10087968caf0f14491445788ae243228fc0270a3d0ab632b82ac96531b4c5944bd9995e0adc5ec4c259ba60adc6124c479a3a35640ed8e60986b31cc61a81d9188d3f8669282611a5133de67b8bde9ccb073c0e98c409c4f174c72d423d847a208a5d3c3db174d086e10a851904352e9e8b4852a8bef17dc5d34c1f8b0e49824d5c5870afa26aa60dcc1b1ce630842338e6894cf160c5334c05980a11a42358e269837399460d8465183d3996234846b1cc93dae0bc81850b4d330606780d517912f9e15a82b917cd32f61b583b8995b330465e830119592cf60198b3c9c130c9412b49399272249c4988aa3128d34f669e8fe30392073c66f4d3d9a7a33bc0ed8da29b8f03947ca4d099c3e371c600445ba03e116c057485b84aa216a671c1690a7d2f1e6848ce297872f0c5e34d099ed647546844dc79c1236c46e38e189f8b0c6c148904895bf1a2434b869515892a969828aa4954f2b7c5534bc381b62f0a7d4c8f10ace245a7ccc9830ace2642753cf99143538461418f1896ab0a447d448b381c647da309cfc51d4e22cc5aa40778c26021203ac07700ea3f847084fe39aca070c69a4f538aca28ea005c1470015024e04980ae8aa7154c2ba4f099ea61582192c3251d91264e7c981871e110c964c983249fc30b646ed410b8d2e1a540854fdf854620727eecb2f1d913f6650d856b145d3f2e037806b0a7d002e198800a9f8b3a9c66f4fbf82ba3ca27dec30b1e313eee0a18147197901de03b80749f6b008c1294fb3898247049294fab8c623f2a7d3c43708313e8e14d90f09f33159c51d47638c621d8a7c3c02d09860f825afcb5f14493b5e79e8ed7012d2f5e019803700622f5a13cc27304de09e25e9c033006a00c45e94ef5839a333a542c68915092abe6928d370bca33e22fccef50bf102de04680b68217042c5574a8f8bc22a3a619c043186533fe0e98c2e882f127c22b841698c3010c67f45f98bf2318462281e319ad09fe0e181cd039e356a098c1450262088208ac27f060e04526a6c2830606045205cc4e30e3202e267fc047008a33fa619c045008230ca66ccf871a9a078c66c4f8783ba075c6824e178b7e385a7c0c42707dd3dce8a280ae9deb318477a81d1039a30ba6aec3332075313e6ae8a531aad2fa61a583d08d97140c4d2919b01090d36354834d0d952f1e5e38c4f019a2fa27b5c1cb039e31da671cc4f19c607946bb4bc781aa033c5e349eb93d61baa7b2c28302293d861e88167045602127a7c04d1e9d3d7e15b897c9ebb0d340424bc381a2035c5e1424585aa09127adc62f08260f7e1ef85029e9f2cbc016823506593d2e0e981cb19392f8e0e58be2816f4bec05b4f3b829649b48ab4a53808e294a795c08d20a53ca6080813a9e3b148409f4e0382b2038c9904115829a45ac08a4de59022401c8254ddf89a245a26eac47b225e1c8413044f38d520c6c34d427b89e60fda13cc27904f60a1413b8de484f709e46ea827b1c0509e613c82870506377a786d05d0bcd101e2859119094a101a784cfcf00593bfe25a85978d66165a469c4b711a53bf612f8d389def0bbc1bd921d10053bd666e8d3b03963122630cc6103ba071c0ec8c3098c317e40e281c31875002e169800a8e4f1b9439381c30392310a372cc610e4e1b92630cc4519ae079469f4a91952231c45e382bd18c12a5680c8a9504593bce93e81ad21553bc62b38f289ddf1a7c8e34ba582ca03ac32243198d520c62161c049174908de1618237049d3b9e346869909f53b7e23d912d0e42100a766c04f08722112762c0e9236d3b0611c869b097e247a75dc50b01de14ca75bc1670a7d3ad626084590ade1562393c1c50e4d20661218f47103220c2759cd890ba23972753c12316aa070c0e58c4a85fb3d9c17e84169d3f3a548da498b8afa160c4c549eb8d6a1ac435989ea9d2317442e98dca9d070f8c695800f151d153e358854e9d0303ac1e74b5788ee161c2d48b569cfb0e8c311457f8afe05bc8fd8fec9cf7013414680849c87095c84983510d99) (ReplayFast.packedGroup 6 0x2da04ac0e90129082e36982a50ca21a4c480820b1f811fce73a85d11b451fc62e185cb1b3d1ef67bb86fd0c511eee51d8a350f763ddc50d47bb8dfa3d5c31447798b86172c6bf47739c8217446c04763999e38941838dc48dc731740f18cf08cf303941d045a58ca23c022bfc5c91cc115362df8e64894f20ec3bf883d1572090c747926f0621128669a91df1ac90e66212842b1cc50d6e7a98a2e86331114220866e858b3bd464e42b18cc6129a10dc0db01aa300a09ac441232504c622284410ce5005e29b80170d2a04c409a92b9043616742cd85710941086e0988017058a005c34a8135257215dc024804b0a6a14b40d681a1154a086c4258851109e3e5c429421b8a6a005c09a813107162294329869525723c7c29b85390b4201a418c4135802e04c409a8571174504d60988017058a04c409a801707163c7c29a852d0b4a3c7c2ef83790a5a0e6433c82b0826b06d40d081ad0366005c31a862d0a7204d479f84b8826b1a5434b868f0d12086c09a8ac4826304c429b80170c7a14e41ad87631fc614642cd854d09432e8c03484b10941153631a86950d2e1a3c3168689036606b40d081b50cda185c25c8aa510922b1225cc2c30ce10d6e098857f0a9a28ea18cc06d118623441ad88be82630e1400b87910c6a18f431681310ec619c400b85370c7a3f8c2cd83bf1d0212c2098c0170a6a18d431685390aea04c433683190b5212e41df8835114a215c1d48b9c8633005c31686350cda1a5429c92b90dc612e44a741318a6a005c3168575261218d428381c1044e0c6428c80a3106a19b45a88b2515de1b0c098833116f10c661138537002e18d434a862d25721de4336867106321b0c86987b7079e04d429547638b3a3f8a371c535002e1b8c41a8bbc8dc7005c29a81a11d950ac61588a288cfb0ea47f546798afa19e41d488af19fd19e649e8f97128d16964fb89f90afa169214fc8e1010900f601e8886821f389c6c54017821e276400b857f021e276414f454f9d2a224214fc10f098e0a7c00b853506f225247fd854f11da271c50d8a25071225fc5d48a3e8a9f27fc5128a1b0a8e269c25584490b1602cc7cf84850f8a19f493244e58c6218e4338410f802e043c272838b0afd1396272810e8a9b15f42968a1b1f2e28fa087c29f002e14d4087857f0732193c5648379056325044fb8a2d0caa153a087c017053e043c15883998c9e2b244a289f91472162c1d4889110723a4c1cb8399138242344bd42b1802e0a7c08785390afa14b42a682b10b4a05bc1d488d28b4b27d47cb89fa8563193c49f8849056115368fa86fd126a18a2087ca3b021e151e4a482a1875227fa14fc29f0da6151c263859d03163c0c4538aed0541151e14f8547071615322bfc535145d153629a8017145d151e14f84e58716005c4f18a3b1436269c1d688ae89732d244554483911218c45a4435b8cb647d422886fd0c520e8c4b6922113c10ac63318b49115619b214fc0170a6a0de414f864f072e0e6493e86a524be2b242b181a1035a0c641588a1d145227dc4df8977145a284451582ef053633ac3268e2a85630ac44fc897b1472285451b8a210536195475543198a72198c2d08b490cda19c430b88ab0586012c10b42b18afa12dc50785470fce1bf43e48629073a1b8c10d80b1056204ac75f8a22856327d44ba9221142d0a7e00b853505620a7c51742b18a6e1b44263859d240a05ec4539203036a27141cd8763195e2b9440d852b06320a8683e923c853f28ec7ab810f915e286a084ce950cc100f67b183a724c63ccc42088911182198200bc03d0ce60a7c29685351e3e0e3c1c883850ce6180430786bd0d860f3c1ce8f210212298c4e68989140a260400b410986f2043c0848ffb05620a844c188af13210a861508aa3115e29ba084c35b130604244c2435b85360a843268c7f13962a8c52c42a1949a27243258016821f2804505810f1bd23fec501429f835a089c250886c821337a44be403d89520e141c8838f1e3e14d429b83790a5a00f41d08f2d0b4a3fec8f983130212260c4c4897d05422642084cf1f106a04244828a63120e27345028a6114ca0afc54d857d1fda2242084cf1f021e0a6c15882ef053e087c1138f410baa1fc477c8e93211a0d841d481090ee22562158c9c913a62754150c57d1f2d0a7e14d8f1f05de1a8c14f8a4d14de29cc326844d096e232214fc6a305de0a6c78f82430c960a7c1f48879103211b427287fb1b1e424c06d891514e219ec14181510b7e39ac15f8661260d0a7e78f88ef149623c452782bf0afa2a6c7a28890821f28242be9000807b12a41c28391071e3c7c29a852d00f6032c25780eb01ca03a412b91f31afa0ac44c188711312261492c897312d625f41f4865b0892161c6f491b1261e3aac3de87bb0f7e0a7c15087af0f9e1f0c3f98831007a137424185d50502052c08784b9084a20a2158c54d070a0e441c78f1f0a6a0de41588a63148e27345288a050bae260412182ef0cb611242c3829b0e020d6c413839d0d820f3a158c53523e635f41c2838f1e3e0ac414d857f1392272c4ea865b1d5515fe29a91f31e3e0de42bf8a4d14b2161c79c835f8cb6193414d908d06b63ccc33c835e8aff14b4121857f07d2359c63285bf0ad6090c41887f71d0a0a6c1bc881905de0fa43fd82830d4621e427281a11a86)) (q (ReplayFast.packedGroup 6 0xa4c2fe4daf80e6183c25f910b0a6a49226d6c6a51fde005c3644d879b0e07c40c48f9315c5361e294804f1b0d367659a8a9d0d992a9e5538b0e9b372fdc29346fb8c661bea6ccc663191219c2609cc131c1e0adc6e14d9790023a5c6c9c4e51b1348a491e4d878a4a35bc34c8aea9b0312fc2934d7f9c9236fc71d8bf51b7131a61688c6898fb379c70282d318f935f685e899306e610348d14d79805a2b5c9494ae38a52013c5714d6f8d161492456c8ad1bfd17f609983548017316c6b88cef1af2002c6ba407780ee17f24b4c5390a6e0212308c57d12d101de308807698d30b546344d67a2d2149a127c291049d35966eb8c7091d301ec4744cf982b241e2160c2430c960b02253c6a1094d2da667c8aa2963b062c58e4a2187662da250fc049009e0ac22cac4bb096e289a2c8c96d075a257a2c7c5950b22163c50f45958b2a28826a1d0cd0d8934ce2ec8659247d33fe4d383ad13c52d2e0c58aed169533e61ce8ef699d720ac72a4cd78cca102c7cd4caf8d52151c3644c9d82b641e25a9c83b10722d4c23a4b69831642f45b440dd8d3e0372156c3ff05592c2610a849304311aee35d82f1104904261d38109161121c63308e9510e1323e15482f9047d31fe7128c7f1a3d2bce34c8af28173010405c4c7f866237ca005c0d100150b6616a82d91bb919ae31886390cd5319634586c69807300c7024c5995763e1a53cc7851d2629e21efd28b10560f7a172d06517a1071617281c51b152c165118d3b03ce335a578cb0503862bc2621d2bb07a11e8604487a0985b1a2434a92db001d2bce5798376981f047408f83548abf0aac04f45558aaa157a516ca2d181d19de33b8bef03b2310a516ce171459303e70b8d9f0b76365a606c2911c11300e5608db71ebe302a388c2b10c1e3d9a1edc43b07b519de0ee8bee88730ae43888676882f105c21c91a6882f198c25191a70c1e105a4c0c98112652ffe075901897e31a9c94442e5838a0b925f7cc871ab6075c68f43fd89fa10ec1fe4be39aca34d40ec8c469797397c69981d91ac52ede483856b11e110fe21f8e7a976b035c0688bca973b05240a78c98904f209c62c4ac5958a071c8ba4ac59ab6074462641c5838a09fc67081d519b92af635f869a95633f141674a2d8b9a16dc6cd4a2383b607846744a1d939a14bc4e841c5838e070c68f40b7838a02da507c6d108b23f7c2d2498192520dec49d491b9e9630b248ac2a5241d23765f68be3179d23266438d1f0396362a428c3d910a110e621c849e918f2fdc7ea83530241230e42983d087eb0fdc1fa8083221d22fe8e88e4a856b0ad46dd8c0d1c0d025604a85b285cb34fc0ec8cf0812b170445f81bb012a0f440b081bd01d20b942d184ad15ed230625684af1d9d22fe2d982e5181e0f3404a48799ade364a438c3a7105d214e32882cf0596246c151825290a3026c158484f8982080a425d24d12dd0ad615a8bff057a36ba15ac2b9056a2fc2424c3bf0799209e0e681d1187d024e074809285cb025459082e48ef310ec21a83e0899f29443bc89ae85cb0b9404a8827037606f42e080e9099e12c488984430d9a15b41a5891d20b2445a3bcca5f13d21dbc53244cf88b2157c26788490ef20f42424c66308b219444104827812a05ec2d985c10b5612b42578a9b07a11b7e1d486de8fe72994527883114e51de625684af15960584767834702410b9617280950b821de48ae911703791de61e6817b077d156e2ad893b0dbf0ec44d1455b87524a92172c09505ca13042ac855b015e3ad47d581971d8a13f2172c3cd0b820b942d5817b037a3b1410542e5a4e20efa04ac0950d1218b436f87790d121a5434b868f05ca0d6c59287f18ba22eda3bccba301291db62eb82ef239a3a3a2ffc5ff0ed902be05787788ee725dc4be83e912e91b6e77291b0812b1b6c04a45c98abe156c22c85aa8b8317248d245b38b661702105c6a71f5902561058b750129151e1a78f5c8417082c3b9820b0a8e17023bcc7790fe216e42de8e6e8ef336746d185b51b31151e10591a5012a151c81086a90ef216ac0bd81bd037603a408d87bb91561b123bcc4ad095e2b2c08d8085069b185c1a6420b812a2dd43bc40af841602ba3bcc7790a8e025481086af1fb1155e14290148a8f02542a38abd1e0e062c2d585c1012a151c7838abd031616ac2d945478a8e155c2e0c7f30b6e16fc6ce4557812a170422c86390aae151c8d28651037a434c221866c85030a045da45c1812a17040bd81bd037602b42af868b17ee1b1486a86151d9d19be2c38583143d17062e08547012a1eec2d5866e8f77194422c86631ee220847ca83bb0f7617446478ab11cb92066151802c8fe339cc2e78e748f770eec6ce8d890802250429789428b8302542a385c11eea1164337c6dd0fe5170626085ab0cc63dc433745478b820eec2a385cb0b86361a337c65104060474840866c8b93171c2e585c31b2d170604a817b037a02b40dd85b30b3e3f64260915d023a18e432886a7115613ec762866e8b6716c43f840af815e17046cf44918da23c4a105c5ad0b6616bc6cb40af8b8a172473840959d4e1eec3698819234a1fcc2d385a30922082c25684af1ed62b2c0de8095015e18cc334802119da0dd48d788dd1dce048240cc57712aa18dc0bc81bd03760ed410b901f0ca21a4c7c640b7819e) (ReplayFast.packedGroup 6 0xa02097c6d31201045634f846c82171a2c13540a38846101a04fc4231d7502466b78db280271c9c37b400f813e042c009862d24f606bc0c78f251f5204bc08a81af001e047c559810b16ba027c316927b171e2a6459f82bd10e5003e04f8013035e063c792810b00d2003c96c806f096211dc316927b0096028c02780490122227c3d28b0315de2b1c38e912a835f042c96c862d013e01a4007811524f6013c0258a8501222edc3d98791171e2bbc56d872512322de2097c00f0026045404f862d24f6042c024804b00de068c0c88a851e4a3adc44f8507171e2c0c5778ac715b6075c3c982ff06122d7459f4115801e005c04f810b00de0454009409f8026042c0d386970c5a1a2404f86d9025e3b245ae8acd112d04be3c8800f8216004c00783e30d2a18b43449289025e49ec395804f0096239c5db82e2825f042c34486c9009e2eb402580a300da004c007863f0d2e18b42f181ad032a069c0d586d906ea0b2c128832d025e089c1e281af17162d6c5998ad515d209f426c8328835f01b42f182510096028c02489810ab630d459b8afd151a09f421c412f8d2e042c03685e304a201ac75c410b835e004c097810b02ce18b434486d926161b1a0d7c01325b203ac31a862d02ca19143364135939a27241f489d4825f004c0858167002e04bc220853f013e0694542412f8eea042c00b8013088a027c08ac1a5150a3ada085cf5900264b643448ba50d91027e0d6801281230e8423b800f1f96141c5db8261175d00f67f283a0802718d4316866d0122004c31686890db2027c36183d10216045429a803d1d4e04bc08f90e4825f043431f86970c5a0c9c163812e807b00f404f412f8c7a18fc7928ba30c5605b445288d7111622e44314115813e4b6404881630c2e0b0c009862d0d121b6436183d10216003c7ec8b2516da2de40978ac70b7e05441418041177a436489a8baf15de107c0e58fbc807b2c9401e8b6c8217003c31f86970c5a178c275819b06ea06c416592ad064e40845998b5b15120adc3b940918c5a18d433680130c5a1a2436c809f0d2e1b0c1e88ec921ca2b344e340138c6a18b4336810b0646004c316927b012218fc0d782c9022a3e642e592e0822b004c0cc8f248217027c00b8013150a3f2c316927b18a602460098b6d013e005c59286350c5a19b401ec00f0bbe17849458baf083e011c04880370d862de40a88ec305063c6477181c116a23f241988aee802706cc08586890d8e027c96c801708820de431a863d0d2e1a3c3168dd10656185c09a8f1f070a0c74268853d0ade12e400987110c6e0452009cf1f0bbe15dc2d184af002600f445241358d12042c363809f25b2005c31f862d1ba206d41648697065606843008441001e0a7c921838b0a7e0b3409a90ef02ba2c4c2df8af10d0a24ac49c429f8d12042c363809f25b2005c30b8dd1088218d431e86970d1e18b418e84d10a7a15bc25c829f0e22163c08a429f8b4612bc14f431d836a0684220863d0d2a0b3409a92030ae904565bd8b41022a2b72166c68f0a7e3f2c0ae8ade82171e4404fd2d70216027c0cd810b013e2ec40d890f50366058400780370d121b1414992ed101e2d3c18e8b0b165a011416685430c8a230407c80e50f6e21dc5528bad1e32194a166c045001e00dc0258049009e21dc5528bad1e322bd45408be70599194e5538f848a8719140728ac2863b003c01b8b8b15f62c5c5448b3316b62d1c21482b7008a0b3204fc10b013e18b418e8bb1013e30b431e85e30bc215d42a98b01143e0f06037806909610c760d08fee813f027c085c8470b961fc204fc62d0d12027c36c809f0ca62b64616800f0bc606d418e90dd101e2d3c0858b2315ea2ce49708b07085203c4433827d20d5042e04f8bb10d121b1414987e907163c7c2b883c1021612bc01d85430d0a25541db8935173d042e8c7810a8783027c5d887e90ca6178c18e8397036a3c7c8c983c117621a243628b4f101e0a4c3f48ad90d1e12bc246803b175a2b7c552804d001e00dc5968aab1e310f064748670813f2ec404f83c1036e03a431f834b21a20d441a9862d058e1fa47b943c1813e0d2c86892ed17622b6461681b507821fa45858045169e2cb4407800f006e1a5434b86890aea47a49759193175a3e145958aa705a21744609409f985a027c0db8575176203a434b86890d2a47a45d886c50fd20a4c9149193007628345528948901f024458780d71501042e31b8bb8813f1a243628bb10fd237441498b4f21ba06d456c8c2d0c7a1a5431f86970aea47a4975919310be2eb404f8bc3101e150c0858dc311ce2c8c58f850b15c1203e007803700964bb44078ac3165a23fc076870305fe431a6e1c7e90d2e1a2434a91e925d62eb48c98ad902162a940268b2d1f79242e290813c901f0e1c40748ff8c7e18b4868932691cf003c47388ff07d2242a5d6cbad001d2c5e58b8153171521de43b8dc29ba3178c872839525592b6656c91069673003c1f190e096372ce458d4dc3964605245704b2d84fa09dc59646718c6a18b433692290ce136fe1da832a9b77139492d4db98cc6124c3384db79a56435c33944c3898613fa5b5c023003200841538b6a9acf10d48694bad883e10a45d64d65a396359a4c9c2cf1f6a0302292c5291ade14940278db304d506264c98189005931a66348d648bfb))))) (q (q (q (ReplayFast.packedGroup 6 0x198c2584559a4fa06848554491a4fa2382036c089108d01ae353806b00d2013c026804b00da34c46808d290bde34dc36186cb03324a521f0c6490fa10f061e0801c87773c7c42b401d803a013c02484910c360eec327922707c21562248cf1f009e01241ddcdbb11f90e7e78f88a2803b0eec00e839f11c2193c0278049009642ac93d8571035a068410a8b56803b0eec1cf8f1f11463c7c4438491009e007412f92a712491246027804d009212421cfc61b1e3e221c45183ab073e133230dc87f075a2272266c8b5099a215a1ddc61b07763c7c443804f0bf624941ce8587112220f479786730c022d0c45143bb91c20124025924321561fa493e81a1035a15c433986010776085c2bb88628c370e7430d861f0ab3013c2fd88f9112220e477c88fd248649f42ac88f28cbf0a64699461f8092013c6dd461b809e01242bb849f07c30f8447e458991e2245c3b889068ab315c4471877111ed1336024804b044e0ecc0bc8214892331ac6f6847b1bdd0f862be85830b1623dc47a925f10990e962d48efb0b4d0a9e22c8559032a4a5a151c6b910c90a8662b81d3039e30f2103d01f03f6081c0db417f8d461a02059c9ff138e0bbc150861b129202cc0b68183054611642578a1b0182269c1d2882f0f323ccc3e78841054e28bc351817f07c645a47f982b10b3628d2153c9ff074a15bc74c8a350cba4ac2151c0b30546286a059c61b054e27fc50d8949144a16244d3829d0cbe02cc6418a3e854f186c4e390210ca227fc33189a707763d5433a417f93fe408450d861b1292271c17788e102da05fc151845909220a9c4d384cd07c20e944178457081e3ccc51a8aad10824ac2151c61b129227fc4e382ef0546289230dc2a10c3616742cf8a35144a286c30f8a2f1f4228fa30fc379204205ec2cf856f22ba190c90780ad1b11186e0bd914902f6286c81088e1001e28947ec8a2f0b0e196c15084a91eae278c35a86eb107a1efc30d8a3e801f1944368800f0ced0a8e0b689a71f3e0e943e28e93105d0a8681089ff0da20a8432889c70922003c33182ef05463d5447089a7090a25241dd858b0cea05b443886b30d6228d430f8a408ceb25242c5865d13fe2384177845920423a5c4108a350ade1acc9588a2f10e220ec35184b50a5e1f5c41288cd1632284c5cc448588b205ec2cf881c854327fc7aa89ff14360a845128a150b0e269c242859d076e396a242ca25146a3fa441e8f17147d0a864a4858b054240845128a150ca2286c2248675134e290405986b1090928562558a1a94273ab48fb484f812a063c4274a0f8d4e13ac08e8d4325211f4625b844d0fa127766c88c8d0396349a4e2c1e103b6343a388c711250126f631a8bbe88db1a8c25b86b505da11b24cec6011ea113ce353853b134a13f48c1881517ed0c6e18d84f309d2247a46bc0f911ae04ea4c0cf0d0225259e00b8eac92730c7c8614935808a3e2248cc30322d62462495d0752035246e25285f09203139c2a648ff802e14fa476c15b22b1239e00b8bd0908f033442348d78a2a0c82463c4431cf522e6246862e914b00ac871488d85262a72445c5c71a5d21de17d817d1f1921ce2b78b2089c31dc43f287cf251a0c24270486791222992431c8d711a223142f488ba90bf074416a92fe908f078c19989672265207e40f85d31af633c41988d72903f34bc71683311bf120660158412888b111451646138aea20d430945df8bbe20123a5c86d0e9520068b48ba70a6e14a23f7c5df027d18761de87ee88db18742364397898e2714400438b9e3e277478f90ab24fa0e5c1c592430ae226f44fa8a111cfa2852407c3bd06e51fc65098f1f14911fa61c590aa8f6f06f40dd90fd1fa6184a3c8c6a7097e1532251c01707950a9e1538818888b111433592be84ff198c25141dd8cb63bfa0e2c1c503ba09fa2aac6510aa91dd655d929f00591dce72f8e4f09b2333a3b6c28124e90d7e1bd835e8e570e1c47d47278c6a1b22388cb670c551be656b85e08db33a7c44846b7a00a0a64744469ba3220dd234bc12913c50ab635b82ac8d2b0ec470d42e985060ba41a1469381ca3dea007c00f16d51a3e0078cf88d13003c64e4677801e283a338c00f157913ce00784f28923003c24845a5801e1692333c00f22a5194e00790788c7f003c760463d801e223231ac00f0df118b60078ffe8c57003c934451f801e147a2f1c00f1e0d13a600784e88bc3003c4764107801e041a190c00f0641177e0079076820b003c08245b1801e42122c7c00f0ccd1616007907c8ab7003c40f40fd801e03f2289c00f0a2515560078ec68a9b003c34d4543801e1b4c3538bbf0df24a02262ca2f1d16289225cc3d3080911b65a98eb088730094015845d1039101e1c088fa870710c48d541899f2606221b1c27704fa369a126cf4f04990cae48d8c2885970b2c63d81d3039e30fa165cc911b3d09fe0e282cb160a09fc66e42c5858a329a0eec1d5160907260e481dd03c207540f48c4483bb07245628d3f03ba31720e4c32b03923b7c69d41c98392074c624432b958a362a194c68d0d910c9e1d7899c8647003c35f86f8863b05b433b42e38aaa3c42166c6a10ed903fe07f88c6822b159408a42cb8392288a164c2f106c50af62d8854c812314dc048429f8b0a1312140c6510d2509ae1c18914836b0b3c68441af806a) (q (ReplayFast.packedGroup 6 0x9cc03f807b04f62c5421d8b590bba176c73c8137027a3f4c57c802101da040c569823100662dcc2ea8aa9172a2d1421880450182003455a841b811a1bb213dc43b16b2015c2ee85db02b22cec38f80eb04e62be420d900b1f863f4c01080ed02062b4c019823116e617545548b95168a10c402280c1156a0344046882884632b4c01085d90bae09ec5ca8291118e2cc45a2830704620b4c0608ab484f72b4c010850715f210ec53a85db0bb210c4234880910161ec43928405202e2e145c6827b0a3d106e38f8af904e605645ac85dd0bb207dc0fa8b7d156a034416a841b0e3a1d843da8263168a0a2c21f8b7308d22e5236ac5cf171113a621483da849317742eb8307049112062e28b1488d317642eb8287086218221edc5db0bae13641f7438d8b9e2c5218bc4410a7d055628d8b85008e015c0a7842522e1054e06d8b5882a3174c5c3414f8bb61764283851b170a1094202414584ee2d6208bc15d0bb6175c1f78f8108562e1c5ca80a781d61542030c5bd1725015e02b8b15028a2b9c0a58ad301f205445b98153171201840a08a750bb617642eb83b511ae411428384d109de2e1481c8b7e80af015c38f8ae70286063c569405780b201842ed8af900ae2dcc0aa814d028e2e245698ae70daa3f4c1da8b93038207d4283851b156a2e1402fc4811255015e57c80a715a6050c573814f171203c402b80550bba176c08b8a8701ce017c40486ed011a2ad40fa88d080bf1b0c5ca806100be17642eb8608822f2be40538ad3029e2e243618b9501e2015c02a806100be17742ed85d90bae022c377880b0c11029e02c805700aa050453a85dd0bb6069c0d18b8d150e022c053811715ce052407a8b890dda1c3c8a1838d16fd045e0d18a871fa603e43ad81c103ea089c5be8ab510d62d6459882b70489029e02c805f062e045c1ed87570e26029a1edc5dd0bae0bfc18f88d4814f29d40d381a3171a2a1c04580a7228611a45bf8b8709d20f6c19048e383462a1a470c18f15f123561248b3091a303040108804919b2fbc462c8c503be076c61d48c59892079466e48c18d4a1c9a45dc6a7137922d630780729157183c83245e18bc20ee2453cf9d1db23602451c4d7209506260c38188913f186c8c844558ca22b22229c45308aa1bb244ec6f321fd0456324811490db21b42dd8a44912f0e248dc4887843a086407180c4910712bc2a34881903a020433a487f8a4e026c8858873823e283a437c9a31e3e2682251c4a3002e14dc361801f218219ca332c6652531137634f8f3709b9152e824823905222f448f045498a92152c226885690db29142db83e090cb444c8434863a466110c893446f82f20a94097412187d22ae43df88311d4611ba07ec0fd024121860ac908690af284478f8a46909f05ec1cb484d870e133228bc5fb0c1e1aa44b286c70a2e2f44756834f1701211e5308f1f1451211637d88152321086e10d8d7701ae2fb241fc37b0211006607e91f0801f0064007448580321212417c019109d13ce00c84f28e9700643a54821803221ca1cbc019072d1dd600c87748df3006437c476d80321db21c9c019072510e600c8438831300640c4481d803232ba40ac0191749130e00c84c280ef006403b47e1803225a23e8c0191af11f1600c8b1c8f7700645a5474380323162365c01915e50b8e00c82e28d030064460467580321eea2a3c0190a8d025600c80948c8b00647ee461f80323d8230dc01910d9184e00c88d4825f006409745d580322052085c01902150a0600c82808b1300643224555803221122a8c0191155144e00c8b96899b00645ba449180322dba244c01916c911b600c8b6287e300645b043c180322d321ddc01923310e7e00c8b2e843f0064891420b80322bda042c01915d901be00c855080d70064575406980322b5a027c019159d013600c8abe8097006455d402d803200b2024c0190109007e00c8a9a803b078c670401b839e315200cc019003a19d400d801d09223c7c48b401b80361acc25d801f09223c7c4788ee10dfa20fc3308886803f007c2488f1f0999007e00f839f0921007e00c84911e3e243c2488f1f0c3e249400c801d0382169c0258129009a340c12f8883075e224441c8ef90096006400e81c10b4e04a40268d0304be3ddc440401d8c3e124478f89250782116400d8583143e167c42b801d0ade13048af8185116a0ea4448883f0e86007c296839f02da12440f581290b9601aa00fc56f003e01bc1f8820a803b187c2488f1f124a195448384b50a5e165c1cf401b89223c7c48780198036006434089170c3e21842be8925113e15d4027804b0a5201347368d351bfa17bc73b86c31c5e0cc4451401b914e006600c8681043e218400d852d0c2615dc00e84a9113e17543f085888037124400c868110c2241c11388570aee21bc7ea8917113e225c23688a28033218400e861b00d201bc2588489009200642d0801b0b3606342aa8491070a1b4c3408553159648c435482f30a263f52024c6130d960eec43080488c270074034806f0b3612c2024c4911e3e012402586128d97012402582150b4216741ce868111fa245c31488610dfa227c74589068d033c7c24843bb87761246470924311c2124444e88c50d020eb443f46818ae222ec45788d08cef0de408446758b0615f4484461f809e17ea30dc06900de) (ReplayFast.packedGroup 6 0x3405a83ec81772e1c05ac46708ca2a1c0d88b8c801b058c2ee85d700c6109c20f8b87170a2d640068b1500c203ac3af914d0eaa2cc412382b711c500e60e181cb039e2be455a820917250036442800c802700dc0008ae70f5a1e9c3cf87650e321d240098b1500721074031805d0852109c215841f17122e1c5ca8b8516b202d4569806501ca03a455a8a870396240c8aa82d308ee17dc5a240b580022b9c02185dd0bb603bc79e86ed0382072c04384df156901960008ae70bba17640b185551cf62dcc95b8b44807300dc3d1803917120004573804300ae019400981531629019603280a996b20a0c1428b730d862e5201cc013162a1e8c396800115ce00e456980ef09b246b204bc50b1ba500e601b87a700262c5401c8af900262c540cd805f8b8a2e3201cc72f00022b9c02185dd0bb617c407a847d0a161bb45c98b85010e02340458ab5150e126407080c480271e9c01b803900be2e2426c801315a5017e3d6876500c21eac38987a30f4e00dc0008ae70086015c2ee85db00be2e1c04b80cb01c6039c0328b59156a2a1c0a2828304fa02a40448b4516e62cc415786ed127203bc569409780be2e1c0b387ad0eca01843d387b1006e000457385db0bb2025c5c2847908062e4c23b847b0022402455a40978f460004573804300ae2e04139806501be2d6202fc1670f5a1d94030803909a21e9c3d887a900022b9c2ec85d701d611040248eb704e6141c3048dd3172a2e1440a8e7b00bd01860008ae70bb210a4213842b083e2e245c38b95170a059c07588c7102a017e8a68b4516e609d459840398f461cb40008ae70072412c56940398f4e00dc009c00115ce010c2ee85db0346063c5438af9011603d4376401180022b9c02185dd0bb607cc0fe8af9156a03d420d4001802600e45c9801115a603e40008b85208a2e242d68041834e2e32000c01300222b4c7e981f5156a0ed428381c100722e4c38f8af900022dfc2ed841f00be0334471401180261c7c57c815900022dfc01b85dd0bb603c403081c103ea2ad4020808d0dda1bbc3d3871b09d22e2408b84d100223adc18b8437170e44bc5c2401180022dfc2ed803700261c7c57c80f100c207d455a80410bba023437687a709d22e2400887b90bb2141c28d8dd317090186009871f15f203c40008b7f00ae1764805850700c21ecc6e98b850a362e2426c906309d10186009871f15f203c40008b7f006e17742ed879f09d22e2428d8117170a136c0238b8d0dde022c0d58a868073004c0ac800116fe17640fc890b1fa6402c3868b8515a6141c5c484230972447c1ed401380022dfc01b85dd0bb62c5400981c100c22b4c01c8b93041e081455a8af90082033c04680f10dda1d1c79e406180262c540008b7f0bb20ed42838039172614641078211040a14845c48ab516fa2be45c2842909721e9438e891316b100e62df8b1480272c547e98ad300022dfc2ec8013171210a42dc84d907b62e4c3d387a30f621cb404b91ad15f203b47828f1d0a0e12e45c240138e1a0032000c001170e004c01c8b150b9e16f45c4870d172500e601c8af900263f4c5698b5914ea402c7e18029004e0084081814f172a018405d8b730c8a1d6487187290169053e009900b0a0e05647e98ad300662d640008b8701be176c2ec85d7050a10bc0aa8607171220242da87b1172610144858b8481770084013802915a629d40308b730c8a0a0c12490e3166102d688a8b3080c3132c3384039802600045c3871f221a1b5458a401380262e240008b8700722e4c0fc838c807300045c380130b6a2e22009c03900262be201cc1c100022e1c5ac85db226e04047748fbf04022e4c8228b7d0a0e2ad45c282d522c61c8401c401380262c540008b87016a023403040b580262c540008b87016a018655a820f00c102d60008b8716b2015c2de885f172608445be4013838200045c38b590bba176c2ec871f03ee07e40fa8af916fa2e4c55a8cd905aa01040468b850176411438d80ed01f21bbc0198ad280032d6453a843b00022e240098b1516761c7c1398af902ae07040fb81f516fa2ad416a80d1011a02d438e87a50eae1d841318b4505160a241468b7316622e54124814f076a2b4a009c001171229d40098157900a177c01484ed1245004e5ac80db00022e240ae843b0382004c1da8f290a7e2b4c57c84d11dad004e0008b890a3200362df8b92800310ec5ac805704f62c54006815700023f4c569831b02b62dcc118828301b6011c21180130e12141c394852f027e03b48d640138bb61764211801286373f4c0248e7901d206da0abc03300622b4c5438157006b03a4024400180022e542188b59050a09ec58a85d50461000613d8b1516b229d42348001168a147c5c280350baa0a0c13e8b731662056c11a88e50c7e194a01aca75006600d46958ad3166200ac18d90e28bab011c0e080db00ae176c2ec87090dee1d343d884050a0e0ed479e8ad28a3f0f5c879400184ee0002234c27b0a3e2c52131c5dd0bb2098a006cb5904f62c5403d807f04e600342348b95118e2d14000851f884608c65c283d7207e08c2131c26305a20b4c5be820d156911a60e0827301b6015c2188001168a0a2c5b984690f6a44c2000c1c101b6015c0008ab5041e08c62dc8b92800301142ee85d905a6098c3ae87610dee1c7400080b4801b))) (q (q (ReplayFast.packedGroup 6 0xf45c4805f007e00e458a800d171a135c0008a87032202ec57c4001807a2e240098ad3001a2e3426b8011007e00e458a80eb00c2017c0008ae701de010402180570bba176c2ec88a3113a1c8c04380890f622ad426f80b701850036008800d16fe10ec01f8039162a03ac2588477007a2e2402f800115ce004c56980ef0082010c2ee85db0bb206ac5438063170a10243d986ef0116065457c4063802212340328b9280c3070401fc5db0bba0004573801315a603bc0208043007a2e2402f803f0e621bbc0068b7f00221764030847701462e141eb848d091e2e4c55a8065011a2a1c57c9169033e0ff2030c5db0bba0004573801315a603bc02080430dde00345bf801108763b1454380890a0a2ad201ec01100c200f433c8ab480c3004401e8ab5012e2e140308a8700022b9c0098ad301de010402185dd0bb6176423b84931726143420487b30f721bbc39b808b10222be40e08dc6807b025c5c28061150e0004573801315a603bc0208011001a2dfc02185dd0bb6176406680890dea1bbc3b287b3015211dc01e8409014e100c01c8129172a018c58a826502ce03ac21f8b448153176c2ee800115ce004c56980ef0082010c0308a8701121bbc39886ed012e2e1402b80ab016a20441fd80a909c502d60088039227e2c52055c5db0bba0004573801315a603bc020804300c22a1c04486ef0f66033404b8b85002200345bf803d014e00e45ca8b150c2e0eea04bc061150e0004573801315a603bc0208011001a2dfc02185dd0bb60f5c89d8b9300ca45442838097156a02240f28f42812f00345bf83d700c22a1c008913b1726019407291b680cb0004573801315a603bc0208011008611dc2478ab5019a02240f2803c80c30004573801315a603bc0068b7f002210ec02b80e900c213447628477235e02ac08980650e462e543d88097014f176c2ec84250805025e04d8b8480cb00440068b7f09f20abc074801315a600045738a75102e2cc403287590e5204441838b7302d21622032c01315a617742eb890d20f62d145508b72802700345bf80110876004c27783f6802700440068b7f00022b9c5c4805f00ca2a1c04b8b8d20462e142118013034e1ee458a87370be2033a032c06500be00345bf800115ce45a40d18197170a2c5457c84231236004a04bc5c5012e2c52032c00d16fe13d45c6848100ca2a1c04bc8e100be0104008800115ce010c2ee85db01ea022c3778731007e07040ed81d71726468455a4065801a2dfc27a8b8d0b8a068c58a405f8a0e00440068b7f000201945734041802200345bf803300622b4c54381a3162a01045c4806109ea017a032c5090a162e4c45c8b8480c300345bf91f900210106074843b02c613bc53e8048802300440a88b14802300345bf8061171210f45c3800115ce010c02b85dd0bb6059c04b8af901ea0044543803101b2022c37786ed0e46010455a80e3009209cc032870315a610848208ddf170901060008ae701ea075c02040658bb617740008ae7012e2be407a8011150e00c4021808b0dde1d7c5c380d9001a2dfc0308b89087a015c03d82730e0601942178b94802300440d18ad2802306ac5c6800115ce025c57c80f5170e010c02b85dd0bb600cc05a84d1022622743918087011a2ad405380e70022030205dc00115ce010c02b85dd01ea00cc2ed889d011a2ad408987230f62021c2ec8de5221207045c9920d22e602de23b8409170902d60068b7f00c247cc5c440a78b5e2e4a04bc195170e171c5c640618b9a2e1a020c0d3001a2dfc0008ae70086015c2ee85db0dde00f4398847708f604b45c285070c5d00f62ee85db1efd004e2ed85d90a161012006c5db0bae004c0068b89085213a41f68ad3017600345c485d70bb6004c21483ef09aa2e342748ad300022b9c2ec819b15f203d40d38b150072010401e8b84808344642528096807b00f4009800d171213a456985db0bae10a41f784d5171a069c58a803900022b9c0cd8af901ea00dc02180570bba1e246b38ab5150e330404686ef0dda2d6438d87030e1e0d0416f8902807b004c0068b8909d22b4c2ed85d708520fbc26a8b8d034e2c5401c800115ce066c57c80f50bb211dc0518b850f12123455a8b930a122b42006c0130bb6175c0068ad300822e1c22080a7162a059c075806107de134426d853f171a42ac0ca803c80c301045c38441014e2c540b380eb009209cc0068ad30856107c0308b95170a1d7c40a914d0eaa2dcc1248b30814f01045c380a70073000401c8ae6814f00dc0008ae70086015c2eb80a716e62d6436180db172a10ac2ab40a7801a2b4c009800115ce176c2eb80a7171a136c1f785e7207637942158b850662141c5ca8ebd1689029e05a8a8701aa01045c3800115ce003456980ef006e029c20f8b850f122ad41f28c72816b01045c38441006e015c0cf90d315f211dc0a980a7083e2e143c480b71569029e0008ae70086015c7088b588083003456980130bb6175c2138f8107da136c2338b8d150e06ac2e98b14801b00dc0068b950856010458a800115ce010c02b85d90bae2d6414280db230101062eb85db002600345ca842b07da068c543846b008100360b18013006e176c2eb800d07da0fbc05a8b8716b21b0c5b980df014e2c5206fc28300022b9c06d856b22822e34067c19b15f102d62eb85db0026) (ReplayFast.packedGroup 6 0x15dc78f8033142e014678f927d16ee490c2b88a3d145628dc2ec86b108ea1f943b8403386f60a6c17783fd038215dc78f86a10c96090c01986b1061620fc02887f70ece1df418a82c11e8e4a8400a83110c061814035814d0eee0c3438389350746010c57f40518d6220fc32a82430c961a842eb837b05360bbc3fa87950e021d3c2fa91b506c20f5407b8545011e05cc39d873f0f1e1bc43bd870b04b601443b487af0efe0c5400a83110c06053402c8eda80a30b040358f4680670ff478f803316ee2862019c2430d42175c1bd829b05de00cc32e826707461ba402887810ea2005418880f3029a0c343b487af062a20c4143811320de0d0a186c2430c963d1c950868680a3090c3258ab90ed6014418a42678486192c1bd829b154642343cd8ab90ed601467478f4725420f9c14280508067192c2eb837b053600cc846879b15721dac1a787e28067192c2eb837b05360bbc0e083a3074e0ffc3ca870106c2113c226844b080a03c40b9873b0f1e00cc21688030506099a019c2ef06f60a6c3ca8361038203c40b9873b0f1e090c019830d050e099e0a683428067070407881730e761d8439e8033050a099c201870b00a61bca202c2430c961a841888b110f02118c7fb4403838203c40b98f830e7d0ffe121864b0d421d9c3be8f4725420054188814d0d0d0ff678f829d1e3e1b3c32787e91de649f485585590ae2169c2d480171b7223042fc43fb8486192c350829b06f60bbc3cd879915721dac3bf8e8f1e8e4a8400a831108560a0c59e412b8d4a04aa1aec16f0b260d743f5854887df30146048e2887cb0f942bd8d8d09ae32821f6c1a5035a13fa1f2c57b09aa136c65143e181c6461478443db811a080a1ddc443063b03ac024417782ee339a0efcc6918f9045e0378116803b0c74466801d1899076e0ed81df18810d1663c8e2f03ca342a02dc78d0689016602c805b06850e363618a2c85b3066416c43839cea1734739437d8bb23392166c5d707d21134324829b096e08ec12182cd0fee4a34373870086db1a7c436434f9d1e118c160434d817e1f421a4c2850062035c1c18902868f364c2b0434193c23c7c4f84331907a1f2484f42dd82860b72081c01302060bcc37d837523da3b42195ce730ba6368a18dc69714690c2636980e5018d0c1e1a4834700910b660cd809482c70f3414e406f85b231bc1688c7680d7035c173401380260d3c08d88fa8027058c1a68012809f160c2be8a308027058c17986a90da6004c027806b0c5a153426486d303021b142c78551095e1182009d0ab02c60bcc3548307069601bc843900f012a067c48a8309063e06142ba819d0a02004c6db430982c60254179834b201e066c196406f860e01bc855816305e61eec18491b9065a1a0431b831b012a33b408f88bd0c6618ec41a8bf512fa20549048d8486130c1c18f83090aa24644676430981d603a40bc81b6860f01bc855816311f60c1c0758103012a0c243dd831b823e15d2184c19b1fcd0c1e0b185510d9901be17986a90da60c1c02484ad00dd0c1e17986a90da612bc037c5a300de15320b1c2f3060e058c7648e9d0d8646441de8ed082c70c1c0b183091f16063c08183bc861311041b6830882c7058c2208ed11f260aac37c8fb0860f1104179817906120c1c0748225036d0c260b1811f08da14fa183c5471d910b7e0b1809485bb010c0198f6885ab1544339429d853a490c4a4429d92920a744a38ea1124e24f44a0823b04862ea43fe8115127e1f4c4a28e7f0ae23a644a1429da42e24c214bc4b510260ffc29787c685232294695428d8bca18320f0c8c503ce07a40f08c2e84f707a40f38c4084eb312c0f28cde84c739840f28c8484a34b0c6da83091c41091e65c8cb305a630aa122c915054a091413191bd06ea091c44b826504a1091e152826306ea24540d1824703563c3a123c275048e07dc6c382a504c60dd48de854b237109d613182a506ea245412280e70d1a2a52132c16510d5094612880da84c7064448a4247848e2452128c291043d091648a82a5048a06441ba42499a6a37f41988e2e848f064480642458d1a245415281910e960dca11ec4eb052d07460e88e4484630614244420982f206f20e8ccd5060638ba0e1c0ef0385072e6148f4b184e073c19541c39f9a0df20c6c18d0fe1065e37f8d1a831b290c4f289a90ede293a0bacc650ac1055e1d186d882ab10d430a867282a703ac844810a82a342448fc8672829f0e441e540c7818e198c2ad4145828a03445fc414598e2035c5e4412d86960e3c1e883cb152604b41df82f3113e0dd2096c38f06964bda08bcdf31c260b4c64341118222396c2db8e56822317342dd8e5e820f162c758410387022fa207cc2f1053a196412f8b430ffe1e2c40381d705b903863df91b081bf0e141e540db8d1a1b1a06cc6a9110103561c4846e81a71a3411e40cf8ad20f82061c07d09e502ee1a58852816f00ac33240b5859e35fa055c2cf180502a62d08d7c814f1f846ce40a3896e2d4a04bc17502fa0efa046c53b0a7a0122043c1b70aa606fa032c9c9140204244d440638d1a1b5a030c0611a2a35540ec8e3680c327146a881e719b5017e55789fa80af43f40db4041820e063201fc6c10bbd00f60e882448073005c008401380560942008c4411d6d003621d80e9235d0006008801315a6)) (q (ReplayFast.packedGroup 6 0x3fe30a86170a2503b602f81230a0e1b34362887b1ade3a1c2d080ed0ce6055489e40ed8382170421a8da51aea0a1407680cb096103b66c780370862052402181af1efa1f7c6b580ed209e0f9200cc05f0292048c02181c1044e17042e880190d9a1b146d2887b086210d4743801f1b1e0394074803718b62fac6ba808906920a141c582d31a463dbc6b840198382017c1138fd50b8216cc2d085d10292010c2838d75003232946f288110a620f9439a8ec517d6244413e82771ad649546b84019844e2c9c2d08fd500be048c0e080ff0a4e00641e782130bee002a00cc6bf0031017e0f682270b6607b4113805f04220f341c286f11d6507b602f813303f2081447481ed0b42083e1ea82d483db07b42d9420583da16cc02f86cd0422083c30785f1150601d20fcc1ed00be07e410285b283f311b402f81ed11b63acc10885b283db017c09981f903da07dc1ac8429844a0b521acc0eb03e61a342a886cd108a0ddc46d8e5d0b6e39820f9c6c9102a1b1202fcd3100be1744677405f9a62017c4498c9b03e645a435584291a4907ce28381c11b3621ec29485271a521b140f981fd102a247c66f8c411a5a3754692405f844e057c37c818f044a069466f85251a2607fc68e83590cea1544346887b1d0e1b341b8856d00bd1be65df80731b02089476646ab8a0e04344498d3122d2349426c85b71a6a07cc3558cde81e303c458691da812b167404a42a18542277231ac6d10c6a1674344424d895a220a0c6c023004e0932019c03303190c6e019831a80cb00cc03240878066021a059c033016504d601981348def00cc43344c58066131236fc0330dbd1bd60198cfe8de700cc50e46f180662c6a376c0331095133e01984ce8dd300cc3f946e780663e6236cc03320410d6e019835a8daf00cc75346d580662d7a367c0331fb11aee019923a8d5b00cc41a46a58066420a34bc03320391a1e0198f408d0300cc556467d80662dc233cc0331b5119c60198f628ccb00cc44a465f806628fa327c0331141191601988ee8c7f00cc4824633806625fa317c0331435183601988de8c1300cc4f946078066278a302c03313b5180e01989ee8bfb00cc4f645f9806626ca2fac033136d17c601989a68bd700cc4cd45e78066255a2eec0331361176e0198a028bab00cc52a45c5806625422dfc033139516f6019892e8b7300cc49b45af8066281a2d6c0331375165601988b08b1f00cc4ac4589806628222bdc03314d115d60198a708ae700cc4a94571806626ba2b4c0331481156e019899e8ab300cc4f34557806624ea2a9c03312b9152e01989fe8a8b00cc52d451f8066289228cc033135914160198a6c89f300cc51a44f38066295a1cdc033073513b601989b889d300cc49944e38066274226fc03313a5135e019896a89ab00cc4eb44bd8066271a25cc0331485129601989a8892700cc4a544818066292a23ec03313c911ee01989c888f300cc500446f8066293a234c03311d5119e019898288cb00cc4b044618066264222fc033131d114e0198984889f00cc494444b806625ca21fc033132910f60198a6e886f00cc4ad442f806626d2216c03314b110860198a4c883f00cc4ea441d806629aa20dc033141510260198a72880b00cc4f444038066298a1ffc03314bd0ff601989cc87f700cc4c443eb806628121f3c03314a10f5647492f309610e2e06b8a9e85c70b8c1c58e4d09ae33121c5c4d909aa3332171c8bf1cb9013602692ab05c60ddc22e845f06c30bec016435d83fe40621a7c0e5058619d21a1c1c9038a070402bcfd300ad0c9e0d1920e85bf057c16f431d806628ea186c80d1b420712128c25119590c2e01991ce855b180415642cd806625ba159c033145d045629b8539045a007c2a88c6480a315d4019c051022a00cc78f9243242e26fa08ac1150c9e1ab44ec8f1f0066270208ad21700660e2c78f89c3096e49143f287cf0fce3cbc3df857d0ace1a7c1f4811523b20acc3828b77111d0a4e326865e850f0ec4193426791b60edc12ecc0724f2362a12dc15d0ca508ce25a869f0d7505ce5df80730526303a095c3cb06a20d4c2fd860f079a19cc0aa831c81ef0efc1e5408f87f62a8a02cc17b22bd00ce4ec80511e3e00cc14e8059119e232c51b858b0fd22ddc4fc867d1471016678f8033053a164c02887e924fa42ac2b1857306f20d744fb823313f5014678f8ea112fa27644bd927d0ae604aa019d24300a201641ab803305fe3c7c7798559011e1a12028c0f71e3e01444ec8a3080a3016407b82ef0d66160c93e85710716211c25a852f2146014207bd24300b20bbc0b980f702573a8478f897512ee15f409541739e3e285c2be805081ef1a842eb8059053642ac1bc85591de60d5c01982ff1e3e1a140478595071611fc16689de811f42ac32786a51e3e005c6d685fd0d89016602c81730afa023c07b42339e3e090c94689f481ef3a8478f823280673a8478f803301ee08ce3f4897081ef00cc07b81739e3e1fa44ec89f881ef15dc02c808f8486023c3f48f1f248627da047cf1f251a1fa44fa406b8cba0a64121864b0bae0bb435a83ad0dd6188c41e883b10822ae491f87e30f0a29ec2f583151d1e0f5419c84bd08560fac3d3845304ba08ca02ccf1f0fd227ea019c5771d423c7c019897d12ea49f4921857112ee04ac4bd403385de) (ReplayFast.packedGroup 6 0x77e36186728363195c1e281670362077c0ff81f9a10e19ca0efc49101c303ac07041b18cc6022432b83c500f6239c1ae866d035a0f7c454414f829e0f140b38155045a0edc4228cec82ab1b0c0758672829f0f1447483c502ce0de40a786d910d600a20a7c3c502ce08b40f892c706ba1b0c1bc8657073a0cec3dd860722b217c45729191247a15a41ba86590d72097c1758699066a1e1c3c28f2f10760a8c1fc852b056218dc37541238882014435680d1227d02ae36c83b711b6343c65f8e310156379426d81ab1c6900e601c80eb226a146c28a871f1c064b1c2b082b106e6236c36c81df135638da08bc6a901b21b1c220854681d301140218de711da343a018c0d7057200c40fc40e181c6366206fc0e1089e045c06f839d0b721ad42de865d0532053c375883d01d2048c16d414f877e15dc118868681d3038422780df01d216f414c865d077e2ae40a782bb086e175c249823b247e15cc410858e829f10dc08b80010ed62ae4070844f01d216f414c865d0c963a3c16087e308c6124a070c0e1029e14d406f839d0b7203a42b986230b1e14e40988117077e0a942f1826b21a63d2416a414f8ca22b242a980df0bce124c1ce8583112220e477c883d0f923ddc409858f0b8a178c1df41179eda037a074c4e901be0e3c354874b17d1037e07080e9029e13a408b86c301bd053e1a58154822f053c2f3858301d216e417685bd051a038435a865d0dd620ec3c281310ce606c429e80df06760d4400f8d39058612bc12c85ab022d06c66718eb7079d053e25180e081d3038425185bd01d20cec2ab85b905e20e8c35a85e70b06198441d87851a72048e12c8ae5061503a62ab85b9074603841e58379002e179c2c1814f089e46d47998841079e04c44488eb71156154a070c28d04ee16e4366834b09d20bb419d81b10aa61ac413e85730c46163c0bf85e7086e03a40918f91066e3a5c3c3849301c21712074c2770d8a03a443d84350ce505fe2c1817f178909f627491830d6201cc2f38583112220ec0cc858f097629ec21b41998ade080c2e48199105d09de30a80e98b7206c42a9865501d21b3430082770bce09f4448883d1e5e0c2c2f94285831e0b6213ec5830bcd09de366860117ee06c42a98fd51ea213a409182ed0f1616f2074c1b10aa60cec1a584e905da03a43008f310b7903a607485e7003e06c42a98673095e160c24985c511221f2c40940e9886e0d2c274801f00e615cc33980e9095e124c2e282771752155c135844e84ef0d2c274843710d2113c1c8834b09d210dc434844f015a214a0d8c60f0d8a1a9c2dc8573086e1ad413b8557074606c425a85e71fea171432d85870dd620f43df91b1092509de30785b90d8a1a9c2b982770bce12d414281b084ef09dc227860f1fea171432d828d0b0e09f2146c5b9050b0eb42de427d9faa13a430786c5086e090c2dc82ed0d6a1a9c2b986cd06761a740d886eb107a20ec55c877f1d1e134c18742778c1e1b1435385730d1a3fc41ce81b1096e482c2c741b18c1e1b1421b85d71faa13a42dc82ed0d6a1b3419d869d130e1e0a031c6a709f6153403181b303622ac2117c7b3045e1bba0ebc29b03ad098e1318d1c84eb038c29242559a6a39840e68da28467210c1954213924610e40284205830a3f9a0fcc70307161d543fc417382e6224a0f6c18500a1034623b81ed044a05945548513051e198c1398815247a0ac404d8077040a034470f8ddb1c3207e46d8420598ce31b464a8c8b03f317941a0842f04be1022068c227038203442f8807505a622b40f88dab1a9237d480d879d08560a320f6c22502ca127c44691a683b712840ed827483cb175c11941d78746186477541b5810201e429c881c835f15f42c1857a834b1134793415587020f2a081cf9124ee3e3a076c3870205032e2fd86a70a6a14ec7ad9151023e2a3a044c08901d6038c076822b044a0b5c09c811f034a063c27580e709de139c065807b02be139433986fb123a1b0c2c28327209218bc53f83ef0dae0a740aa81af1522075c6a989631a8906be0a3897902520ba20aacd2d152e3492076cead0113057c0aa815f0dc2022407681a5031e068c278811f0a760b542a8923d23221b1c258837304ca236c05582d70b4a1b62086c4cd016503b60d28089079604c400f4089834a02248fb81a701da068c0f881fb03fe0704370810d035e11dc2488bd10c2e13c4273811f023207940f683b720e6012c12a82b10abe00b42078271052a0cec2a682eb036a2a444c58c93191a2f3c2358466836b07e4533898b139e090c350830f0f022ae47478205205e06d415c8dbc840b1b5c5f941f997ea25f436b8d8483db185c331923283cb1b4c320920f0db22a2c5c88b83205e2ada0d7c15f227e0b520aac01105a903b60f881ff229e4524318863906323ada044c3c5031e4be402fc61b01b61a6a01ac0e90882007a014d19d059e4a6c86a9233088600d200dc1e50035006610681368017174400c805f0a0e03b407f85c10b66110c2d080890a3a12c4221860f082a00ac0148123038201e4072815525be002a0aacb2703820c848668ca505fe1e4a044c44300be052409185070382366c2938d950996247c2118d8f006e055403c80e501d2316c5f58089219a0bfc5f58d7500861e4c652904f1ad6348c13e838a82ab155465283e5013d)))) (q (q (q (ReplayFast.packedGroup 6 0x58e87182ce82ab006c0ea81e91861030e1a586a917d20f2c5df80c28297061430e413f88b2457a09bc4c10331049620f847b07fa3e5c7bc85e8821b0de42b7810c821f1a9c0ca818f112600e4261410195c6149c20685a881ab0e1406483cd079608ac114861b001a211410582d5247a460c1b7877901a903ee37d8cec81f317c4078c3b3070a48aa06fc58b0afa24b206ac2f906c1033e0bc86cb07d903260c08fce81870f1401c86c88183166434a40a58b020a5a00dc1e7003502562b381a4811b00e45094081875603e203fc65101a901e634f80ce80bb02040614057a502200202ac1c11bc9014e0e087b6808f05ec2b7914922be025492b81bd02ee18c4321845d023202b4163802d04960232022c56f02e500ee35982ef0c4900260048a8280630ebc0f587450e8218848dd402f8d761baa011c407077d00860bd920524ae0b7c48e4019987230dc18181ca8013488c7e3805c800f037c14e400592aa47944a64003a1fa001c95a8f9300f601e4072891502c60d0c6d083cd00061e5c76e8287000a31fc60b8e13057225b2001c343013224547c9835700060d5417f8ed105e618ec3218101093a0014004831f058a0a1c60b8d8b1c26347c0a582b90385002600282ff06860cb45fa80fb12be00b43ba83b122220f5c4bc8c171c26396c68f8dc51c9e04941b184270061001e1e6800706860a72003c3cd1b8e0a74200810e800b345471b81cd1b05000e0038019019200240038201041a3e9401080191ede0704001805300aa08843a48f4d000a2f946a380a5056e353a002c05300aa08843a48f4d0e8e1ce4002800302e20d5c0c48c171b8a248470940218012001c00c81f5041a362c0108fa517da08046bb8f6f1ada062415b8ea510b20eb4166402190fa0eb444d4019800e002400c81f5201100660228d73003200240038f15101a01146b98009008e05546fb4019808a0024100820d1a9637cc02b83570311001e0228019004237cc0038188804300241068007077d006600480191ede008c0038021017a00ec05f800903ea011c0c48e551b16123c72d807f005e173c72f407f881e10441cf8dbe80770024023828b1f8e00ec0c4840b1ca9008e01080bd0012008c1458fc719ae00ea011c021001207d400380470046062472a8e251b8a362c2478e5b00fe38dc18083c9097901fe0d9857e8047001c0c487630cc9008600380470042062472a4021801200848538ebd1f921b32010c497091e00247dc851b0042009c3ee90c50d99008624b848f1f72002409b807f04dd006610680190182008c01082711e5a04fa00cc07b00f23b740138018800f001c1c2860c80af014c02a81c71da63c6c110400783620114023907300ae123c24a8df71c7a001c2ff8370800f011c0228df70012083487e8fd31ede307466980071b91015e00480f11c06015a078c00900ae089c071917d1f85015e0d890730da60d5c004800300aa011402b837106e60d0c34682fb0c760aac3ba802d076a1a2432980b700fe09b465a8d4b1bc637ac18180f080af002410680568203026408082011f261dd478241b18f2e00220aac51b02aa37e20c4c87503120e9c44c4189875a21d20aac5cf1bf5053e7828691252d0516346863d0651049e11383b30799048e25e86330486197a08bc2bd046503f633184ad088903be00b803881d300341e540d78c4e091c1818c791bc20b4c70040ab80023bb202dd04700b501b64fe84d506f610fa02ec2e504dd00e6006822b02ce154416a90650021003619d8167022e077c0758441102a01245548273051e048c0e086c106a2151c01c80890022134416b884515ca1a24055800d01d20de40d6819307360f7c02686cb06ae0ddc28182eb07c601742c880d701fa01b407781fd0dae01d42f840ef97a630945ec903b0286412c2f883330e520b845298df680db02240e0806d01dd03f64e787fb14cd01b604481fd0dae300465c8c7500da376a077cddd1aba32ea06bc0d70dae341a06bc59101de0adc06b8cf281df2f7406bc2d10be10176630805d1a0a348467e8cf71a2e17bc21f405d97a6017464f8cb1196e32ac5ea8cc719a217bc15b808b084a26341668127071501760e080ef1bca050c82587230e521ce438a805d1c1a3704608837f1aad01763f681c10a1a03f402e80d71c2a4c8c6ec40fd989e294c0b8808b1831035e5da80d703fa305a074d2250d12236c36c82fd1c7232fc6878c0b1c0a03a442e8e32801b00442688089035206ac0c8800d07be0dcc46d86d9197e343c7188ac11c6603bc0a189808157077c42280eb02ce1104024828f21aa06a49094039822e048c0ef881500e6005c283844101d6151c0b3804906a21b041478aa905ae211491e802901fa00e405584c9244a2a3a055c1c107e60624055412383be03ac0b38441003e421a08bc14f078a059c0aa835d258e08b40f881b10246045c68a85bb1a22110400880490a8e452486a828f14ce262c4e7824319e9048e361867302ce0f140aa92c706ba08b494081f10cae365c091411783620f140b38155045a07c41ae86c3029e195c04481df0882045c008804915520994268914921aa09a40a28e0b1902330c6aa8deb2096413485041458c6e299c4c589cf08ee198c121845b1952350463181451e5506c60b38155002e1b0c36081df08822aa413481b10961) (ReplayFast.packedGroup 6 0x16ac721812919f500d63f8923d079a0f4405a839d006a024c7db91830ac211e404585aa816f0de41c281d708f102d63f882ff079a38fc5fa839d0b563edc0458478810f12e432d8587247a464417f84210c8a11a424d8087000e1a3408382bf08f20e147d7408780e64644368862d0d8a1b1c00b863d23e644fc11c8035241e021c05a875308cd025e17f84210972196c2c3847d0c02186c30a90d3012e119c04fc31516d21fdc23c8e8501124a7204bc391118501c633984e50c02183c24d846f000e041c41e8f2f16861292032c47b05da11e41d184a500ca097c1828d3880d3193435b405f8876140202ec39107a100ae015818c805b19ac0ba4023804603541e183c500bd008e06a83c5045608a4011861b05aa0e84366402381aa0f0c1e281c1031e008c02e8097030200b408780b704e201a436680390a6e187c22b83f5052901a602e80d5012e060401680b704e20f0c1e281c1031e008c0c881850e3e0dac369816300e2169c0348585013d01c602e80d507860f140e0818f0046093c0c0810f032208ac0ca81850e3e0dac3698071038e00e408a858480e32fd416686a5049101760c7807101aa0f0c1e281c1004606140ca822b00ba1ab4128858b024a137a038c02b046a01c202ecbbf00ba1a9c01c810b09fd01c60c88229045606540c280d507860f140e0802303de1c7c1b5816d01121b4c30d8ae504d60b543668c6504f2110401c85070f22359425886ad08ee03ac0389055068a033405c8c96819b070406b80df03a102e605c899911a6265a05cc627048e053448c8be11a6a0ae4308407198660e6405c862701ae091c066807105ba2f8462087a11a0103366008c751a0e033416e40b981de300463a8d071972050c05c40ef97ae01c41738f850eee1e947dd8fe081d7387c6ff8c951c8e1e84611409f80d20402044c38501120e741e64089844e0224003409d875e0b32045c673232228840c583b306e60ddc34680db06a20d4c1e38635069e0852044c3b1075e156a030c0070272066c0d386e480af183c2fd848d0ce501565ed88dd039e074c5e0401b80360582021ca270fe20fa4519401d89f215a428f88130c5d00460c98198800b001400e819d229213440c481ab034e004402b863712aa087411182250086346c66580550d4e2fc4286896510563942021c5510085015e2688d1f1cbe333c3538bf1013e2594675404383822e740218cdd17be3264690808b20822ff421887230a661ce42bc40438382142402a8c9f0b6a03d46648057091e331a00ec043003a00140888213031203ac0d680510912069c68f8e5f199e38dc3b980b3013e0f047648547086a3952021c189022203ac00e8043000e088c10e800500a215448c1809d0ac1010e0c481c103b10076002811100a206241138007003a075434581f2806f018400340118312004400680170086001c01b801c808700149408189002207040d581a7002e141c0218d51197e343c6058143011640c42a08050808700149408189044a00441138017001a059c2a880db11b20dc40598050806f0f2c45940118312079c02140058312001400380371cc200441138ed525020d6a008c189000a001c11180371ab6398410e80ef0022171c72d40118112333c0068e251a3e004416184d1209640ec3948c7f0e2a0a247098dc51a9a38dc0d4837f182d03be01b8e610b86397a02bc1492232108c28587da8087001c13a821c806f03bc0c48005000e087428381e11a3a35640f18477017e015c7268037182a068c0d48ccd1c6a37943c982e3060600347114037806e347407a80430a0e022c0a38e590f12394c295826107a608bc03441e381de06240028007044e3b5460f4147811616d48b28e5d0e2600343998e23028e1c5a0f0c0ef25023b5435640ef831200140038227009e4794337400583820784077800503c6079e00e82750311078e074818881df06240f081e3179603a607780e883c7170c62341e1838201860c480610039071641583d9093901860718007038a42240f081ad034e06ac80c92dd256a01841948ec913261b620f0c007038a422407181e11796170c5f141e1a112076680c81c78a4a071a0e2c8b3038a001c08881e703b235842e68d62838b038c0e281ad256a236c68f85bb1a31077e04d92a2838b001c0e2888b17c5071607191f72032317c5fb81c483ab4a5c1f041cd831248d41bb41c78aee2fdc4aa82a7129907162bb8955247225320aac39b0db238da00dc1550035065e41381968037006c61d81d319d100760f0801c8387001c4aa85a702c30584464409d813a122c8cb40c78ca21b4c06341998ce61af430786170d86139437d813123ee3adc044821f032a0f7c7a4925b181a13442d5894d1f662fd43738e1d1c5e39146a68cd4823307044a685ab0232058642a86e2823307042d5894d1191034625684af003e09340cc8007095e12b408c800d0cae042c153885117e2014435680d08233066400383b700fe05e410b901f0332001c1db807f02f2085c05f90af091e17ec7e38c8f090a1b4c0b0805102ee1a9c08c820706ca153208cc4f502321d0a0b0c199000e0edc25681790da608240dc83650b660584360890111fd066625784ad003e06620d8ce990d5906966e785d11ad906660e083bc8313071410c800682ef0674028417184c609ec64981e31a69)) (q (ReplayFast.packedGroup 6 0x1af410f8e9b009103be01e82d7129a03bc43090a90ce6041407440ef807a2534077886501d2001c00188b307721b5c0b840ef807a2534432867309ca18547ba8eb701d30e0c2e385c31ce1010e27c851f0c0e01c40ee403d81de00f435380430c2a14ec21d918309f5010e01e90610382434c258807b044a16cc29a86370dae16cc29a86a71b46308402180e914ba1062074c5fb0daa39b2021c4d105fe047c79d8cd4807b03a435680ef0086434c258822501ca16cc4b38209183e368c6108e1d1926391415c803d076e3982021c6ad0c2a10d4220843b23063aa431b8e691cea0acc297804281df045c111842881d73194006918281d305ec902905f0aba1a2c272928703e616ca06fc6d10d16131c33340dd81ba31440d086e481bb064c0d681da81b70e4406d8227008d024e22384e5247a12a404940db872221241df861b01d201cc09b40d7800e1a1c0b7887081a714d435740bf8d4e14d45cd836901360844293400f82f6167c00740bd8cc63dc42a89232816b12bc05e841680b7097c9604055800e006c7fe81c8803330dc5e3828318721b940cf819b0436015400c81cb0572016a01dc84709be15ec2c484610d461a5c01d40b187d60ff41fd8403057e1bda057c0a5007202341e780a500720234057838507a102be1df839d014a0234296859f141a05ec1d991e500661a2c2598563025a1b1c300860f0866102420e841b083e19c40bf40a58cc62f4405280af08b2167c506817b257e1a2c34c800f0a7e3adc0ae9267017e121434287c519da095c11f804b04dd02be35680510066000c46d91f30cbe0fa41db8e4c814b00cc003858b0a5a47cc32f83e90c9202bc05285e3040a1b3c27c8123096a1372057c54b000e1a7c2eb84f90a22181a052c0510d5a169c734408d8d8605a418b867280eb029427c40098012208c40c85fa8097183c5728a5d05161b1a013c195077a00da012c5a700220d6c4aa8003004a17440288da2804b25540288e7480230ef400885a3000e0094186801a804b001c40680248023000c2d383bd0022009c365819d050a13f2013c6a700ea1402008c3bd000600442d38027009601d67e982850311012e1018075039a060402540758c86077a025c075039a05f40258b29254501d615482f91fb5009e00180110b4e067405740118022169c26880070006009c03a86e5178e03441b38285186e00647b281ca80eb1a9c36987ee804f169c00381c3004b3c140e440118d4e000c18486690d89000e03f801101ae009c03a853b1f92169c4aa80370162070c6e3901f0066009460d81a1000501d6013808d004e035c03a8ffd000e169c4aa81ed0d5a095203ac02701ae3f242d38188804f035c008807f0da605e48f580f9016a1a34069825b004e18f402886ad026201d475b8d0c804f14f40138b09042a02f416a4027844a003401340d7873a035601980cd89f2032e3de831c816342244598416804b198c04d85fb0389004601283bd0b4600947e48007006e02c400d9089002102c60128fc90b46368401b4049983600ca013c55101b500960128169002623a4107402580fe18cc03f8013004e00940248b5501b5012609886370b4605e401280db0c2e144c10c821706ca3e945fa40258b4605e436980cb004a085c75680e50ce6045c0ce8584804f04c4369815d027614fc0829064804b04c403f8013004a057495e80490aa204ec2fd802710b5009606581310b4603e40bc8217018a0094155841306ea17ec05881b30962045a058c2171f4a02c40dc85630cba13e436a831d090e147a065c1310446089425882d4816b05e405a8376818f12f437a8762816b05e436991910df604c430b86bd0a26096c58485a3043101fe0638e8d071201fc0ff824480ff031c03f81790ca249d48138fa50d1a032c10b85a3016a0ca411c889681970a941c48f4910ee2d9c09d8675016b14d402880b4818f0a941c48f49000e49d434682810b52031c30e8cbd1ef60ca454a81030035031e15283891e9221dc40291f7000e0a941c48f49018e02e61de801a816f11642cd8fe28147158c176883b0f0a1ad400385410b26028c1fd85430c8e0e9421f40b582f20e2443b91bf239206ea04fc0f910dd025e2cd8eb48127180406e40878bba3ddc2fc407189f214bc15940658d5a1522009c0fb070e004a031c6631ee2218c1c89233003e186c1e840358d4e15bc26086d10c1e032c36240338c5e04b423d862f08fa00d435a8033090215f40318385024e001c2528f0b004620ec1e8878506764b0412c825f15ca11ba031c47d006a188c42b86a705fe0b5c23c80650fe201cc29a84bf1d06180430d842100c62da42334065806a188c42b86a70c521f642be82ed05fe1ad425d88b708de1764448883b0f0a0194412403581120e8c23c40338c5e04b423d84210da211f401a86730df61394300861b0c1e11bc32a80710fe2160c04f84670b4a00ca01ac421006a180430d86150cd2025c5a4801f00ba0f44233838516d211e201ac2ff0da2464491e80350722483c3288f490b4a434c56482c70742020c21a803304a61b348c185270936009c7c74035a47a11f42338035095e12b400f8c650d9a2834003858b010e0f44045d2150071021e1bc8385240611e402b815708dd00d6210846704860bfc23e84b90b0e021c3f880b7006a089c805913f000e) (ReplayFast.packedGroup 6 0x1dfc3d782ed06760cfc19e805f085e1a841218a7b062a3a3c188842b09a603cc30590b90225017e15782ff06f20dec03683d10bb6022c8c540598d6a20fa00cc22702f6003c15782ff01e200648148a0d0b3e03f474b802b0d1602d400f8c6507a21b243078313015e0ffc31f858301610066019864d00b200ac2c3865b01e20d7c30286b5253a20f43e4909f07f217ec4fe8019013d016607885590d6a176c1d1837b211a3ccc42086bb0a3200bc33c849b00b2111c05540598ab20e8c00b88690859013e239883d1572102412182bf0dd220844fe404795920072007c05f02f6013c030800f008e019422f897d00de0fec410902900b200cc2298035088e48f425582ad087d01be22f852f096a0b3417690a30065019624d9205248e158c01983fb012625f2023c5870b06114c74b845e803320ec3c2883d1e5e097c5a192c10c020cec339923d18ca1b3424d8059141a4a1a007c22702f60bfc328800f07220174564804700561aec00c8033067643541a980bb005202b411b824105aa365c254867913d6133c41e883b157204843c286e90682016c217406180be18cc00780090a3e167427c86070be211543b7856880bf013c02f80070b160bfc0278633029602cc2a581090be1017e003858b00be0b34030843f0bf60fe4019806508a6196c1988fd680cb00cc4be85fb0136001c79680570dda3ad40a78d2707d20fea030c2cd05da001c04e858b112220ec3c2806108ca0bb42c6825f08be4b0419d804280c3001c2c5809d112220ec3c2883d0f921efc2298033059a204c22f864707f646c44be405f8b1619440318ac9005600bc019883d10761efc3e4878500aa017c2ad851905da204c2ee86470ae246c4217405f80c6194456487c900aa3cbc01583911f3e1564176858d1686175430086470ce646441f3842d095215ac09040558bea3e7c2a2404f8d6a1ac416684550c110126280819d09f9010e90a80b707a101062d1800880430ec4010403f8ac606c201ec869087900de2fc883f08c100b62a086ad00ca05b402880528057022437840278afa181404f844b083601ac2d6402589d647ba010c089075221ba00cc3910ac6089c0de80ad037600cc00c86ad0ad600849029207099e18e482c82df065e01da00cc02500320e5406186ac804b1b5c00cc12d0ac61b3c1ca86a9023e1304357802b134a140c1f8908b00b2224c29e80bd0b550016112822300a200142a88072800b089c00288db01a900161138005044e07fc00481fb03ee07fc0ca81ad00a2006413f8c890c8604ba002c223044a15440d6819506e21a3400280250b42000c3624025800a088c11285510b4601cc0284005835a06541b8868d0da600143478e0301520022002c195035a061c064822520e60874443834d00060014028401b801203842d9401980324a048a48003076d006611184af0aa2001406886cc800b088c2a892810d4e452410e800511b61db4067901f0b220dc48f08239009e2fd2009c4eb034e0624068819b042e039400486cd17ee28342a8811d00a1002601e801b001228b40128019004e04cc016826702f2004c1ea86cd177e2cd4307881b00a100b603e808320d2029a012c025005a18dc00c801301f2006c0048a2d00660f54366860f244648a4072806f019900b600c8025002605e400d8009145a02141ea92750d9a424c33781230349009600d8267001300b401f86a70a7600940048ae4804b009401680030c6e00da01fc02500a200f201bcfa7076e236c36a8e54805b009401e853500a1009600d801905ae05ec8308025093614dc00b8397098e48f424480b30b0a1b0c6af814521a606da012c01920c205ec019852d003600f42b18ead011a4a1c01686010c2a154435e815d24ce00240629211096619bc40f82b308660d0200dc0190446089416a8019044608942a880eb007a06540d3913f068e014425886a700bd006601e801b032a00640d6803f006e1bec40783b8803700fc00c8007007a28b40128041003600dc30981a103363dec33986fb1abe01ec7a486c3064a02ca020c03d004a15bc00c8a2d000e19cc35e83b903da021431680430565009601f803d00a21a9c94080250772001c16b801b006e0264020403f803200f416b803f032a0564272804900a2037c2b040498d4e18aa01fc019007a28b401f80510a6a3f2201fc019145a0b5c0ae803f0b6239e40164019803201242209089002e434c02a8fd3221a06da02ac0491e2a422405c80068093006402480278122009a024d11300320b5c315868b0a4610d401e868b0d521a9c27b852307ee01243188ac907b9012601e80511fc615840f680b305661b746f840279ade25945dd4019807a012401380550092006401e805101ba1a2c90891f922de001c03082cb0542072c26c82b281bb015401e91130092006400380dd0dca04640f683b881bb039433a40558092001c01e856f10ca00941dc801b0d2600da024d113027900667e4908908823c5402a803d129a001c2b180dd009214fc046814100310126844856f01f500f601e80490b66045c78a80ef1f9203d207dc025077103d60038c510dca16cc02a83b9030a1b5a077c049022e00f42d984411e2a001c29a801701de3f4c86981be81df1b3c6284049807a03bc0248bff10c2422462f404981de00f496e867309ca20cc4a780e90a6a))) (q (q (ReplayFast.packedGroup 6 0x89c2d0848301fa00ac00684df00c6007c230843d07a2005c43440058006089c00285a1090603f4015800b001b0e3c18383d0801715f40198ba10cf63cb434086eb107a22bc11385a101fa120c22680f100c60e4c013857124a2100a002c57d000600cc00480050f7a138c03185fd08be1774035841c801304b400140058056000e0018001001e003400580710002000c007800d001606bc29686a7000a16cc0f980e8800b0034001852d001e00040028a2d001203f4353800b0dea09740088049002608344284013895e0344366816b0aa100461da82850025002e004800b02e621cc1b4400b8a5a00fc028800a801b000c2968001002a010400786f5001a00440b984bf177e001443983d5017e17b200ac00f0066000437a85a10199004637a8001003a0c72007c2d7000614b400780110d4e05cc25f872710fd00460008015001e00cc01f831d0cbe0db4159400f800601c400085a7002a1a1c001852d001e16cc074801b25ba12b4843815302be0f6a007c6a70002169c00a80030a5a05dc007801101c240641f681950652403a007c007001a000c29680010d0e00540bb82870772055412e8f7120322fc40d380c705221b32001c001001e001c343831d0032000c01986d71cea014401784f9050e1ef2017c6a705ae1c42001c019001a12f4000831d001e1a1c00380330dae000c29a80170566014472284e10cbd000e18e84f9000610043de401980020c7400786870b4e006429a82b30cbe3e5c0194019801e000400a800d003201ec2578f710c66048c12b8dcb1d22171c6b48dcd01ce06b415a4019801e00042d380310a4200bc18e8015001a006416b8f2d064623b445d85690cbe21e415980330ba601e2018c00f0002169c017831d002a1a1c003865f006212641de8196806336040198a450565006600780010b4e0c740038bbf003100be000831d001e001c80c822d1d5e006632f82b314ee00ca007c019005e1bd40068001063a12f4303857d0c460bb41598f2d0ad22244007883a8033006427c402f8dea00340008041063a00740b98bbf00e621cc866815b1b5d007615986290aca1bf42624019806600040658001063a00042c186b31eee12ec3f387e50fae143c1fc85fb0ad2236c03f80f9052618ca006c00d01da236c000831d0afa0034076854b0c521bf400c80410a3e196c8fa8607253a0acc35a82f11076047c5df8785211e36ba00cc001063a15f400680ed0a96035479685690c0e176435888910cbe0bc441d88391dde0acc007c7850c8d0036007800d03f205940b386cc802b16a4004400d801e1aa411282230cea0034363400f81fe000418e800725ba00641ce86290dfa003c1dd88150066046c3958ef10a95003e00780150236059439583b88033001c000831d0c020a1c31486fd0032183c7e885690c0e152c04085f0803305b404a8032802b08b407080e31b76169c28e85e0801f002402085a9036a08942a84001802a000404b92470ade1a9c45a8bbf0a6a20dc31a88a68003003c00a8821000204b427184ed01b616b42c184d707460a6c00c80350b7e2f3426a80330cb60df200cc3a31d6a40a409f8057000e05b426a854f059100560078001002a006433c812d07fa1bcc27185bf09da196c77f800701e216b41d1929d1076079420f4019802a003c0008033025a00641fe841f000e15ac049849a803304b427683fd0b7e107c36d8fd6802b003c00a9215016e3a5c2cd8043079a019c068838d0ce50056000800f006604b427683fd0de6138c20f813502a202bc2c18e7f1cce1f342cf87d5053e001a007c001097a1aa400782b3002a116400c84f900e2029425a89650ad2181c32a8597000e167c44480d880331aa426392730c5a485474b859b109e178446d82f505ee09740c1910d0fa1005600782b30066000425e80090a3e145c25584490ad21ac403a884f000e03042f8400f800212f4069856f09f2213446d800f0a3e00d400e87cb1fd1003e00084bd0ade21342a584c10c0e0bc446d80d309f21abc876813f000e3f241dc816d063600c42e58d1c8003000400a80190a960bfc059800f0d4e15bc0b984f90b06181c0ab804b0ad100060198015001e0abc17f8019073602cc000854b056600bc263865f04762ea43fb851f0f2a283490d8006805f0acc351829b09f212d423f86068033005430380150cbe0054007803300321fdc3fe87c30fa600bc1598e7f175213e4939851e805f0614022813f22be18c4023401985da1ad40c28015001e0bfc18a823b0c020acc03986a7021a13042b7813f0cde129c026839d005d00560078019000e00540c283851042008c044907300660f44621833b15ca1a0402f883d10762ae43c280610d6a0bb419c92c1009e097c2b8823b085d0186202823b0681017e2c581071122182200ac019000e003c36f80150c9e181490d808f0681005600386df0b161ad400a879910764234802886e802b001c36f858b002a20e4749908d0f0a1dfc3d782ed0d6a001c36f82af0836090c53d83151d1e180402f833b00ca16bc791825900c22b944fe40658d9a005c07b406184be21ba02fc41b0d42165435a82ed06720bfc19a8ff9061e09642d784d315ca01cc05840158f0a1dfc17686b5000e1b7c2c582af05fe224402f833504b22b9403680150811017e003858b0dbe22447eb86b5200a) (ReplayFast.packedGroup 4 0x2674039400d8b5e181432389fc8017000c0048001000a1a1c00384df001a0e14005400d8bf2180c35a85890cee0032007c003001e0e141c8837900120014003800100221b7c26f803b08c2162400b803c801f002400080050d0e001c001800f0022022401186290dfa00b2008c0070dbe004c00885ad17f60ff2009c6df0c0a2fec2024011800e1b7c35a862305da0fac06b8570801f000c0048001000a1a1c00384df001600362c486030d6a001c1df85f9025640142ba883b1072097c53c400b8c060ebc35a80230bf20f44802833b10761e14960825904be2b942ba4005800604b4001800b0002001433e86bb0056003400784d70b7e13b42f58451253a20f4416841e801f000c015800d0016001435d80010cfa00ac07880270ce2003c00886b50c9e0b34047908c8023175c375883b10721e1423a8bab1d2612ec846845f07f60b3445a8647087d003e1a0897d00b210ba006c00b0c521f0437e82d70002001433e8003044e0e4402e80bb06a6028405682d5005200cc25482390ee21ef4238864908061e4420e400b8002001433e800301e2089c27985890cb6002426f86030d6a0e8c94e883b10721e14749908d08c2194402e8ac90bf20cec02d8574800b000c0008005025a002c2bd86b3035e137c078858900c600da005c0f10b12)) (q (ReplayFast.packedGroup 2 0x8f4012400d800e008431486fd176605b45d086831de21ef42b386a712ca1a0402f883b0f0a00341c2802300a60f4419d83530f7a001c31486fd1de22e8434186a712ca1a0402f883b0f0a0034541867f0cf612cc2268f3505ae18ac008805509aa18242fa8505017a01a40514011802217f477e80868023) (ReplayFast.packedGroup 1 0x66002c00280070006008431486fd001e1a9c16b800900021a1c2b387bd1de22ecc0b6800d0a6a177c2d385af00721b941c28d3d21fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26313 : (runProg 6 (evenMask 217) (s26313,get4 s26313 0) p26313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h63 h64 h78 h87 h88 h91 h102 h112 h114 h120 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u48 Z3267 48) 63) 64)
  have u32 := (R u64 (R u63 (R u48 Z3274 48) 63) 64)
  have good : Claims4 f s26313 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z742,(R (R Z5530 u62 62) u102 102),Z742,Z742⟩,⟨Z1787,(R Z6825 u88 88),Z1787,Z1787⟩,⟨Z2666,(R Z7639 u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4208 u87 87) u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z986 4),Z5970,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1995,Z6998,Z1995,Z1995⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z424 65),Z4569,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1299,Z6262,Z1299,Z1299⟩,⟨Z2186,Z7223,Z2186,Z2186⟩,Z3341⟩,⟨⟨(R u78 Z633 78),(R Z5128 u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1527,Z6538,Z1527,Z1527⟩,⟨(R u48 Z2406 48),Z7449,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z779 u14 14) u32 32),(R Z5600 u32 32),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u4 Z1825 4),Z6878,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z7693,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z228,(R (R Z4363 u62 62) u91 91),Z228,Z228⟩,⟨(R u53 Z1043 53),Z6034,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2026,Z7074,Z2026,Z2026⟩,(R u57 Z2955 57)⟩,⟨⟨Z490,(R Z4701 u62 62),Z490,Z490⟩,⟨Z1330,Z6326,Z1330,Z1330⟩,⟨Z2233,Z7263,Z2233,Z2233⟩,Z3390⟩,⟨⟨(R u78 Z688 78),(R (R Z5222 u32 32) u87 87),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1565,Z6602,Z1565,Z1565⟩,⟨Z2445,Z7481,Z2445,Z2445⟩,Z3601⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3886,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z864,(R (R Z5645 u32 32) u62 62),Z864,Z864⟩,⟨(R u68 Z1862 68),Z6913,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),Z7759,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4429 u32 32),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1101,Z6076,Z1101,Z1101⟩,⟨(R u121 Z2115 121),Z7133,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u124 Z3094 124)⟩,⟨⟨Z546,(R Z4981 u32 32),Z546,Z546⟩,⟨(R Z1415 u32 32),Z6390,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2295,Z7310,Z2295,Z2295⟩,Z3462⟩,⟨⟨Z705,(R Z5344 u32 32),Z705,Z705⟩,⟨Z1633,Z6714,Z1633,Z1633⟩,⟨(R u48 Z2465 48),Z7532,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4138 u32 32),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z938,(R Z5766 u62 62),Z938,Z938⟩,⟨(R Z1919 u102 102),(R Z6947 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7791,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4464 u32 32) u62 62),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1185,Z6174,Z1185,Z1185⟩,⟨Z2161,Z7185,Z2161,Z2161⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨(R u68 Z586 68),(R (R Z5071 u62 62) u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1472 u61 61),(R Z6462 u88 88),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2347,Z7385,Z2347,Z2347⟩,Z3501⟩,⟨⟨Z721,(R (R (R Z5437 u32 32) u91 91) u114 114),Z721,Z721⟩,⟨Z1706,Z6760,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7584,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3793,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z746,(R Z5564 u62 62),Z746,Z746⟩,⟨Z1791,Z6835,Z1791,Z1791⟩,⟨(R Z2690 u60 60),(R Z7648 u88 88),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4261 u32 32),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z999 68),Z5990,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2005,Z7010,Z2005,Z2005⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z431 65),Z4592,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1305,Z6296,Z1305,Z1305⟩,⟨Z2196,(R Z7235 u88 88),Z2196,Z2196⟩,Z3355⟩,⟨⟨Z639,(R Z5155 u62 62),Z639,Z639⟩,⟨(R u78 Z1534 78),Z6549,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u48 Z2410 48),Z7457,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u78 Z796 78),(R Z5609 u32 32),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u4 Z1833 4),Z6886,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7708,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z251,Z4380,Z251,Z251⟩,⟨(R u117 Z1067 117),Z6044,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,Z7085,Z2030,Z2030⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z512,(R Z4919 u62 62),Z512,Z512⟩,⟨Z1337,Z6338,Z1337,Z1337⟩,⟨(R Z2240 u123 123),Z7274,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3417⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5256 u62 62) u87 87) u102 102),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u63 Z1569 63),Z6618,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7494,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4072 u32 32),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z888,(R (R Z5678 u62 62) u102 102),Z888,Z888⟩,⟨(R u53 Z1874 53),Z6923,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),Z7766,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z333 u87 87),(R Z4434 u32 32),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R Z1125 u88 88),Z6092,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 Z2123 121),Z7139,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩,⟨⟨(R u4 Z555 4),(R (R Z4989 u32 32) u62 62),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1432,Z6416,Z1432,Z1432⟩,⟨(R Z2318 u61 61),Z7328,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3470⟩,⟨⟨Z709,(R (R Z5361 u62 62) u102 102),Z709,Z709⟩,⟨(R Z1653 u88 88),Z6721,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u48 Z2469 48),Z7549,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4167 u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z5794 u62 62),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1939,Z6961,Z1939,Z1939⟩,⟨(R u120 Z2897 120),Z7812,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4493 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z6194,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2171,Z7193,Z2171,Z2171⟩,(R u63 Z3229 63)⟩,⟨⟨(R u68 Z592 68),Z5080,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1481,(R Z6470 u88 88),Z1481,Z1481⟩,⟨Z2353,Z7406,Z2353,Z2353⟩,Z3530⟩,⟨⟨Z725,(R (R Z5471 u62 62) u91 91),Z725,Z725⟩,⟨Z1729,(R Z6781 u88 88),Z1729,Z1729⟩,⟨Z2582,Z7593,Z2582,Z2582⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z750,(R (R Z5588 u32 32) u102 102),Z750,Z750⟩,⟨Z1808,Z6849,Z1808,Z1808⟩,⟨(R u124 Z2700 124),(R Z7656 u88 88),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4305 u62 62),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1012 68),Z5998,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2011,Z7028,Z2011,Z2011⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z461 u14 14),Z4629,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1313,(R Z6304 u88 88),Z1313,Z1313⟩,⟨Z2212,Z7251,Z2212,Z2212⟩,Z3373⟩,⟨⟨(R u78 Z680 78),(R Z5170 u62 62),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u78 Z1540 78),Z6556,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u63 Z2415 63),Z7465,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3868,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u1 Z814 1),(R Z5617 u32 32),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),Z6902,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z7733,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z281,(R Z4413 u62 62),Z281,Z281⟩,⟨Z1079,(R Z6056 u88 88),Z1079,Z1079⟩,⟨(R (R Z2078 u102 102) u112 112),Z7098,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z518,(R Z4939 u32 32),Z518,Z518⟩,⟨Z1349,Z6361,Z1349,Z1349⟩,⟨(R u48 Z2253 48),Z7283,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3424⟩,⟨⟨(R u78 Z696 78),(R (R Z5283 u62 62) u87 87),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u63 Z1573 63),Z6654,(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨(R u64 (R u48 Z2457 48) 64),(R Z7508 u88 88),(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4092,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R Z913 u114 114),(R Z5715 u62 62),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u53 Z1885 53),Z6935,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7777,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4440 u32 32),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1134,Z6126,Z1134,Z1134⟩,⟨Z2136,Z7143,Z2136,Z2136⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z563 4),(R Z5010 u62 62),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1438 124),Z6434,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2322,Z7353,Z2322,Z2322⟩,Z3486⟩,⟨⟨Z713,(R Z5388 u62 62),Z713,Z713⟩,⟨(R (R Z1658 u88 88) u128 128),Z6733,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7561,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4183 u62 62),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5830 u62 62),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1948,(R Z6972 u88 88),Z1948,Z1948⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),Z7834,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4508 u62 62) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z6222,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2178,Z7199,Z2178,Z2178⟩,Z3321⟩,⟨⟨(R Z620 u14 14),(R Z5102 u32 32),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1496,(R Z6484 u88 88),Z1496,Z1496⟩,⟨(R u78 Z2384 78),Z7419,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3543⟩,⟨⟨Z734,(R (R (R Z5497 u62 62) u91 91) u114 114),Z734,Z734⟩,⟨(R (R Z1761 u102 102) u114 114),Z6801,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2634,Z7601,Z2634,Z2634⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3806,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z754,(R (R Z5593 u32 32) u102 102),Z754,Z754⟩,⟨Z1816,Z6854,Z1816,Z1816⟩,⟨(R u53 Z2724 53),(R Z7663 u88 88),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4315 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1027 53),Z6014,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2021,Z7044,Z2021,Z2021⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z473 78),(R Z4673 u114 114),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1319,Z6313,Z1319,Z1319⟩,⟨Z2222,Z7259,Z2222,Z2222⟩,Z3382⟩,⟨⟨(R u78 Z684 78),(R Z5200 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1546 78),Z6581,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u63 Z2421 63),Z7475,(R u63 Z2421 63),(R u63 Z2421 63)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z845 65),(R Z5627 u32 32),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),Z6907,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z7739,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z304,(R (R Z4422 u32 32) u102 102),Z304,Z304⟩,⟨Z1090,Z6068,Z1090,Z1090⟩,⟨(R u57 Z2091 57),(R Z7114 u88 88),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3014 57)⟩,⟨⟨Z541,(R Z4966 u32 32),Z541,Z541⟩,⟨Z1367,Z6368,Z1367,Z1367⟩,⟨(R u124 Z2278 124),Z7290,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3441⟩,⟨⟨(R u78 Z700 78),(R (R Z5325 u62 62) u91 91),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6678,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u48 Z2461 48),Z7523,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4123 u87 87),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z917,(R (R Z5741 u62 62) u114 114),Z917,Z917⟩,⟨(R u117 Z1911 117),Z6941,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2819 53),Z7783,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4449 u32 32),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1146,Z6150,Z1146,Z1146⟩,⟨Z2151,(R Z7176 u88 88),Z2151,Z2151⟩,(R Z3206 u128 128)⟩,⟨⟨(R u68 Z577 68),(R Z5034 u62 62),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1450,(R Z6453 u88 88),Z1450,Z1450⟩,⟨Z2342,Z7366,Z2342,Z2342⟩,Z3493⟩,⟨⟨Z717,(R (R Z5418 u32 32) u91 91),Z717,Z717⟩,⟨(R u65 Z1692 65),Z6745,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7569 u88 88),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4199 u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z978 4),Z5956,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1982,Z6988,Z1982,Z1982⟩,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z415 65),Z4536,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z6253,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2182,Z7211,Z2182,Z2182⟩,Z3331⟩,⟨⟨(R u78 Z628 78),(R Z5118 u32 32),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1500,Z6518,Z1500,Z1500⟩,⟨(R u48 Z2402 48),Z7440,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3548⟩,⟨⟨Z738,(R Z5513 u32 32),Z738,Z738⟩,⟨Z1765,(R Z6819 u88 88),Z1765,Z1765⟩,⟨Z2658,Z7620,Z2658,Z2658⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3787,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z743,(R Z5540 u62 62),Z743,Z743⟩,⟨Z1788,(R Z6826 u88 88),Z1788,Z1788⟩,⟨Z2669,(R Z7641 u88 88),Z2669,Z2669⟩⟩,⟨⟨(R u68 Z173 68),(R Z4224 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z987 4),Z5974,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1998,Z7004,Z1998,Z1998⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z427 65),(R Z4582 u62 62),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1300,Z6278,Z1300,Z1300⟩,⟨Z2187,Z7224,Z2187,Z2187⟩,Z3351⟩,⟨⟨(R u78 Z634 78),(R (R Z5136 u62 62) u102 102),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1528,Z6540,Z1528,Z1528⟩,⟨(R u63 (R u48 Z2407 48) 63),Z7450,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u78 Z785 78),(R (R Z5602 u32 32) u114 114),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1827 4),Z6879,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),Z7701,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z244,(R (R Z4364 u62 62) u91 91),Z244,Z244⟩,⟨(R u117 Z1056 117),Z6036,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2027,Z7077,Z2027,Z2027⟩,(R u57 Z2956 57)⟩,⟨⟨Z493,(R Z4702 u62 62),Z493,Z493⟩,⟨Z1331,Z6330,Z1331,Z1331⟩,⟨(R Z2236 u123 123),Z7266,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3412⟩,⟨⟨(R u78 Z689 78),(R (R Z5233 u62 62) u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u63 Z1566 63),Z6606,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7483,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3967 u62 62),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z882,(R (R Z5661 u62 62) u102 102),Z882,Z882⟩,⟨(R u68 Z1863 68),Z6914,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),Z7760,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z329,(R Z4430 u32 32),Z329,Z329⟩,⟨Z1108,Z6078,Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z7134,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u4 Z548 4),(R Z4982 u32 32),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z6404 u88 88),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2299,Z7312,Z2299,Z2299⟩,Z3465⟩,⟨⟨Z706,(R (R Z5346 u32 32) u114 114),Z706,Z706⟩,⟨Z1635,Z6716,Z1635,Z1635⟩,⟨(R u64 (R u48 Z2466 48) 64),Z7534,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4140 u32 32),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z940,(R (R Z5777 u62 62) u114 114),Z940,Z940⟩,⟨Z1931,Z6949,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7799,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4472 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1203 u32 32),(R Z6186 u88 88),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2162,(R Z7190 u88 88),Z2162,Z2162⟩,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u68 Z587 68),(R Z5075 u32 32),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1473 u61 61),(R Z6464 u88 88),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2348,Z7389,Z2348,Z2348⟩,Z3503⟩,⟨⟨Z722,(R (R (R Z5441 u32 32) u62 62) u91 91),Z722,Z722⟩,⟨Z1712,Z6761,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7585,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z747,(R (R Z5575 u62 62) u114 114),Z747,Z747⟩,⟨Z1797,Z6839,Z1797,Z1797⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z7649 u88 88),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4264 u32 32),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1004 68),Z5992,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2007,Z7012,Z2007,Z2007⟩,(R u121 Z2933 121)⟩,⟨⟨Z436,(R Z4600 u114 114),Z436,Z436⟩,⟨Z1309,Z6298,Z1309,Z1309⟩,⟨Z2198,Z7244,Z2198,Z2198⟩,Z3357⟩,⟨⟨Z641,Z5157,Z641,Z641⟩,⟨(R u78 Z1536 78),Z6550,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7458,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u78 Z798 78),(R (R Z5611 u32 32) u114 114),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u4 Z1834 4),Z6897,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),Z7719,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4384,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u117 Z1069 117),Z6050,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u48 Z2032 48),Z7086,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u121 Z2978 121)⟩,⟨⟨Z514,(R (R Z4924 u32 32) u87 87),Z514,Z514⟩,⟨Z1338,Z6340,Z1338,Z1338⟩,⟨(R Z2241 u123 123),Z7275,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3418⟩,⟨⟨(R u78 Z693 78),(R Z5260 u87 87),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1570,Z6622,Z1570,Z1570⟩,⟨(R (R Z2452 u112 112) u127 127),Z7497,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4076 u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z891,(R (R Z5685 u62 62) u102 102),Z891,Z891⟩,⟨(R u53 Z1877 53),Z6928,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2760 53),Z7771,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z334,(R Z4437 u32 32),Z334,Z334⟩,⟨(R Z1126 u88 88),Z6110,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u121 Z2125 121),Z7140,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨(R u4 Z557 4),(R (R Z5000 u62 62) u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1433 124),Z6418,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R Z2319 u61 61),Z7329,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3471⟩,⟨⟨Z710,(R Z5371 u62 62),Z710,Z710⟩,⟨(R (R Z1654 u88 88) u128 128),Z6722,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z7552,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4169,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z966 u87 87),(R (R Z5805 u62 62) u114 114),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1942,Z6962,Z1942,Z1942⟩,⟨(R (R u120 Z2906 120) u128 128),Z7813,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4505 u62 62) u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1235,Z6202,Z1235,Z1235⟩,⟨Z2175,Z7194,Z2175,Z2175⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z595,(R Z5086 u62 62),Z595,Z595⟩,⟨Z1485,(R Z6474 u88 88),Z1485,Z1485⟩,⟨(R u48 Z2359 48),Z7407,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3531⟩,⟨⟨Z728,(R Z5476 u91 91),Z728,Z728⟩,⟨Z1734,Z6789,Z1734,Z1734⟩,⟨Z2585,Z7594,Z2585,Z2585⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z751,(R (R Z5589 u32 32) u102 102),Z751,Z751⟩,⟨Z1813,Z6851,Z1813,Z1813⟩,⟨(R u124 Z2701 124),(R Z7657 u88 88),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4306 u62 62),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1016 68),Z6002,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2012,Z7031,Z2012,Z2012⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z462 u14 14),(R Z4642 u62 62),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1315,Z6306,Z1315,Z1315⟩,⟨Z2216,Z7253,Z2216,Z2216⟩,Z3375⟩,⟨⟨(R u78 Z681 78),(R (R Z5181 u62 62) u114 114),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1542 78),Z6557,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u63 Z2417 63),Z7469,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3875,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z833,(R (R Z5619 u32 32) u114 114),Z833,Z833⟩,⟨(R u68 Z1848 68),Z6904,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z7734,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z301,(R Z4414 u62 62),Z301,Z301⟩,⟨Z1082,Z6060,Z1082,Z1082⟩,⟨Z2083,Z7103,Z2083,Z2083⟩,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z526,(R Z4950 u62 62),Z526,Z526⟩,⟨Z1358,Z6362,Z1358,Z1358⟩,⟨(R Z2266 u60 60),Z7284,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3425⟩,⟨⟨(R u78 Z697 78),(R (R Z5290 u62 62) u87 87),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1582,Z6658,Z1582,Z1582⟩,⟨(R u48 Z2458 48),(R Z7509 u88 88),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4100 u114 114),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z914 u114 114),Z5717,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u53 Z1888 53),Z6936,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2788 117),Z7778,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4445 u32 32) u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1135,Z6129,Z1135,Z1135⟩,⟨Z2145,Z7155,Z2145,Z2145⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z564 4),(R Z5019 u62 62),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 Z1439 124),Z6436,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2325,Z7358,Z2325,Z2325⟩,Z3488⟩,⟨⟨Z714,(R Z5395 u62 62),Z714,Z714⟩,⟨(R u1 Z1663 1),Z6734,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7564,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4184 u62 62),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z970,(R (R Z5855 u62 62) u114 114),Z970,Z970⟩,⟨Z1949,(R Z6973 u88 88),Z1949,Z1949⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),Z7837,(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),Z4516,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),Z6224,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2179,Z7202,Z2179,Z2179⟩,Z3323⟩,⟨⟨(R Z621 u14 14),(R Z5113 u62 62),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1497,Z6493,Z1497,Z1497⟩,⟨(R u78 Z2393 78),Z7420,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3545⟩,⟨⟨Z735,(R (R Z5501 u62 62) u91 91),Z735,Z735⟩,⟨(R Z1762 u114 114),Z6802,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2635,Z7602,Z2635,Z2635⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3808,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z755,(R (R (R Z5596 u32 32) u62 62) u102 102),Z755,Z755⟩,⟨Z1817,Z6860,Z1817,Z1817⟩,⟨(R u53 Z2725 53),(R Z7674 u88 88),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4319 u32 32) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u53 Z1032 53),Z6018,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2022,Z7049,Z2022,Z2022⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u78 Z478 78),(R (R Z4685 u62 62) u114 114),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1322,Z6316,Z1322,Z1322⟩,⟨Z2224,Z7260,Z2224,Z2224⟩,Z3384⟩,⟨⟨(R u78 Z685 78),(R (R Z5206 u62 62) u87 87),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1548,Z6584,Z1548,Z1548⟩,⟨Z2438,Z7476,Z2438,Z2438⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z849 65),(R (R Z5630 u32 32) u62 62),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),Z6908,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),Z7745,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z306,(R (R Z4424 u32 32) u102 102),Z306,Z306⟩,⟨Z1091,Z6070,Z1091,Z1091⟩,⟨(R u57 Z2095 57),(R Z7115 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z543 u91 91),(R Z4977 u62 62),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1394,Z6370,Z1394,Z1394⟩,⟨(R u124 Z2282 124),Z7298,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3445⟩,⟨⟨(R u78 Z701 78),(R Z5338 u62 62),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1603 u87 87) u127 127),Z6680,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z7526,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4126,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z921,(R Z5745 u62 62),Z921,Z921⟩,⟨(R u117 Z1913 117),Z6942,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u63 (R u53 Z2820 53) 63),Z7784,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4461 u32 32) u62 62),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1151,Z6154,Z1151,Z1151⟩,⟨Z2154,Z7178,Z2154,Z2154⟩,(R Z3207 u128 128)⟩,⟨⟨(R u68 Z580 68),(R (R Z5045 u62 62) u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1469 u61 61),(R Z6454 u88 88),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2344,Z7367,Z2344,Z2344⟩,Z3495⟩,⟨⟨Z718,(R (R Z5429 u62 62) u91 91),Z718,Z718⟩,⟨(R u65 Z1694 65),Z6749,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7574 u88 88),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4202 u32 32) u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z980 4),Z5958,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1984,Z6989,Z1984,Z1984⟩,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z418 65),(R Z4546 u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z6254,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2183,Z7212,Z2183,Z2183⟩,Z3335⟩,⟨⟨(R u78 Z629 78),(R Z5119 u32 32),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1505,Z6522,Z1505,Z1505⟩,⟨(R u48 Z2403 48),Z7441,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3550⟩,⟨⟨Z739,(R (R Z5515 u32 32) u114 114),Z739,Z739⟩,⟨Z1770,(R Z6821 u88 88),Z1770,Z1770⟩,⟨(R Z2660 u123 123),Z7624,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z744,(R Z5549 u62 62),Z744,Z744⟩,⟨Z1789,Z6831,Z1789,Z1789⟩,⟨Z2670,(R Z7643 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4246 u62 62) u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z989 4),(R Z5982 u88 88),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2001,Z7005,Z2001,Z2001⟩,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨(R u65 Z428 65),(R Z4583 u62 62),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1301,Z6282,Z1301,Z1301⟩,⟨Z2188,(R Z7229 u88 88),Z2188,Z2188⟩,Z3352⟩,⟨⟨(R u78 Z635 78),(R Z5146 u62 62),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1529 78),Z6541,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u48 Z2408 48),Z7455,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u78 Z786 78),(R (R Z5606 u32 32) u62 62),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1828 4),Z6881,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),Z7702,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4372 u32 32),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 Z1058 117),Z6038,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2028,Z7078,Z2028,Z2028⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z500,(R Z4704 u62 62),Z500,Z500⟩,⟨Z1335,Z6334,Z1335,Z1335⟩,⟨(R Z2238 u123 123),Z7268,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3413⟩,⟨⟨(R u78 Z690 78),(R (R Z5242 u32 32) u87 87),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1567,Z6610,Z1567,Z1567⟩,⟨(R Z2449 u112 112),Z7484,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4052,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z885,(R Z5663 u102 102),Z885,Z885⟩,⟨(R u68 Z1864 68),Z6917,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),Z7763,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4432 u32 32),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1119,Z6082,Z1119,Z1119⟩,⟨(R u121 Z2119 121),Z7137,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩,⟨⟨(R u4 Z551 4),(R Z4983 u32 32),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6409,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2313,Z7316,Z2313,Z2313⟩,Z3467⟩,⟨⟨Z707,(R Z5347 u32 32),Z707,Z707⟩,⟨Z1638,Z6717,Z1638,Z1638⟩,⟨(R u48 Z2467 48),Z7536,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4143 u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z941,(R Z5781 u62 62),Z941,Z941⟩,⟨Z1935,Z6951,Z1935,Z1935⟩,⟨(R u117 Z2844 117),Z7805,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4476 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1205 u56 56),(R Z6188 u88 88),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2163,Z7191,Z2163,Z2163⟩,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R u68 Z589 68),(R Z5076 u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1474,(R Z6466 u88 88),Z1474,Z1474⟩,⟨(R u48 Z2349 48),Z7392,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3505⟩,⟨⟨Z723,(R (R (R Z5452 u62 62) u91 91) u102 102),Z723,Z723⟩,⟨Z1723,Z6776,Z1723,Z1723⟩,⟨Z2576,Z7586,Z2576,Z2576⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3795,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z748,(R Z5579 u62 62),Z748,Z748⟩,⟨Z1802,Z6843,Z1802,Z1802⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z7653 u88 88),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z186 1),Z4293,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1006 68),Z5994,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2008,Z7013,Z2008,Z2008⟩,(R u121 Z2934 121)⟩,⟨⟨Z440,(R Z4614 u62 62),Z440,Z440⟩,⟨Z1310,Z6300,Z1310,Z1310⟩,⟨Z2207,Z7245,Z2207,Z2207⟩,Z3359⟩,⟨⟨Z651,Z5160,Z651,Z651⟩,⟨Z1537,Z6553,Z1537,Z1537⟩,⟨Z2412,Z7463,Z2412,Z2412⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z809 u112 112),(R Z5612 u32 32),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u4 Z1836 4),Z6898,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z7720,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4392,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1070 u87 87),Z6052,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u120 Z2062 120),Z7091,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z2979 121)⟩,⟨⟨Z515,(R Z4929 u87 87),Z515,Z515⟩,⟨Z1339,Z6350,Z1339,Z1339⟩,⟨Z2242,Z7279,Z2242,Z2242⟩,Z3420⟩,⟨⟨(R u78 Z694 78),(R (R Z5266 u62 62) u87 87),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u63 Z1571 63),Z6634,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u48 Z2455 48),(R Z7504 u88 88),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4080,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z895,(R (R (R Z5696 u62 62) u102 102) u114 114),Z895,Z895⟩,⟨(R u53 Z1879 53),Z6929,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),Z7772,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4438 u32 32),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1127,Z6114,Z1127,Z1127⟩,⟨(R u121 Z2126 121),Z7141,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨(R u4 Z560 4),Z5003,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 Z1435 124),Z6422,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2320 u61 61),(R Z7334 u88 88),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3472⟩,⟨⟨Z711,(R Z5380 u62 62),Z711,Z711⟩,⟨(R (R Z1656 u88 88) u128 128),Z6727,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7557,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4181 u62 62),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z967 u91 91),(R Z5809 u62 62),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1945,Z6967,Z1945,Z1945⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z7827,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4506 u62 62) u102 102),Z387,Z387⟩,⟨(R u57 Z1239 57),Z6214,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2176,Z7197,Z2176,Z2176⟩,Z3317⟩,⟨⟨Z599,(R (R Z5089 u32 32) u91 91),Z599,Z599⟩,⟨Z1487,(R Z6478 u88 88),Z1487,Z1487⟩,⟨Z2380,Z7408,Z2380,Z2380⟩,Z3538⟩,⟨⟨Z732,(R (R Z5479 u62 62) u91 91),Z732,Z732⟩,⟨Z1735,Z6790,Z1735,Z1735⟩,⟨Z2613,Z7598,Z2613,Z2613⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z752,(R (R Z5590 u32 32) u102 102),Z752,Z752⟩,⟨Z1814,Z6852,Z1814,Z1814⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z7658 u88 88),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4307 u62 62),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1018 u88 88),Z6006,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2013,Z7032,Z2013,Z2013⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z466 u14 14),(R Z4643 u62 62),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1316,Z6309,Z1316,Z1316⟩,⟨Z2219,Z7254,Z2219,Z2219⟩,Z3376⟩,⟨⟨(R u78 Z682 78),(R Z5185 u62 62),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u78 Z1543 78),Z6561,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u63 Z2418 63),Z7470,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z840 65),(R (R Z5623 u32 32) u62 62),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),(R Z6905 u88 88),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z7737,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z302,(R Z4416 u62 62),Z302,Z302⟩,⟨Z1087,Z6061,Z1087,Z1087⟩,⟨(R u57 Z2086 57),Z7104,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z532,(R (R Z4953 u32 32) u91 91),Z532,Z532⟩,⟨Z1363,Z6364,Z1363,Z1363⟩,⟨(R u124 Z2271 124),Z7287,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3427⟩,⟨⟨(R u78 Z698 78),(R (R (R Z5301 u62 62) u87 87) u114 114),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1600 u87 87) u91 91),Z6666,(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u48 Z2459 48),Z7518,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4114 u62 62),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z915 u114 114),(R Z5723 u62 62),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u53 Z1891 53),Z6937,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u63 (R u53 Z2817 53) 63),Z7779,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4446 u32 32) u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1137,Z6130,Z1137,Z1137⟩,⟨Z2147,Z7167,Z2147,Z2147⟩,Z3204⟩,⟨⟨(R u4 Z566 4),Z5021,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1441 u91 91),Z6440,(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2334,Z7359,Z2334,Z2334⟩,Z3489⟩,⟨⟨Z715,(R (R Z5406 u62 62) u114 114),Z715,Z715⟩,⟨(R u1 Z1677 1),Z6739,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u48 Z2476 48),(R Z7567 u88 88),(R u48 Z2476 48),(R u48 Z2476 48)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4195 u87 87) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z973 4),Z5914,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1950,(R Z6978 u88 88),Z1950,Z1950⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),Z7843,(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4520,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z6234,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2180,Z7205,Z2180,Z2180⟩,Z3325⟩,⟨⟨(R u78 Z626 78),(R (R Z5115 u32 32) u102 102),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1498,Z6494,Z1498,Z1498⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7430 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3546⟩,⟨⟨Z736,(R (R Z5509 u32 32) u102 102),Z736,Z736⟩,⟨(R (R Z1763 u102 102) u114 114),Z6803,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2639,Z7608,Z2639,Z2639⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z757,(R Z5598 u32 32),Z757,Z757⟩,⟨Z1818,Z6866,Z1818,Z1818⟩,⟨(R u53 Z2726 53),(R Z7682 u88 88),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4320 u32 32) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1038 53),Z6030,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2024,Z7050,Z2024,Z2024⟩,Z2946⟩,⟨⟨(R u78 Z479 78),(R (R Z4686 u62 62) u114 114),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1325,Z6318,Z1325,Z1325⟩,⟨Z2226,Z7261,Z2226,Z2226⟩,Z3385⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5209 u32 32) u87 87) u91 91),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1553,Z6586,Z1553,Z1553⟩,⟨Z2440,Z7479,Z2440,Z2440⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z851 65),(R (R Z5638 u32 32) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),Z6909,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),Z7751,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z316,(R Z4426 u32 32),Z316,Z316⟩,⟨Z1093,Z6072,Z1093,Z1093⟩,⟨(R u57 Z2102 57),Z7124,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u124 Z3092 124)⟩,⟨⟨(R Z544 u91 91),(R (R Z4979 u32 32) u102 102),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1396,Z6384,Z1396,Z1396⟩,⟨(R u124 Z2284 124),Z7303,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3446⟩,⟨⟨(R u78 Z702 78),(R (R Z5340 u32 32) u102 102),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),Z6690,(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R u48 Z2463 48),Z7527,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4127,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z928,Z5753,Z928,Z928⟩,⟨(R u117 Z1914 117),Z6943,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u63 (R u53 Z2821 53) 63),Z7787,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4462 u32 32) u62 62),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1155,Z6158,Z1155,Z1155⟩,⟨Z2157,Z7179,Z2157,Z2157⟩,(R Z3208 u128 128)⟩,⟨⟨(R u68 Z581 68),(R Z5049 u62 62),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1470 u61 61),(R Z6456 u88 88),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2345,Z7368,Z2345,Z2345⟩,Z3498⟩,⟨⟨Z719,(R (R (R Z5431 u32 32) u91 91) u102 102),Z719,Z719⟩,⟨(R u65 Z1698 65),Z6751,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7575 u88 88),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4203 u32 32) u87 87),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z982 4),Z5962,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1986,Z6992,Z1986,Z1986⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z421 65),(R Z4548 u62 62),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u91 91),Z6258,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2184,Z7218,Z2184,Z2184⟩,Z3337⟩,⟨⟨(R u78 Z631 78),(R (R Z5121 u32 32) u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6533,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7447,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3563⟩,⟨⟨Z740,(R Z5516 u32 32),Z740,Z740⟩,⟨Z1773,(R Z6823 u88 88),Z1773,Z1773⟩,⟨(R Z2661 u123 123),Z7627,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3792,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z745,(R Z5557 u62 62),Z745,Z745⟩,⟨Z1790,Z6833,Z1790,Z1790⟩,⟨(R Z2689 u56 56),(R Z7647 u88 88),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z175,(R (R Z4248 u62 62) u87 87),Z175,Z175⟩,⟨(R u4 Z990 4),Z5989,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2003,Z7006,Z2003,Z2003⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z430 65),(R Z4584 u62 62),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1302,Z6294,Z1302,Z1302⟩,⟨Z2189,(R Z7234 u88 88),Z2189,Z2189⟩,Z3353⟩,⟨⟨Z637,Z5148,Z637,Z637⟩,⟨(R u78 Z1532 78),Z6545,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7456,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u78 Z787 78),(R Z5608 u32 32),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u4 Z1831 4),Z6884,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),Z7706,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4376 u102 102),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 Z1059 117),Z6042,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2029,Z7079,Z2029,Z2029⟩,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z503,(R Z4908 u32 32),Z503,Z503⟩,⟨Z1336,Z6336,Z1336,Z1336⟩,⟨(R Z2239 u123 123),Z7269,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3415⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5245 u32 32) u62 62) u87 87),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u63 Z1568 63),Z6614,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7492,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4068,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z887,(R (R Z5670 u62 62) u102 102),Z887,Z887⟩,⟨Z1871,(R Z6920 u88 88),Z1871,Z1871⟩,⟨Z2753,Z7764,Z2753,Z2753⟩⟩,⟨⟨(R Z332 u87 87),(R Z4433 u32 32),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R Z1124 u88 88),Z6086,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u121 Z2121 121),Z7138,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩,⟨⟨(R u4 Z554 4),(R (R Z4985 u32 32) u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1431,Z6410,Z1431,Z1431⟩,⟨(R Z2316 u61 61),Z7317,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3469⟩,⟨⟨Z708,(R (R Z5350 u32 32) u62 62),Z708,Z708⟩,⟨Z1644,(R Z6719 u88 88),Z1644,Z1644⟩,⟨(R u64 (R u48 Z2468 48) 64),Z7542,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4151,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z942,(R Z5790 u114 114),Z942,Z942⟩,⟨Z1937,Z6955,Z1937,Z1937⟩,⟨(R u120 Z2891 120),Z7809,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4480 u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6193,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2166,Z7192,Z2166,Z2166⟩,(R u63 Z3228 63)⟩,⟨⟨(R u68 Z590 68),Z5078,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,(R Z6468 u88 88),Z1476,Z1476⟩,⟨(R u48 Z2350 48),Z7403,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3527⟩,⟨⟨Z724,(R (R Z5462 u62 62) u91 91),Z724,Z724⟩,⟨Z1724,Z6779,Z1724,Z1724⟩,⟨Z2581,Z7588,Z2581,Z2581⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3797,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z749,(R (R Z5587 u32 32) u102 102),Z749,Z749⟩,⟨Z1803,Z6845,Z1803,Z1803⟩,⟨(R u124 (R u120 Z2697 120) 124),(R Z7655 u88 88),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨(R u1 Z193 1),Z4295,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u68 Z1010 68),Z5996,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2010,Z7027,Z2010,Z2010⟩,(R u121 Z2939 121)⟩,⟨⟨Z450,(R Z4616 u62 62),Z450,Z450⟩,⟨Z1312,(R Z6302 u88 88),Z1312,Z1312⟩,⟨Z2210,Z7248,Z2210,Z2210⟩,Z3372⟩,⟨⟨(R u78 Z679 78),(R Z5163 u62 62),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1538 78),Z6554,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u63 Z2413 63),Z7464,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3583⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨Z811,(R (R Z5615 u32 32) u62 62),Z811,Z811⟩,⟨(R u4 Z1837 4),Z6901,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),Z7727,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4400 u114 114),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1076,(R Z6054 u88 88),Z1076,Z1076⟩,⟨(R u120 Z2066 120),Z7092,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 Z2982 121)⟩,⟨⟨Z517,(R (R Z4935 u62 62) u87 87),Z517,Z517⟩,⟨Z1340,Z6358,Z1340,Z1340⟩,⟨(R u48 Z2243 48),Z7280,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3422⟩,⟨⟨(R u78 Z695 78),(R (R Z5275 u62 62) u87 87),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u63 Z1572 63),Z6638,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u48 Z2456 48),(R Z7507 u88 88),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4084,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z911,(R (R Z5700 u62 62) u102 102),Z911,Z911⟩,⟨(R u53 Z1881 53),(R Z6934 u88 88),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7773,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4439 u32 32),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1128 u88 88),(R Z6122 u88 88),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u121 Z2128 121),Z7142,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z561 4),Z5004,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1436 124),Z6430,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2321 u61 61),(R Z7340 u88 88),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3477⟩,⟨⟨Z712,Z5382,Z712,Z712⟩,⟨(R (R Z1657 u88 88) u128 128),Z6728,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u48 Z2472 48),Z7558,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4182 u62 62),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z5826 u62 62) u114 114),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1946,Z6968,Z1946,Z1946⟩,⟨(R u120 (R Z2908 u88 88) 120),Z7833,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4507 u62 62) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z6218,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2177,Z7198,Z2177,Z2177⟩,Z3319⟩,⟨⟨Z615,(R (R Z5100 u62 62) u91 91),Z615,Z615⟩,⟨Z1495,(R Z6482 u88 88),Z1495,Z1495⟩,⟨(R u78 Z2381 78),Z7418,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3540⟩,⟨⟨Z733,(R (R Z5486 u62 62) u91 91),Z733,Z733⟩,⟨Z1736,Z6798,Z1736,Z1736⟩,⟨Z2623,Z7599,Z2623,Z2623⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3805,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z753,(R (R (R Z5592 u32 32) u102 102) u114 114),Z753,Z753⟩,⟨Z1815,Z6853,Z1815,Z1815⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z7661 u88 88),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4308 u62 62),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1023,Z6010,Z1023,Z1023⟩,⟨Z2016,Z7038,Z2016,Z2016⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z472 78),(R Z4644 u62 62),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1317,Z6310,Z1317,Z1317⟩,⟨Z2220,Z7258,Z2220,Z2220⟩,Z3378⟩,⟨⟨(R u78 Z683 78),(R Z5198 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1545 78),Z6570,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u63 Z2420 63),Z7474,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z843 65),(R (R Z5626 u32 32) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),Z6906,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),Z7738,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z303,(R (R Z4421 u32 32) u102 102),Z303,Z303⟩,⟨Z1088,Z6064,Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z7109 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z540 u91 91),(R (R Z4964 u62 62) u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1364,Z6366,Z1364,Z1364⟩,⟨(R u124 Z2276 124),Z7288,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3430⟩,⟨⟨(R u78 Z699 78),(R (R Z5305 u62 62) u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z6674,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z7522,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4116 u62 62),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z916 u114 114),(R Z5730 u62 62),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u117 Z1909 117),Z6938,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2818 53),Z7782,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4448 u32 32) u114 114),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1139,Z6138,Z1139,Z1139⟩,⟨Z2149,Z7173,Z2149,Z2149⟩,(R Z3205 u128 128)⟩,⟨⟨(R u68 Z574 68),(R Z5027 u62 62),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1447,(R Z6452 u88 88),Z1447,Z1447⟩,⟨Z2336,Z7363,Z2336,Z2336⟩,Z3491⟩,⟨⟨Z716,(R Z5410 u62 62),Z716,Z716⟩,⟨(R u65 Z1689 65),Z6740,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7568 u88 88),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4196 u87 87) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z976 4),Z5954,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1977,(R Z6979 u88 88),Z1977,Z1977⟩,⟨(R u57 Z2917 57),Z7849,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4524,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),(R Z6246 u88 88),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2181,Z7206,Z2181,Z2181⟩,Z3327⟩,⟨⟨(R u78 Z627 78),(R Z5117 u32 32),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1499,Z6502,Z1499,Z1499⟩,⟨Z2401,(R Z7431 u88 88),Z2401,Z2401⟩,Z3547⟩,⟨⟨Z737,(R Z5511 u32 32),Z737,Z737⟩,⟨(R (R Z1764 u102 102) u114 114),Z6808,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2649,Z7615,Z2649,Z2649⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z758,(R Z5599 u32 32),Z758,Z758⟩,⟨(R u4 Z1822 4),Z6871,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),(R Z7683 u88 88),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z225,(R (R Z4362 u62 62) u91 91),Z225,Z225⟩,⟨(R u53 Z1041 53),Z6032,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2025,Z7059,Z2025,Z2025⟩,(R u57 Z2954 57)⟩,⟨⟨(R u78 Z485 78),(R (R Z4688 u62 62) u114 114),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1328,Z6322,Z1328,Z1328⟩,⟨Z2230,Z7262,Z2230,Z2230⟩,Z3386⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5220 u62 62) u87 87) u91 91),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1564,Z6590,Z1564,Z1564⟩,⟨Z2442,Z7480,Z2442,Z2442⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z859,(R (R (R Z5641 u32 32) u62 62) u114 114),Z859,Z859⟩,⟨(R u68 Z1860 68),Z6912,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z7756,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z322,(R Z4428 u32 32),Z322,Z322⟩,⟨Z1098,Z6074,Z1098,Z1098⟩,⟨(R u121 Z2112 121),Z7128,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z545 u91 91),(R Z4980 u32 32),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1397,Z6386,Z1397,Z1397⟩,⟨(R Z2290 u112 112),Z7304,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3447⟩,⟨⟨(R u78 Z704 78),(R Z5342 u32 32),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),Z6692,(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7528,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4128,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z935,(R Z5759 u62 62),Z935,Z935⟩,⟨(R u117 Z1917 117),Z6946,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2822 53),Z7788,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4463 u32 32) u62 62),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1183,Z6170,Z1183,Z1183⟩,⟨Z2158,Z7184,Z2158,Z2158⟩,Z3209⟩,⟨⟨(R u68 Z583 68),(R (R Z5060 u32 32) u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1471 u61 61),(R Z6460 u88 88),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2346,Z7373,Z2346,Z2346⟩,Z3500⟩,⟨⟨Z720,(R (R Z5433 u32 32) u91 91),Z720,Z720⟩,⟨(R u65 Z1700 65),Z6755,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7576 u88 88),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4204 u32 32) u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z984 4),Z5966,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1990,Z6997,Z1990,Z1990⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z422 65),Z4556,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z6260,Z1288,Z1288⟩,⟨Z2185,Z7220,Z2185,Z2185⟩,Z3339⟩,⟨⟨(R u78 Z632 78),(R (R Z5125 u32 32) u62 62),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z6537,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R u48 Z2405 48),Z7448,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3566⟩,⟨⟨Z741,(R (R Z5519 u32 32) u62 62),Z741,Z741⟩,⟨Z1782,(R Z6824 u88 88),Z1782,Z1782⟩,⟨(R Z2665 u123 123),Z7628,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26313 ok26313)
